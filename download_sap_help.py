#!/usr/bin/env python3
"""Download SAP Help Portal product catalog and topic JSONs following the TOC structure."""

from __future__ import annotations

import argparse
import errno
import gzip
import http.client
import json
import logging
import math
import os
import random
import re
import shutil
import ssl
import stat
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zlib
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, TypeVar

BASE_URL = "https://help.sap.com"
DEFAULT_THREADS = 6
DEFAULT_RATE_LIMIT = 8.0
DEFAULT_TIMEOUT = 30.0
DEFAULT_RETRIES = 3
DEFAULT_LINK_MODE = "copy"
LINK_MODES = ("copy", "hardlink", "symlink")
DEFAULT_CACHE_DIR = Path("cache")
DEFAULT_OUTPUT_DIR = Path("sap_help_download_output")
DEFAULT_LOG_FILE = Path("sap_help_download.log")
ABORT_HTTP_STATUS_CODES = frozenset({403, 429})

_WINDOWS_RESERVED_NAMES = frozenset(
    {
        "CON",
        "PRN",
        "AUX",
        "NUL",
        *(f"COM{i}" for i in range(1, 10)),
        *(f"LPT{i}" for i in range(1, 10)),
    }
)

T = TypeVar("T")
R = TypeVar("R")

logger = logging.getLogger("sap_help_downloader")


class FatalHTTPError(RuntimeError):
    """Raised when an HTTP response requires aborting the entire run (e.g., 403 or 429)."""

    def __init__(self, status_code: int, url: str, reason: str = "") -> None:
        self.status_code = status_code
        self.url = url
        self.reason = reason
        detail = f" {reason}" if reason else ""
        super().__init__(f"HTTP {status_code}{detail} for {url}")


class DownloadAbortedError(FatalHTTPError):
    """Raised when an operation is cancelled because another request triggered an abort or interrupt."""

    def __init__(self, url: str = "", reason: str = "aborted") -> None:
        super().__init__(0, url, reason)


@dataclass(frozen=True)
class DeliverableSpec:
    """Downloadable deliverable entry extracted from a product page."""

    title: str
    format: str
    url: str


@dataclass(frozen=True)
class SkippedLink:
    """Link on a product page skipped from topic downloading."""

    title: str
    format: str
    url: str
    reason: str = "external"

    def to_dict(self) -> dict[str, str]:
        """Serialize skipped link metadata for manifest output."""
        return {
            "title": self.title,
            "format": self.format,
            "url": self.url,
            "reason": self.reason,
        }


@dataclass(frozen=True)
class ResolvedDeliverable:
    """Resolved deliverable metadata and full table of contents."""

    source_url: str
    title: str
    deliverable_id: str | int
    build_no: str | int
    deliverable: dict[str, Any]
    full_toc: list[dict[str, Any]]
    product_name: str
    version: str


@dataclass(frozen=True)
class TopicTask:
    """Represents a single TOC topic to download."""

    title: str
    file_path: str
    output_path: Path
    deliverable_id: str | int
    build_no: str | int
    deliverable_title: str = ""
    cache_path: Path | None = None


@dataclass
class DownloadStats:
    """Aggregated counts for a download run."""

    deliverables: int = 0
    total: int = 0
    downloaded: int = 0
    cached: int = 0
    failed: int = 0

    def to_dict(self) -> dict[str, int]:
        """Return stats as a plain dictionary."""
        return {
            "deliverables": self.deliverables,
            "total": self.total,
            "downloaded": self.downloaded,
            "cached": self.cached,
            "failed": self.failed,
        }


def configure_logging(log_file: Path, level: str = "INFO") -> None:
    """Configure thread-safe file logging without interfering with terminal progress output."""
    log_file.parent.mkdir(parents=True, exist_ok=True)
    numeric_level = getattr(logging, level.upper(), logging.INFO)
    logger.setLevel(numeric_level)
    logger.propagate = False
    for existing in list(logger.handlers):
        logger.removeHandler(existing)
        existing.close()

    handler = logging.FileHandler(log_file, encoding="utf-8")
    handler.setLevel(numeric_level)
    handler.setFormatter(
        logging.Formatter("%(asctime)s [%(levelname)s] [%(threadName)s] %(message)s")
    )
    logger.addHandler(handler)


class RateLimiter:
    """Thread-safe GCRA token-bucket rate limiter supporting fractional rates and smooth pacing."""

    def __init__(self, max_per_second: float, burst: float | None = None) -> None:
        if not math.isfinite(max_per_second) or max_per_second <= 0:
            raise ValueError("max_per_second must be a positive finite number")
        self.rate = float(max_per_second)
        self.interval = 1.0 / self.rate
        default_burst = min(max(1.0, self.rate * 0.25), 5.0)
        resolved_burst = default_burst if burst is None else float(burst)
        if not math.isfinite(resolved_burst) or resolved_burst < 1.0:
            raise ValueError("burst must be a finite number >= 1.0")
        self.burst = resolved_burst
        self._lock = threading.Lock()
        self._next_allowed = -math.inf

    def acquire(self, abort_event: threading.Event | None = None) -> None:
        """Wait until a request slot is available, or raise DownloadAbortedError on abort."""
        if abort_event is not None and abort_event.is_set():
            raise DownloadAbortedError("", "aborted while waiting for rate limit")

        with self._lock:
            now = time.monotonic()
            min_start = now - (self.burst - 1.0) * self.interval
            slot = max(self._next_allowed, min_start)
            self._next_allowed = slot + self.interval
            sleep_for = slot - now

        if sleep_for > 0:
            if abort_event is not None:
                if abort_event.wait(sleep_for):
                    raise DownloadAbortedError("", "aborted while waiting for rate limit")
            else:
                time.sleep(sleep_for)


_ANSI_RE = re.compile(r"\033\[[0-9;?]*[A-Za-z]")


def _supports_color(stream: Any = None) -> bool:
    """Return True when stream is an interactive TTY that accepts ANSI colors."""
    target = sys.stdout if stream is None else stream
    if not (hasattr(target, "isatty") and target.isatty()):
        return False
    if os.environ.get("NO_COLOR"):
        return False
    if os.environ.get("TERM") == "dumb":
        return False
    return True


def _supports_unicode(stream: Any = None) -> bool:
    """Return True when stream encoding supports UTF-8 box/icon characters."""
    target = sys.stdout if stream is None else stream
    encoding = (getattr(target, "encoding", None) or "").lower()
    return "utf" in encoding


def _style(text: str, code: str, enabled: bool) -> str:
    """Wrap text in an ANSI SGR sequence when styling is enabled."""
    if enabled and code:
        return f"\033[{code}m{text}\033[0m"
    return text


def _pluralize(count: int, singular: str, plural: str | None = None) -> str:
    """Return singular or plural unit label for count."""
    return singular if count == 1 else (plural or f"{singular}s")


def _format_duration(seconds: float, *, whole_seconds: bool = False) -> str:
    """Format elapsed seconds or ETA into compact human-readable duration."""
    clamped = max(0.0, seconds)
    if whole_seconds:
        total_s = int(round(clamped))
        if total_s < 60:
            return f"{total_s}s"
        if total_s < 3600:
            return f"{total_s // 60}m {total_s % 60:02d}s"
        return f"{total_s // 3600}h {(total_s % 3600) // 60:02d}m"

    if clamped < 59.95:
        return f"{clamped:.1f}s"
    total_s = int(round(clamped))
    if total_s < 3600:
        return f"{total_s // 60}m {total_s % 60:02d}s"
    hours, rem = divmod(total_s, 3600)
    minutes, secs = divmod(rem, 60)
    return f"{hours}h {minutes:02d}m {secs:02d}s"


def _sanitize_display_text(text: str) -> str:
    """Strip control characters and ANSI escapes from untrusted display strings."""
    return re.sub(r"[\x00-\x1f\x7f]+", " ", text).strip()


class ProgressTracker:
    """Thread-safe tracker for compact terminal progress and optional worker rows."""

    def __init__(
        self,
        label: str,
        total: int,
        num_threads: int,
        clear_workers_on_success: bool = True,
        *,
        unit: str = "item",
        download_verb: str = "downloaded",
        cache_verb: str = "cached",
        show_workers: bool = False,
        show_rate: bool = True,
        show_eta: bool = True,
        render_delay: float = 0.15,
        quiet: bool = False,
        group_totals: dict[str, tuple[str, int]] | None = None,
        group_initial_done: dict[str, int] | None = None,
    ) -> None:
        self.label = _sanitize_display_text(label)
        self.total = max(total, 0)
        self.num_threads = max(num_threads, 1)
        self.clear_workers_on_success = clear_workers_on_success
        self.unit = unit
        self.download_verb = download_verb
        self.cache_verb = cache_verb
        self.show_workers = show_workers
        self.show_rate = show_rate
        self.show_eta = show_eta
        self.render_delay = max(0.0, render_delay)
        self.quiet = quiet
        self.done = 0
        self.counts: dict[str, int] = {"downloaded": 0, "cached": 0, "failed": 0}
        self._lock = threading.Lock()
        self._start = time.monotonic()
        self._last_render = 0.0
        self._last_printed_done = -1
        self._rendered_lines = 0
        self._finished = False
        self._is_tty = sys.stdout.isatty()
        self._use_color = _supports_color(sys.stdout)
        self._use_unicode = _supports_unicode(sys.stdout)
        self._tid_to_slot: dict[int, int] = {}
        self._slots: list[dict[str, Any]] = [
            {
                "active": "idle",
                "done": 0,
                "downloaded": 0,
                "cached": 0,
                "failed": 0,
                "group_key": None,
                "detail": "",
                "group_weight": 1,
                "seq": 0,
            }
            for _ in range(self.num_threads)
        ]
        self._group_totals: dict[str, tuple[str, int]] = dict(group_totals or {})
        self._group_done: dict[str, int] = dict(group_initial_done or {})
        self._seq = 0
        self._last_group_key: str | None = None
        self._last_detail = ""

    def _slot_for_current_thread(self) -> int:
        tid = threading.get_ident()
        slot = self._tid_to_slot.get(tid)
        if slot is None:
            slot = len(self._tid_to_slot) % self.num_threads
            self._tid_to_slot[tid] = slot
        return slot

    @staticmethod
    def _char_width(ch: str) -> int:
        if unicodedata.combining(ch):
            return 0
        return 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1

    @classmethod
    def _display_width(cls, text: str) -> int:
        return sum(cls._char_width(ch) for ch in text)

    @classmethod
    def _truncate(cls, text: str, width: int = 44) -> str:
        """Sanitize control chars and truncate text to fit within width terminal columns."""
        cleaned = _sanitize_display_text(text)
        if width <= 0:
            return ""
        if cls._display_width(cleaned) <= width:
            return cleaned
        if width <= 3:
            return "." * width
        target = width - 3
        out: list[str] = []
        used = 0
        for ch in cleaned:
            cw = cls._char_width(ch)
            if used + cw > target:
                break
            out.append(ch)
            used += cw
        return "".join(out) + "..."

    @classmethod
    def _clip_ansi(cls, text: str, width: int) -> str:
        """Truncate ANSI-styled text to width visible columns without splitting escapes."""
        if width <= 0:
            return ""
        plain = _ANSI_RE.sub("", text)
        if cls._display_width(plain) <= width:
            return text
        if width <= 3:
            return "." * width

        target = width - 3
        out: list[str] = []
        used = 0
        styled = False
        idx = 0
        length = len(text)
        while idx < length:
            match = _ANSI_RE.match(text, idx)
            if match:
                seq = match.group(0)
                out.append(seq)
                if seq.endswith("m"):
                    styled = seq not in ("\033[0m", "\033[m")
                idx = match.end()
                continue
            ch = text[idx]
            cw = cls._char_width(ch)
            if used + cw > target:
                break
            out.append(ch)
            used += cw
            idx += 1
        out.append("...")
        if styled:
            out.append("\033[0m")
        return "".join(out)

    def start_item(
        self,
        item_label: str,
        *,
        group_key: str | None = None,
        detail: str | None = None,
        group_weight: int = 1,
    ) -> None:
        """Mark the current thread as actively working on item_label."""
        with self._lock:
            slot = self._slot_for_current_thread()
            sanitized_label = self._truncate(item_label, width=200)
            sanitized_detail = (
                self._truncate(detail, width=200) if detail else sanitized_label
            )
            self._seq += 1
            s = self._slots[slot]
            s["active"] = sanitized_label
            s["group_key"] = group_key
            s["detail"] = sanitized_detail
            s["group_weight"] = max(1, int(group_weight))
            s["seq"] = self._seq
            self._last_group_key = group_key
            self._last_detail = sanitized_detail
            self._maybe_render(force=False)

    def finish_item(self, status: str) -> None:
        """Record completion of the current thread's item with a status."""
        with self._lock:
            slot = self._slot_for_current_thread()
            self.done += 1
            if status in self.counts:
                self.counts[status] += 1
            s = self._slots[slot]
            s["done"] += 1
            if status in s:
                s[status] += 1
            g_key = s.get("group_key")
            if g_key is not None and status in ("downloaded", "cached"):
                new_done = self._group_done.get(g_key, 0) + int(s.get("group_weight", 1))
                if g_key in self._group_totals:
                    new_done = min(new_done, self._group_totals[g_key][1])
                self._group_done[g_key] = new_done
            s["active"] = "idle"
            s["group_key"] = None
            s["detail"] = ""
            s["group_weight"] = 1
            self._maybe_render(force=False)

    def cancel_item(self) -> None:
        """Clear active worker label when an item is aborted without counting as failed."""
        with self._lock:
            slot = self._slot_for_current_thread()
            s = self._slots[slot]
            s["active"] = "idle"
            s["group_key"] = None
            s["detail"] = ""
            s["group_weight"] = 1
            self._maybe_render(force=False)

    def _format_live_line(self, color: bool, unicode: bool) -> str:
        elapsed = time.monotonic() - self._start
        pct = (self.done / self.total * 100.0) if self.total else 100.0
        bar_width = 24
        filled = int(bar_width * self.done / self.total) if self.total else bar_width
        empty = bar_width - filled
        if unicode:
            bar = _style("━" * filled, "36", color) + _style("─" * empty, "2", color)
            icon = _style("↓", "36", color)
        else:
            bar = f"[{'=' * filled}{'-' * empty}]"
            icon = _style(">", "36", color)

        rate = self.done / elapsed if elapsed > 0 else 0.0
        parts = [
            f"  {icon} {self.label:<8}  {bar}",
            f"{pct:5.1f}%",
            f"{self.done:,}/{self.total:,}",
        ]
        if self.show_rate and elapsed >= 0.5 and self.done > 0:
            parts.append(f"{rate:.1f}/s")
        if self.show_eta:
            if self.done > 0 and elapsed >= 0.5 and self.done < self.total and rate > 0:
                eta = _format_duration((self.total - self.done) / rate, whole_seconds=True)
                eta_str = f"ETA {eta}"
            else:
                eta_str = "ETA --"
            parts.append(_style(eta_str, "2", color))
        if self.counts["failed"] > 0:
            parts.append(_style(f"err:{self.counts['failed']:,}", "31", color))
        return "  ".join(parts)

    def _format_context_line(self, color: bool, unicode: bool) -> str:
        active_slots = [s for s in self._slots if s["active"] != "idle"]
        if active_slots:
            primary = max(active_slots, key=lambda s: s["seq"])
            g_key = primary.get("group_key")
            detail = primary.get("detail") or primary["active"]
        else:
            g_key = self._last_group_key
            detail = self._last_detail

        if not g_key and not detail:
            return ""

        if g_key is not None and g_key in self._group_totals:
            g_title, g_total = self._group_totals[g_key]
            g_done = min(self._group_done.get(g_key, 0), g_total)
            term_cols = shutil.get_terminal_size((80, 24)).columns
            title_cap = min(44, max(20, (term_cols - 14) // 2))
            g_title_trunc = self._truncate(g_title, width=title_cap)
            active_groups = {
                s["group_key"] for s in active_slots if s.get("group_key") is not None
            }
            other_count = len(active_groups - {g_key})
            extra = (
                f" (+{other_count} {_pluralize(other_count, 'guide')})"
                if other_count > 0
                else ""
            )
            sep = " · " if unicode else " - "
            if detail:
                ctx = f"{g_title_trunc} ({g_done:,}/{g_total:,}){sep}{detail}{extra}"
            else:
                ctx = f"{g_title_trunc} ({g_done:,}/{g_total:,}){extra}"
        else:
            ctx = detail

        if not ctx:
            return ""
        return (" " * 14) + _style(ctx, "2", color)

    def _format_worker_lines(self, color: bool) -> list[str]:
        lines: list[str] = []
        for idx, s in enumerate(self._slots, start=1):
            tid_str = _style(f"T{idx:02d}", "2", color)
            cnt_str = f"{s['done']:4d}"
            err_part = (
                " " + _style(f"err:{s['failed']}", "31", color)
                if s["failed"] > 0
                else ""
            )
            active_str = (
                _style("idle", "2", color) if s["active"] == "idle" else s["active"]
            )
            lines.append(f"    {tid_str} {cnt_str}{err_part}  {active_str}")
        return lines

    def _format_summary_line(self, color: bool, unicode: bool) -> str:
        elapsed = time.monotonic() - self._start
        dur = _format_duration(elapsed)
        rate = self.done / elapsed if elapsed > 0 else 0.0
        dl = self.counts["downloaded"]
        cached = self.counts["cached"]
        failed = self.counts["failed"]
        succeeded = failed == 0 and self.done == self.total

        if succeeded:
            icon = _style("✓" if unicode else "[ok]", "32", color)
        elif failed > 0:
            icon = _style("✗" if unicode else "[err]", "31", color)
        else:
            icon = _style("!" if unicode else "[!]", "33", color)

        units = _pluralize(self.total, self.unit)
        if succeeded:
            if self.total == 0:
                detail = f"0 {units} " + _style(f"({dur})", "2", color)
            elif dl == self.total:
                meta = (
                    f"{dur}, {rate:.1f}/s"
                    if (self.show_rate and elapsed >= 0.5 and self.done > 0)
                    else dur
                )
                detail = f"{self.total:,} {units} {self.download_verb} " + _style(
                    f"({meta})", "2", color
                )
            elif cached == self.total:
                if self.cache_verb != "cached":
                    detail = f"{self.total:,} {units} {self.cache_verb} " + _style(
                        f"({dur})", "2", color
                    )
                else:
                    detail = f"{self.total:,} {units} " + _style(
                        f"(cached, {dur})", "2", color
                    )
            else:
                meta = f"{dl:,} {self.download_verb}, {cached:,} {self.cache_verb}, {dur}"
                detail = f"{self.total:,} {units} " + _style(f"({meta})", "2", color)
        else:
            ok_count = dl + cached
            meta_parts: list[str] = []
            if dl > 0:
                meta_parts.append(f"{dl:,} {self.download_verb}")
            if cached > 0:
                meta_parts.append(f"{cached:,} {self.cache_verb}")
            if failed > 0:
                meta_parts.append(_style(f"{failed:,} failed", "31", color))
            if self.done < self.total:
                meta_parts.append(_style("interrupted", "33", color))
            meta_parts.append(dur)
            meta = ", ".join(meta_parts)
            detail = f"{ok_count:,}/{self.total:,} {units} ({meta})"

        return f"  {icon} {self.label:<8}  {detail}"

    def _write_tty_block(self, lines: list[str], *, trailing_newline: bool = False) -> None:
        term_size = shutil.get_terminal_size((80, 24))
        max_cols = max(term_size.columns - 1, 20)
        max_rows = max(term_size.lines - 1, 2)

        clipped = [self._clip_ansi(line, max_cols) for line in lines][:max_rows]
        if not clipped:
            return

        # Render the entire block in a single synchronized write without a trailing
        # newline during live updates so line-buffered TTYs don't scroll prematurely.
        parts = ["\033[?2026h\033[?25l"]
        if self._rendered_lines > 1:
            parts.append(f"\033[{self._rendered_lines - 1}A")
        if self._rendered_lines > 0:
            parts.append("\r")
        parts.append("\n".join(f"\r\033[K{line}" for line in clipped))
        if len(clipped) < self._rendered_lines:
            parts.append("\033[J")
        parts.append("\033[?25h\033[?2026l")
        if trailing_newline:
            parts.append("\n")

        sys.stdout.write("".join(parts))
        sys.stdout.flush()
        self._rendered_lines = len(clipped)

    def _maybe_render(self, force: bool, include_workers: bool = True) -> None:
        if self.quiet:
            return
        if not self._is_tty:
            should_print = (
                0 < self.done < self.total
                and self.done != self._last_printed_done
                and (self.done == 1 or self.done % 25 == 0)
            )
            if should_print:
                elapsed = time.monotonic() - self._start
                pct = (self.done / self.total * 100.0) if self.total else 100.0
                rate = self.done / elapsed if elapsed > 0 else 0.0
                parts = [f"  {self.label:<8}  {self.done:,}/{self.total:,} ({pct:.1f}%)"]
                if self.show_rate and elapsed >= 0.5 and self.done > 0:
                    parts.append(f"{rate:.1f}/s")
                if self.show_eta and elapsed >= 0.5 and self.done > 0 and rate > 0:
                    eta = _format_duration(
                        (self.total - self.done) / rate, whole_seconds=True
                    )
                    parts.append(f"ETA {eta}")
                if self.counts["failed"] > 0:
                    parts.append(f"err:{self.counts['failed']:,}")
                print("  ".join(parts), flush=True)
                self._last_printed_done = self.done
            return

        now = time.monotonic()
        if not force and self._rendered_lines == 0 and (now - self._start) < self.render_delay:
            return
        if not force and (now - self._last_render) < 0.12:
            return
        self._last_render = now

        color = self._use_color and self._is_tty
        unicode = self._use_unicode
        lines = [self._format_live_line(color, unicode)]
        if include_workers:
            if self.show_workers:
                lines.extend(self._format_worker_lines(color))
            else:
                ctx_line = self._format_context_line(color, unicode)
                if ctx_line:
                    lines.append(ctx_line)

        self._write_tty_block(lines)

    def finish(self) -> None:
        """Render final summary line, restore terminal cursor, and clear transient rows."""
        with self._lock:
            if self._finished:
                return
            if self.quiet:
                self._finished = True
                return

            succeeded = self.counts["failed"] == 0 and self.done == self.total
            include_workers = self.show_workers and not (
                self.clear_workers_on_success and succeeded
            )
            color = self._use_color and self._is_tty
            unicode = self._use_unicode

            if self._is_tty:
                lines = [self._format_summary_line(color, unicode)]
                if include_workers:
                    lines.extend(self._format_worker_lines(color))
                self._write_tty_block(lines, trailing_newline=True)
                self._finished = True
                return

            print(self._format_summary_line(False, unicode), flush=True)
            if include_workers:
                active_slots = [
                    (i + 1, s) for i, s in enumerate(self._slots) if s["done"] > 0
                ]
                if active_slots:
                    summary = " | ".join(
                        f"T{i:02d}:{s['done']}" for i, s in active_slots
                    )
                    print(f"    Threads ({self.label}): {summary}", flush=True)
            self._finished = True


def sanitize_name(name: str, fallback: str = "untitled", max_bytes: int = 150) -> str:
    """Sanitize a topic or deliverable title into a safe file or directory name."""
    cleaned = re.sub(r"[\x00-\x1f\x7f]+", " ", name)
    cleaned = re.sub(r'[\\/:*?"<>|]+', "", cleaned)
    cleaned = re.sub(r"[\r\n\t\s]+", " ", cleaned).strip(" .")
    if not cleaned:
        cleaned = fallback
    stem = cleaned.split(".", 1)[0].upper()
    if stem in _WINDOWS_RESERVED_NAMES:
        cleaned = f"_{cleaned}"
    encoded = cleaned.encode("utf-8")
    if len(encoded) > max_bytes:
        cleaned = encoded[:max_bytes].decode("utf-8", errors="ignore").rstrip(" .")
        if not cleaned:
            cleaned = fallback.encode("utf-8")[:max_bytes].decode("utf-8", errors="ignore") or "untitled"
    return cleaned


def _path_collision_key(path: Path) -> str:
    """Normalize a path for case-insensitive and Unicode NFC/NFD collision checks."""
    return unicodedata.normalize("NFC", str(path)).casefold()


def unique_path(base_dir: Path, name: str, suffix: str, used: set[str] | set[Path]) -> Path:
    """Return a collision-free path inside base_dir across case-insensitive filesystems."""
    if used and isinstance(next(iter(used)), Path):
        normalized = {_path_collision_key(p) if isinstance(p, Path) else p for p in used}
        used.clear()
        used.update(normalized)  # type: ignore[arg-type]

    used_keys: set[str] = used  # type: ignore[assignment]
    candidate = base_dir / f"{name}{suffix}"
    key = _path_collision_key(candidate)
    if key not in used_keys:
        used_keys.add(key)
        return candidate
    idx = 2
    while True:
        candidate = base_dir / f"{name}_{idx}{suffix}"
        key = _path_collision_key(candidate)
        if key not in used_keys:
            used_keys.add(key)
            return candidate
        idx += 1


def write_json_atomic(path: Path, data: Any) -> None:
    """Write JSON data to path atomically via a unique temporary file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(data, ensure_ascii=False, indent=2)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", suffix=".json.tmp", dir=path.parent)
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(payload)
        try:
            os.chmod(tmp_path, 0o644)
        except OSError:
            pass
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def read_cached_json(path: Path) -> Any | None:
    """Return parsed JSON if cache file exists, is non-empty, and is valid JSON, else None."""
    try:
        st = path.stat()
    except OSError:
        return None
    if not stat.S_ISREG(st.st_mode) or st.st_size <= 0:
        return None
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as err:
        logger.warning("Ignoring unreadable or corrupt cache file %s: %s", path, err)
        return None


def _sanitize_cache_id(value: str | int, fallback: str = "unknown") -> str:
    """Sanitize deliverable_id or build_no into a single safe directory component."""
    cleaned = re.sub(r'[\\/:*?"<>|\x00-\x1f\x7f]+', "_", str(value)).strip()
    cleaned = cleaned.replace("..", "_")
    return cleaned or fallback


def cache_file_for(cache_dir: Path, deliverable_id: str | int, build_no: str | int, file_path: str) -> Path:
    """Return a containment-verified cache file path for a deliverable topic."""
    safe_did = _sanitize_cache_id(deliverable_id)
    safe_bno = _sanitize_cache_id(build_no)
    base_dir = cache_dir / f"{safe_did}_{safe_bno}"

    raw_path = file_path.split("#", 1)[0].split("?", 1)[0].replace("\\", "/")
    parts: list[str] = []
    for seg in raw_path.split("/"):
        if not seg or seg == ".":
            continue
        if seg == "..":
            parts.append("_")
            continue
        seg_clean = re.sub(r'[:*?"<>|\x00-\x1f\x7f]+', "_", seg).replace("..", "_")
        if not seg_clean or seg_clean in (".", ".."):
            seg_clean = "_"
        parts.append(seg_clean)
    if not parts:
        parts = ["untitled"]

    candidate = base_dir.joinpath(*parts[:-1], f"{parts[-1]}.json")
    if not candidate.resolve().is_relative_to(base_dir.resolve()):
        raise ValueError(f"Unsafe cache path derived from {file_path!r}")
    return candidate


def materialize_file(
    src: Path,
    dst: Path,
    link_mode: str = DEFAULT_LINK_MODE,
    src_stat: os.stat_result | None = None,
    created_dirs: set[Path] | None = None,
) -> None:
    """Materialize cached file src at dst using copy, hardlink, or symlink safely and atomically."""
    if link_mode not in LINK_MODES:
        raise ValueError(f"Unsupported link_mode: {link_mode!r}")

    parent = dst.parent
    if created_dirs is None or parent not in created_dirs:
        parent.mkdir(parents=True, exist_ok=True)
        if created_dirs is not None:
            created_dirs.add(parent)

    st_src = src_stat or src.stat()
    resolved_src: Path | None = None
    try:
        st_dst = os.lstat(dst)
    except FileNotFoundError:
        st_dst = None

    if st_dst is not None:
        if link_mode == "hardlink":
            if stat.S_ISREG(st_dst.st_mode) and (st_dst.st_ino, st_dst.st_dev) == (
                st_src.st_ino,
                st_src.st_dev,
            ):
                return
        elif link_mode == "symlink":
            if stat.S_ISLNK(st_dst.st_mode):
                resolved_src = src.resolve()
                try:
                    if Path(os.readlink(dst)) == resolved_src:
                        return
                except OSError:
                    pass
        else:
            if (
                stat.S_ISREG(st_dst.st_mode)
                and st_dst.st_size == st_src.st_size > 0
                and abs(st_dst.st_mtime_ns - st_src.st_mtime_ns) <= 1_000_000
            ):
                return

    if link_mode == "symlink":
        target = resolved_src or src.resolve()
        tmp_path = parent / f".tmp_{uuid.uuid4().hex}.tmp"
        try:
            os.symlink(target, tmp_path)
            os.replace(tmp_path, dst)
            return
        except BaseException:
            tmp_path.unlink(missing_ok=True)
            raise

    if link_mode == "hardlink":
        tmp_path = parent / f".tmp_{uuid.uuid4().hex}.tmp"
        try:
            os.link(src, tmp_path)
            os.replace(tmp_path, dst)
            return
        except OSError as err:
            tmp_path.unlink(missing_ok=True)
            if err.errno not in (
                errno.EXDEV,
                errno.EPERM,
                errno.EACCES,
                errno.ENOTSUP,
                errno.EOPNOTSUPP,
            ):
                raise
            logger.debug("Hardlink unsupported for %s -> %s (%s); falling back to copy", src, dst, err)

    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", suffix=".json.tmp", dir=parent)
    tmp_path = Path(tmp_name)
    try:
        os.close(fd)
        shutil.copy2(src, tmp_path)
        os.replace(tmp_path, dst)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


class SapHelpClient:
    """Thread-safe HTTP/HTTPS client with per-thread keep-alive pooling, rate limiting, and abort coordination."""

    def __init__(
        self,
        rate_limiter: RateLimiter | None = None,
        abort_event: threading.Event | None = None,
        timeout: float = DEFAULT_TIMEOUT,
        retries: int = DEFAULT_RETRIES,
    ) -> None:
        self.rate_limiter = rate_limiter
        self.abort_event = abort_event or threading.Event()
        self.timeout = float(timeout)
        self.retries = max(1, int(retries))
        self._abort_lock = threading.Lock()
        self._abort_cause: FatalHTTPError | None = None
        self._ssl_context = ssl.create_default_context()
        self._local = threading.local()
        self._conn_lock = threading.Lock()
        self._all_connections: set[http.client.HTTPConnection] = set()
        self._proxies = urllib.request.getproxies()
        self._headers = {
            "Accept": "application/json, text/plain, */*",
            "Accept-Encoding": "gzip",
            "Connection": "keep-alive",
            "User-Agent": "sap-help-downloader/1.0",
        }

    def __enter__(self) -> SapHelpClient:
        return self

    def __exit__(self, *_: Any) -> None:
        self.close()

    @property
    def abort_cause(self) -> FatalHTTPError | None:
        """Return the primary FatalHTTPError that triggered abort, if any."""
        with self._abort_lock:
            return self._abort_cause

    def trigger_abort(self, cause: FatalHTTPError | None = None) -> None:
        """Signal all threads to abort and record the root FatalHTTPError."""
        if cause is not None and not isinstance(cause, DownloadAbortedError):
            with self._abort_lock:
                if self._abort_cause is None:
                    self._abort_cause = cause
        self.abort_event.set()

    def _get_thread_conns(self) -> dict[tuple[str, str, int], http.client.HTTPConnection]:
        conns = getattr(self._local, "conns", None)
        if conns is None:
            conns = {}
            self._local.conns = conns
        return conns

    def _get_connection(self, scheme: str, host: str, port: int) -> http.client.HTTPConnection:
        conns = self._get_thread_conns()
        key = (scheme, host, port)
        conn = conns.get(key)
        if conn is None:
            if scheme == "https":
                conn = http.client.HTTPSConnection(
                    host, port, timeout=self.timeout, context=self._ssl_context
                )
            else:
                conn = http.client.HTTPConnection(host, port, timeout=self.timeout)
            conns[key] = conn
            with self._conn_lock:
                self._all_connections.add(conn)
        return conn

    def _discard_connection(self, key: tuple[str, str, int]) -> None:
        conns = self._get_thread_conns()
        conn = conns.pop(key, None)
        if conn is not None:
            with self._conn_lock:
                self._all_connections.discard(conn)
            try:
                conn.close()
            except OSError:
                pass

    def close(self) -> None:
        """Close all pooled HTTP/HTTPS connections (call after worker threads have joined)."""
        with self._conn_lock:
            conns = list(self._all_connections)
            self._all_connections.clear()
        for conn in conns:
            try:
                conn.close()
            except OSError:
                pass
        if hasattr(self._local, "conns"):
            self._local.conns.clear()

    @staticmethod
    def _decode_json_dict(raw: bytes, url: str) -> dict[str, Any]:
        parsed = json.loads(raw.decode("utf-8"))
        if not isinstance(parsed, dict):
            raise ValueError(f"Expected JSON object from {url}, got {type(parsed).__name__}")
        return parsed

    def _request_once(self, url: str, max_redirects: int = 5) -> dict[str, Any]:
        current_url = url
        for _ in range(max_redirects + 1):
            parsed = urllib.parse.urlsplit(current_url)
            scheme = parsed.scheme.lower()
            if scheme not in ("http", "https") or not parsed.hostname:
                raise ValueError(f"Unsupported URL: {current_url}")

            if scheme in self._proxies:
                req = urllib.request.Request(current_url, headers=self._headers)
                with urllib.request.urlopen(req, timeout=self.timeout, context=self._ssl_context) as resp:
                    raw = resp.read()
                    if "gzip" in (resp.headers.get("Content-Encoding") or "").lower():
                        raw = gzip.decompress(raw)
                return self._decode_json_dict(raw, current_url)

            host = parsed.hostname
            port = parsed.port or (443 if scheme == "https" else 80)
            target = parsed.path or "/"
            if parsed.query:
                target = f"{target}?{parsed.query}"

            key = (scheme, host, port)
            conn = self._get_connection(scheme, host, port)
            try:
                conn.request("GET", target, headers=self._headers)
                resp = conn.getresponse()
                raw = resp.read()
                will_close = resp.will_close or (resp.getheader("Connection") or "").lower() == "close"
                status = resp.status
                reason = resp.reason or ""
                resp_headers = resp.headers
            except BaseException:
                self._discard_connection(key)
                raise

            if will_close:
                self._discard_connection(key)

            if status in (301, 302, 303, 307, 308):
                location = resp_headers.get("Location")
                if not location:
                    raise urllib.error.HTTPError(current_url, status, reason, resp_headers, None)
                current_url = urllib.parse.urljoin(current_url, location)
                continue

            if status >= 400:
                raise urllib.error.HTTPError(current_url, status, reason, resp_headers, None)

            if "gzip" in (resp_headers.get("Content-Encoding") or "").lower():
                raw = gzip.decompress(raw)
            return self._decode_json_dict(raw, current_url)

        raise urllib.error.URLError(f"Too many redirects for {url}")

    def fetch_json(self, url: str, retries: int | None = None) -> dict[str, Any]:
        """Fetch and decode a JSON response with retries, jittered backoff, and abort awareness."""
        max_attempts = max(1, self.retries if retries is None else int(retries))
        last_err: Exception | None = None
        for attempt in range(max_attempts):
            if self.abort_event.is_set():
                raise DownloadAbortedError(url, "aborted after prior 403/429")
            if self.rate_limiter is not None:
                self.rate_limiter.acquire(abort_event=self.abort_event)
            if self.abort_event.is_set():
                raise DownloadAbortedError(url, "aborted after prior 403/429")

            try:
                return self._request_once(url)
            except (
                urllib.error.HTTPError,
                urllib.error.URLError,
                http.client.HTTPException,
                OSError,
                gzip.BadGzipFile,
                zlib.error,
                EOFError,
                json.JSONDecodeError,
                UnicodeDecodeError,
            ) as err:
                last_err = err
                if isinstance(err, urllib.error.HTTPError):
                    if err.code in ABORT_HTTP_STATUS_CODES:
                        fatal = FatalHTTPError(err.code, url, str(err.reason or ""))
                        err.close()
                        self.trigger_abort(fatal)
                        logger.error("Aborting: HTTP %s (%s) for %s", err.code, err.reason, url)
                        raise fatal from err
                    if err.code not in (500, 502, 503, 504):
                        logger.error("Non-retryable HTTP error %s for %s: %s", err.code, url, err)
                        raise

                if self.abort_event.is_set():
                    if isinstance(err, urllib.error.HTTPError):
                        err.close()
                    raise DownloadAbortedError(url, "aborted after prior 403/429") from err

                if attempt + 1 < max_attempts:
                    if isinstance(err, urllib.error.HTTPError):
                        err.close()
                    delay = 0.5 * (2**attempt) * random.uniform(0.8, 1.2)
                    logger.warning(
                        "Attempt %d/%d failed for %s (%s); retrying in %.2fs",
                        attempt + 1,
                        max_attempts,
                        url,
                        err,
                        delay,
                    )
                    if self.abort_event.wait(delay):
                        raise DownloadAbortedError(url, "aborted during retry wait") from err
                else:
                    logger.error("All %d attempts failed for %s: %s", max_attempts, url, err)

        assert last_err is not None
        raise last_err


def fetch_json(
    url: str,
    rate_limiter: RateLimiter | None = None,
    retries: int = DEFAULT_RETRIES,
    abort_event: threading.Event | None = None,
    client: SapHelpClient | None = None,
) -> dict[str, Any]:
    """Fetch and decode a JSON response from SAP Help Portal."""
    if client is not None:
        return client.fetch_json(url, retries=retries)
    with SapHelpClient(rate_limiter=rate_limiter, abort_event=abort_event, retries=retries) as tmp_client:
        return tmp_client.fetch_json(url, retries=retries)


def parse_sap_help_url(url: str) -> tuple[str, dict[str, str]]:
    """Parse a help.sap.com/docs URL into ('product' | 'deliverable', query_params)."""
    parsed = urllib.parse.urlparse(url.strip())
    parts = [urllib.parse.unquote(p) for p in parsed.path.split("/") if p]
    if len(parts) < 2 or parts[0] != "docs":
        raise ValueError(f"Expected /docs/<product>[/<deliverable>[/<topic>]] URL, got: {url}")

    query = urllib.parse.parse_qs(parsed.query)
    version = query["version"][0] if query.get("version") else "LATEST"
    locale = query["locale"][0] if query.get("locale") else ""
    state = query["state"][0] if query.get("state") else ""

    if len(parts) == 2:
        params: dict[str, str] = {"product": parts[1], "version": version}
        if locale:
            params["locale"] = locale
        if state:
            params["state"] = state
        return ("product", params)

    params = {
        "product_url": parts[1],
        "deliverable_url": parts[2],
        "version": version,
    }
    if len(parts) >= 4:
        params["topic_url"] = "/".join(parts[3:])
    if locale:
        params["language"] = locale
    if state:
        params["state"] = state
    return ("deliverable", params)


def collect_toc_tasks(
    nodes: list[dict[str, Any]],
    current_dir: Path,
    deliverable_id: str | int,
    build_no: str | int,
    tasks: list[TopicTask],
    used_paths: set[str] | set[Path],
    deliverable_title: str = "",
    cache_dir: Path | None = None,
) -> None:
    """Recursively walk fullToc and build TopicTask entries mirroring the TOC tree."""
    pad_width = max(2, len(str(len(nodes))))
    budget_limit = 200 if os.name == "nt" else 700
    budget_threshold = max(0, budget_limit - 150)
    cur_len = len(str(current_dir).encode("utf-8"))
    name_budget = 150 if cur_len < budget_threshold else max(32, min(150, budget_limit - cur_len))

    for idx, node in enumerate(nodes, start=1):
        title = str(node.get("t") or "untitled")
        file_path = node.get("u") or ""
        children = node.get("c") or []
        indexed_title = f"{idx:0{pad_width}d} - {sanitize_name(title, max_bytes=name_budget)}"

        if file_path:
            out_file = unique_path(current_dir, indexed_title, ".json", used_paths)
            cpath = cache_file_for(cache_dir, deliverable_id, build_no, file_path) if cache_dir is not None else None
            tasks.append(
                TopicTask(
                    title=title,
                    file_path=file_path,
                    output_path=out_file,
                    deliverable_id=deliverable_id,
                    build_no=build_no,
                    deliverable_title=deliverable_title,
                    cache_path=cpath,
                )
            )

        if children:
            child_dir = unique_path(current_dir, indexed_title, "", used_paths)
            collect_toc_tasks(
                children,
                child_dir,
                deliverable_id,
                build_no,
                tasks,
                used_paths,
                deliverable_title=deliverable_title,
                cache_dir=cache_dir,
            )


def process_topic_group(
    tasks: list[TopicTask],
    cache_dir: Path,
    client: SapHelpClient,
    progress: ProgressTracker | None = None,
    link_mode: str = DEFAULT_LINK_MODE,
) -> tuple[str, list[TopicTask]]:
    """Download a topic JSON once for a group sharing the same file_path and materialize all outputs."""
    primary = tasks[0]
    if progress is not None:
        label = f"{primary.deliverable_title} / {primary.title}" if primary.deliverable_title else primary.title
        progress.start_item(
            label,
            group_key=str(primary.deliverable_id) if primary.deliverable_title else None,
            detail=primary.title,
            group_weight=len(tasks),
        )
    try:
        cpath = primary.cache_path or cache_file_for(
            cache_dir, primary.deliverable_id, primary.build_no, primary.file_path
        )
        try:
            st = cpath.stat()
            is_cached = stat.S_ISREG(st.st_mode) and st.st_size > 0
        except OSError:
            st = None
            is_cached = False

        if is_cached and st is not None:
            for t in tasks:
                materialize_file(cpath, t.output_path, link_mode=link_mode, src_stat=st)
            if progress is not None:
                progress.finish_item("cached")
            return ("cached", tasks)

        query = urllib.parse.urlencode(
            {
                "deliverableInfo": 0,
                "deliverable_id": primary.deliverable_id,
                "buildNo": primary.build_no,
                "file_path": primary.file_path,
            }
        )
        url = f"{BASE_URL}/http.svc/pagecontent?{query}"
        payload = client.fetch_json(url)
        if not isinstance(payload, dict) or payload.get("status") != "OK":
            status_val = payload.get("status") if isinstance(payload, dict) else type(payload).__name__
            raise RuntimeError(f"pagecontent failed for {primary.file_path}: status={status_val!r}")

        write_json_atomic(cpath, payload)
        st_written = cpath.stat()
        for t in tasks:
            materialize_file(cpath, t.output_path, link_mode=link_mode, src_stat=st_written)
        logger.debug("Downloaded topic %s (%s)", primary.title, primary.file_path)
        if progress is not None:
            progress.finish_item("downloaded")
        return ("downloaded", tasks)
    except DownloadAbortedError:
        if progress is not None:
            progress.cancel_item()
        raise
    except FatalHTTPError:
        if progress is not None:
            progress.finish_item("failed")
        raise
    except Exception as err:
        logger.error("Failed topic %s (%s): %s", primary.title, primary.file_path, err)
        if progress is not None:
            progress.finish_item("failed")
        raise


def process_topic(
    task: TopicTask,
    cache_dir: Path,
    client: SapHelpClient,
    progress: ProgressTracker | None = None,
    link_mode: str = DEFAULT_LINK_MODE,
) -> tuple[str, TopicTask]:
    """Download a single topic JSON if not cached, then materialize it to its output path."""
    status, _ = process_topic_group(
        [task], cache_dir, client, progress=progress, link_mode=link_mode
    )
    return (status, task)


def build_cached_toc_index(
    cache_dir: Path,
) -> dict[tuple[str, str, str, str], tuple[str, str, dict[str, Any]]]:
    """Scan cache/<id>_<build>/toc.json files and index the latest build by (loio, version, language, state)."""
    index: dict[tuple[str, str, str, str], tuple[str, str, dict[str, Any]]] = {}
    best_builds: dict[tuple[str, str, str, str], int] = {}
    if not cache_dir.is_dir():
        return index
    for toc_path in cache_dir.glob("*_*/toc.json"):
        folder = toc_path.parent.name
        if "_" not in folder:
            continue
        did, bno = folder.rsplit("_", 1)
        if not (did.isdigit() and bno.isdigit()):
            continue
        data = read_cached_json(toc_path)
        if not isinstance(data, dict) or "deliverable" not in data or "fullToc" not in data:
            continue
        deliv = data["deliverable"]
        if not isinstance(deliv, dict):
            continue
        loio = deliv.get("loio")
        if not loio:
            continue
        key = (
            str(loio),
            str(deliv.get("version", "")),
            str(deliv.get("languageCode", "")),
            str(deliv.get("state", "")),
        )
        build_int = int(bno)
        if build_int >= best_builds.get(key, -1):
            best_builds[key] = build_int
            index[key] = (did, bno, data)
    return index


def resolve_deliverable(
    deliverable_url: str,
    title_hint: str,
    cache_dir: Path,
    client: SapHelpClient | None = None,
    progress: ProgressTracker | None = None,
    cache_only: bool = False,
    cached_toc_index: dict[tuple[str, str, str, str], tuple[str, str, dict[str, Any]]] | None = None,
    rate_limiter: RateLimiter | None = None,
    abort_event: threading.Event | None = None,
) -> ResolvedDeliverable:
    """Resolve deliverable metadata and fullToc (using cache when available)."""
    if progress is not None:
        progress.start_item(title_hint or deliverable_url)
    owned_client: SapHelpClient | None = None
    try:
        kind, meta_params = parse_sap_help_url(deliverable_url)
        if kind != "deliverable":
            raise ValueError(f"Expected deliverable URL, got: {deliverable_url}")

        language = meta_params.get("language", "default")
        state = meta_params.get("state", "PRODUCTION")
        meta_key = f"{meta_params['deliverable_url']}_{meta_params['version']}_{language}_{state}"
        meta_cache_path = cache_dir / "metadata" / f"{sanitize_name(meta_key)}.json"
        meta_data = read_cached_json(meta_cache_path)

        if meta_data is None and cache_only:
            index = cached_toc_index if cached_toc_index is not None else build_cached_toc_index(cache_dir)
            req_lang = meta_params.get("language", "")
            req_state = meta_params.get("state", "")
            exact_key = (
                meta_params["deliverable_url"],
                meta_params["version"],
                req_lang,
                req_state,
            )
            match = index.get(exact_key)
            if match is None and req_lang:
                for (loio, ver, lang, _), val in index.items():
                    if loio == meta_params["deliverable_url"] and ver == meta_params["version"] and lang == req_lang:
                        match = val
                        break
            if match is None:
                for (loio, ver, _, _), val in index.items():
                    if loio == meta_params["deliverable_url"] and ver == meta_params["version"]:
                        match = val
                        break
            if match is None:
                raise RuntimeError(f"Deliverable not found in cache: {title_hint or deliverable_url}")
            deliverable_id, build_no, cached_toc = match
            deliv_info = cached_toc["deliverable"]
            full_toc = cached_toc["fullToc"]
            if progress is not None:
                progress.finish_item("cached")
            return ResolvedDeliverable(
                source_url=deliverable_url,
                title=deliv_info.get("title") or title_hint or meta_params["deliverable_url"],
                deliverable_id=deliverable_id,
                build_no=build_no,
                deliverable={"id": deliverable_id, "buildNo": build_no, **deliv_info},
                full_toc=full_toc,
                product_name=meta_params["product_url"],
                version=deliv_info.get("version") or meta_params["version"],
            )

        if client is None and not cache_only:
            owned_client = SapHelpClient(rate_limiter=rate_limiter, abort_event=abort_event)
            client = owned_client

        if meta_data is None:
            assert client is not None
            meta_url = f"{BASE_URL}/http.svc/deliverableMetadata?{urllib.parse.urlencode(meta_params)}"
            meta_resp = client.fetch_json(meta_url)
            if meta_resp.get("status") != "OK":
                raise RuntimeError(f"deliverableMetadata failed for {deliverable_url}: {meta_resp}")
            meta_data = meta_resp["data"]
            write_json_atomic(meta_cache_path, meta_data)

        deliverable = meta_data["deliverable"]
        deliverable_id = deliverable["id"]
        build_no = deliverable["buildNo"]
        entry_file_path = meta_data.get("filePath") or meta_params.get("topic_url", "")

        deliv_cache_dir = cache_dir / f"{deliverable_id}_{build_no}"
        toc_cache_path = deliv_cache_dir / "toc.json"
        cached_toc = read_cached_json(toc_cache_path)
        if cached_toc is not None:
            deliv_info = cached_toc["deliverable"]
            full_toc = cached_toc["fullToc"]
            status = "cached"
        elif cache_only:
            raise RuntimeError(f"TOC not found in cache: {toc_cache_path}")
        else:
            assert client is not None
            toc_query = urllib.parse.urlencode(
                {
                    "deliverableInfo": 1,
                    "deliverable_id": deliverable_id,
                    "buildNo": build_no,
                    "file_path": entry_file_path,
                }
            )
            toc_url = f"{BASE_URL}/http.svc/pagecontent?{toc_query}"
            toc_resp = client.fetch_json(toc_url)
            if toc_resp.get("status") != "OK":
                raise RuntimeError(f"pagecontent (TOC) failed for {deliverable_url}: {toc_resp}")

            deliv_info = {k: v for k, v in toc_resp["data"]["deliverable"].items() if k != "fullToc"}
            full_toc = toc_resp["data"]["deliverable"]["fullToc"]
            write_json_atomic(toc_cache_path, {"deliverable": deliv_info, "fullToc": full_toc})
            status = "downloaded"

        if progress is not None:
            progress.finish_item(status)
        title = deliv_info.get("title") or title_hint or meta_params["deliverable_url"]
        logger.debug(
            "Resolved deliverable %s (id=%s, buildNo=%s, status=%s)",
            title,
            deliverable_id,
            build_no,
            status,
        )
        return ResolvedDeliverable(
            source_url=deliverable_url,
            title=title,
            deliverable_id=deliverable_id,
            build_no=build_no,
            deliverable={"id": deliverable_id, "buildNo": build_no, **deliv_info},
            full_toc=full_toc,
            product_name=deliverable.get("productName") or meta_params["product_url"],
            version=deliverable.get("version") or meta_params["version"],
        )
    except DownloadAbortedError:
        if progress is not None:
            progress.cancel_item()
        raise
    except FatalHTTPError:
        if progress is not None:
            progress.finish_item("failed")
        raise
    except Exception as err:
        logger.error("Failed resolving deliverable %s: %s", title_hint or deliverable_url, err)
        if progress is not None:
            progress.finish_item("failed")
        raise
    finally:
        if owned_client is not None:
            owned_client.close()


def extract_product_deliverables(
    product_data: dict[str, Any],
) -> tuple[list[DeliverableSpec], list[SkippedLink]]:
    """Split productpage links into downloadable deliverables and skipped links."""
    downloadable: list[DeliverableSpec] = []
    skipped: list[SkippedLink] = []
    seen_urls: set[str] = set()

    for task in product_data.get("kpTasks", []):
        for cat in task.get("contentCategories", []):
            for lk in cat.get("links", []):
                href = (lk.get("href") or "").strip()
                if not href:
                    continue
                title = lk.get("title") or "untitled"
                fmt = lk.get("format") or ""
                parsed = urllib.parse.urlparse(href)

                is_rel_docs = not parsed.scheme and not parsed.netloc and parsed.path.startswith("/docs/")
                is_abs_docs = (
                    parsed.scheme in ("http", "https")
                    and (parsed.hostname or "").lower() == "help.sap.com"
                    and parsed.path.startswith("/docs/")
                )

                if is_rel_docs or is_abs_docs:
                    full_url = f"{BASE_URL}{href}" if is_rel_docs else href
                    dedupe_key = full_url if is_rel_docs else urllib.parse.urlunparse(
                        parsed._replace(scheme="https", netloc="help.sap.com")
                    )
                    if dedupe_key in seen_urls:
                        continue
                    seen_urls.add(dedupe_key)

                    parts = [urllib.parse.unquote(p) for p in parsed.path.split("/") if p]
                    is_locked = bool(lk.get("hasLock")) or (lk.get("canRead") is False)
                    if len(parts) >= 3 and parts[0] == "docs" and parts[1] != "page-not-found":
                        if is_locked:
                            skipped.append(SkippedLink(title=title, format=fmt, url=full_url, reason="locked"))
                        else:
                            downloadable.append(DeliverableSpec(title=title, format=fmt, url=full_url))
                    else:
                        reason = "product_link" if len(parts) == 2 and parts[1] != "page-not-found" else "external"
                        skipped.append(SkippedLink(title=title, format=fmt, url=full_url, reason=reason))
                else:
                    if href in seen_urls:
                        continue
                    seen_urls.add(href)
                    skipped.append(SkippedLink(title=title, format=fmt, url=href, reason="external"))
    return downloadable, skipped


def fetch_product_data(
    params: dict[str, str],
    cache_dir: Path,
    client: SapHelpClient | None = None,
    max_redirects: int = 3,
    cache_only: bool = False,
    rate_limiter: RateLimiter | None = None,
    abort_event: threading.Event | None = None,
) -> dict[str, Any]:
    """Fetch productpage data, following /docs/ redirects (e.g. LATEST -> concrete version)."""
    current_params = dict(params)
    owned_client: SapHelpClient | None = None
    try:
        for _ in range(max_redirects + 1):
            cache_key = (
                f"{current_params['product']}_{current_params['version']}_"
                f"{current_params.get('locale', 'default')}_{current_params.get('state', 'PRODUCTION')}"
            )
            prod_cache_path = cache_dir / "products" / f"{sanitize_name(cache_key)}.json"
            cached = read_cached_json(prod_cache_path)
            if cached is not None:
                logger.debug("Using cached productpage data: %s", prod_cache_path)
                return cached
            if cache_only:
                raise RuntimeError(f"Product data not found in cache: {prod_cache_path}")

            if client is None:
                owned_client = SapHelpClient(rate_limiter=rate_limiter, abort_event=abort_event)
                client = owned_client

            prod_url = f"{BASE_URL}/http.svc/productpage?{urllib.parse.urlencode(current_params)}"
            logger.info("Fetching productpage: %s", prod_url)
            prod_resp = client.fetch_json(prod_url)
            if prod_resp.get("status") != "OK":
                raise RuntimeError(f"productpage failed for {current_params}: {prod_resp}")

            data = prod_resp.get("data", {})
            redirect = data.get("redirect")
            if redirect:
                if not redirect.startswith("/docs/") or redirect.startswith("/docs/page-not-found"):
                    raise RuntimeError(f"productpage returned redirect to {redirect}")
                kind, next_params = parse_sap_help_url(f"{BASE_URL}{redirect}")
                if kind != "product":
                    raise RuntimeError(f"Expected product redirect, got: {redirect}")
                logger.info("Following productpage redirect -> %s", redirect)
                current_params = next_params
                continue

            write_json_atomic(prod_cache_path, data)
            return data

        raise RuntimeError(f"Too many productpage redirects for {params}")
    finally:
        if owned_client is not None:
            owned_client.close()


def _run_concurrent(
    items: list[T],
    worker_fn: Callable[[T], R],
    threads: int,
    progress: ProgressTracker,
    client: SapHelpClient,
) -> tuple[list[tuple[T, R]], list[tuple[T, Exception]]]:
    """Execute worker_fn over items concurrently with abort and KeyboardInterrupt propagation."""
    results: list[tuple[T, R]] = []
    errors: list[tuple[T, Exception]] = []
    if not items:
        progress.finish()
        return results, errors

    max_workers = max(1, min(threads, len(items)))
    executor = ThreadPoolExecutor(max_workers=max_workers)
    try:
        futures = {executor.submit(worker_fn, item): item for item in items}
        for future in as_completed(futures):
            item = futures[future]
            try:
                results.append((item, future.result()))
            except FatalHTTPError as err:
                client.trigger_abort(None if isinstance(err, DownloadAbortedError) else err)
                raise client.abort_cause or err
            except Exception as err:
                errors.append((item, err))
    except BaseException:
        client.abort_event.set()
        raise
    finally:
        executor.shutdown(wait=True, cancel_futures=True)
        progress.finish()
    return results, errors


def resolve_all_deliverables(
    specs: list[DeliverableSpec],
    cache_dir: Path,
    client: SapHelpClient,
    threads: int,
    cache_only: bool,
    cached_toc_index: dict[tuple[str, str, str, str], tuple[str, str, dict[str, Any]]] | None,
    *,
    quiet: bool = False,
    show_workers: bool = False,
) -> tuple[list[ResolvedDeliverable], list[dict[str, str]]]:
    """Resolve metadata and TOCs for all deliverable specs concurrently, preserving catalog order."""
    progress = ProgressTracker(
        "TOCs",
        len(specs),
        min(threads, max(len(specs), 1)),
        clear_workers_on_success=True,
        unit="deliverable",
        download_verb="fetched",
        show_workers=show_workers,
        show_rate=False,
        show_eta=False,
        quiet=quiet,
    )
    results, errs = _run_concurrent(
        specs,
        lambda spec: resolve_deliverable(
            spec.url,
            spec.title,
            cache_dir,
            client=client,
            progress=progress,
            cache_only=cache_only,
            cached_toc_index=cached_toc_index,
        ),
        threads,
        progress,
        client,
    )
    resolved = [res for _, res in results]
    failed = [{"title": spec.title, "url": spec.url, "error": str(err)} for spec, err in errs]
    err_color = _supports_color(sys.stderr)
    err_unicode = _supports_unicode(sys.stderr)
    err_prefix = _style("✗" if err_unicode else "[ERROR]", "31", err_color)
    for fd in failed:
        logger.error("Deliverable %s: %s", fd["title"] or fd["url"], fd["error"])
        title = _sanitize_display_text(fd["title"] or fd["url"])
        err_text = _sanitize_display_text(fd["error"])
        print(f"  {err_prefix} Deliverable {title}: {err_text}", file=sys.stderr)

    order_map = {spec.url: idx for idx, spec in enumerate(specs)}
    resolved.sort(key=lambda d: order_map.get(d.source_url, 0))
    return resolved, failed


def _read_json_if_type(path: Path, expected_type: type[Any]) -> Any | None:
    """Read cached JSON if valid and matching expected_type."""
    data = read_cached_json(path)
    if isinstance(data, expected_type):
        return data
    return None


def plan_deliverable_tasks(
    resolved: list[ResolvedDeliverable],
    product_dir: Path,
    cache_dir: Path,
    existing_manifest: dict[str, Any] | None = None,
) -> tuple[list[tuple[ResolvedDeliverable, Path, list[TopicTask]]], list[TopicTask]]:
    """Create output directories, write deliverable toc.json files, and collect TopicTasks."""
    used_deliv_dirs: set[str] = set()
    existing_folders_by_id: dict[str, str] = {}
    resolved_ids = {str(d.deliverable_id) for d in resolved}

    if isinstance(existing_manifest, dict):
        product_dir_resolved = product_dir.resolve()
        for entry in existing_manifest.get("deliverables", []):
            if not isinstance(entry, dict):
                continue
            folder = entry.get("folder")
            if not isinstance(folder, str) or not folder or len(Path(folder).parts) != 1:
                continue
            candidate = product_dir / folder
            if not candidate.resolve().is_relative_to(product_dir_resolved):
                continue
            did = entry.get("deliverable_id")
            did_str = str(did) if did is not None else ""
            if did_str and did_str in resolved_ids:
                existing_folders_by_id[did_str] = folder
            else:
                used_deliv_dirs.add(_path_collision_key(candidate))

    all_tasks: list[TopicTask] = []
    deliverable_entries: list[tuple[ResolvedDeliverable, Path, list[TopicTask]]] = []

    for deliv in resolved:
        did_str = str(deliv.deliverable_id)
        reused_folder = existing_folders_by_id.get(did_str)
        deliv_dir: Path | None = None
        if reused_folder:
            candidate = product_dir / reused_folder
            key = _path_collision_key(candidate)
            if key not in used_deliv_dirs:
                used_deliv_dirs.add(key)
                deliv_dir = candidate
        if deliv_dir is None:
            deliv_dir = unique_path(product_dir, sanitize_name(deliv.title), "", used_deliv_dirs)

        deliv_dir.mkdir(parents=True, exist_ok=True)
        write_json_atomic(deliv_dir / "toc.json", deliv.full_toc)

        used_topic_paths: set[str] = {
            _path_collision_key(deliv_dir / "toc.json"),
            _path_collision_key(deliv_dir / "manifest.json"),
        }
        deliv_tasks: list[TopicTask] = []
        collect_toc_tasks(
            deliv.full_toc,
            deliv_dir,
            deliv.deliverable_id,
            deliv.build_no,
            deliv_tasks,
            used_topic_paths,
            deliverable_title=deliv.title,
            cache_dir=cache_dir,
        )
        all_tasks.extend(deliv_tasks)
        deliverable_entries.append((deliv, deliv_dir, deliv_tasks))

    return deliverable_entries, all_tasks


def materialize_cached_topics(
    all_tasks: list[TopicTask],
    cache_dir: Path,
    link_mode: str,
    stats: DownloadStats,
    statuses: dict[Path, str],
    *,
    quiet: bool = False,
) -> list[list[TopicTask]]:
    """Materialize cached topic files and return uncached tasks grouped by unique topic key."""
    stat_cache: dict[Path, os.stat_result | None] = {}
    cached_pairs: list[tuple[TopicTask, Path, os.stat_result]] = []
    uncached_map: dict[tuple[str | int, str | int, str], list[TopicTask]] = {}

    for task in all_tasks:
        cpath = task.cache_path or cache_file_for(
            cache_dir, task.deliverable_id, task.build_no, task.file_path
        )
        if cpath not in stat_cache:
            try:
                st = cpath.stat()
                stat_cache[cpath] = st if (stat.S_ISREG(st.st_mode) and st.st_size > 0) else None
            except OSError:
                stat_cache[cpath] = None

        st = stat_cache[cpath]
        if st is not None:
            cached_pairs.append((task, cpath, st))
        else:
            key = (task.deliverable_id, task.build_no, task.file_path)
            uncached_map.setdefault(key, []).append(task)

    if cached_pairs:
        created_dirs: set[Path] = set()
        cache_progress = ProgressTracker(
            "Cache",
            len(cached_pairs),
            1,
            clear_workers_on_success=True,
            unit="topic",
            cache_verb="materialized",
            show_workers=False,
            show_rate=False,
            show_eta=False,
            quiet=quiet,
        )
        try:
            for task, cpath, st in cached_pairs:
                label = f"{task.deliverable_title} / {task.title}" if task.deliverable_title else task.title
                cache_progress.start_item(label)
                try:
                    materialize_file(
                        cpath,
                        task.output_path,
                        link_mode=link_mode,
                        src_stat=st,
                        created_dirs=created_dirs,
                    )
                    stats.cached += 1
                    statuses[task.output_path] = "cached"
                    cache_progress.finish_item("cached")
                except Exception as err:
                    stats.failed += 1
                    statuses[task.output_path] = f"error: {err}"
                    logger.error(
                        "Failed materializing cached topic %s (%s): %s",
                        task.title,
                        task.file_path,
                        err,
                    )
                    cache_progress.finish_item("failed")
        finally:
            cache_progress.finish()

    return list(uncached_map.values())


def download_uncached_topics(
    uncached_groups: list[list[TopicTask]],
    cache_dir: Path,
    client: SapHelpClient,
    threads: int,
    link_mode: str,
    stats: DownloadStats,
    statuses: dict[Path, str],
    *,
    show_workers: bool = False,
    quiet: bool = False,
    group_totals: dict[str, tuple[str, int]] | None = None,
    group_initial_done: dict[str, int] | None = None,
) -> list[str]:
    """Download unique uncached topics concurrently and update stats and statuses."""
    topic_progress = ProgressTracker(
        "Download",
        len(uncached_groups),
        min(threads, max(len(uncached_groups), 1)),
        clear_workers_on_success=True,
        unit="topic",
        download_verb="downloaded",
        show_workers=show_workers,
        show_rate=True,
        show_eta=True,
        quiet=quiet,
        group_totals=group_totals,
        group_initial_done=group_initial_done,
    )
    results, errs = _run_concurrent(
        uncached_groups,
        lambda group: process_topic_group(
            group, cache_dir, client, progress=topic_progress, link_mode=link_mode
        ),
        threads,
        topic_progress,
        client,
    )

    for group, (status, _) in results:
        if status == "downloaded":
            stats.downloaded += len(group)
        elif status == "cached":
            stats.cached += len(group)
        for task in group:
            statuses[task.output_path] = status

    topic_errors: list[str] = []
    for group, err in errs:
        stats.failed += len(group)
        primary = group[0]
        for task in group:
            statuses[task.output_path] = f"error: {err}"
        topic_errors.append(f"[ERROR] {primary.title} ({primary.file_path}): {err}")

    for err_msg in topic_errors:
        logger.error(err_msg)
    err_color = _supports_color(sys.stderr)
    err_unicode = _supports_unicode(sys.stderr)
    err_prefix = _style("✗" if err_unicode else "[ERROR]", "31", err_color)
    for group, err in errs[:10]:
        primary = group[0]
        title = _sanitize_display_text(primary.title)
        fpath = _sanitize_display_text(primary.file_path)
        err_text = _sanitize_display_text(str(err))
        print(f"  {err_prefix} {title} ({fpath}): {err_text}", file=sys.stderr)
    if len(topic_errors) > 10:
        print(
            f"  ... and {len(topic_errors) - 10} more error(s) (see manifest.json or log file for details)",
            file=sys.stderr,
        )
    return topic_errors


def _upsert_by_deliverable(existing: list[dict[str, Any]], incoming: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Merge deliverable entries in place by deliverable_id or folder name."""
    merged = list(existing)
    for item in incoming:
        did_str = str(item.get("deliverable_id", ""))
        folder = item.get("folder")
        replaced = False
        for idx, cur in enumerate(merged):
            if (did_str and str(cur.get("deliverable_id", "")) == did_str) or (
                folder and cur.get("folder") == folder
            ):
                merged[idx] = item
                replaced = True
                break
        if not replaced:
            merged.append(item)
    return merged


def write_manifests(
    url: str,
    kind: str,
    product_name: str,
    version: str,
    product_dir: Path,
    cache_dir: Path,
    deliverable_entries: list[tuple[ResolvedDeliverable, Path, list[TopicTask]]],
    statuses: dict[Path, str],
    stats: DownloadStats,
    external_links: list[SkippedLink],
    failed_deliverables: list[dict[str, str]],
    existing_toc: list[Any] | None = None,
    existing_manifest: dict[str, Any] | None = None,
) -> None:
    """Write per-deliverable manifest.json files and product-level toc.json and manifest.json."""
    new_toc_entries: list[dict[str, Any]] = []
    new_deliv_entries: list[dict[str, Any]] = []

    for deliv, deliv_dir, deliv_tasks in deliverable_entries:
        deliv_stats = {
            "total": len(deliv_tasks),
            "downloaded": sum(1 for t in deliv_tasks if statuses.get(t.output_path) == "downloaded"),
            "cached": sum(1 for t in deliv_tasks if statuses.get(t.output_path) == "cached"),
            "failed": sum(1 for t in deliv_tasks if str(statuses.get(t.output_path, "")).startswith("error:")),
        }
        deliv_manifest = {
            "source_url": deliv.source_url,
            "deliverable": deliv.deliverable,
            "toc_file": "toc.json",
            "stats": deliv_stats,
            "topics": [
                {
                    "title": t.title,
                    "file_path": t.file_path,
                    "output_file": str(t.output_path.relative_to(deliv_dir)),
                    "cache_file": str(
                        t.cache_path
                        or cache_file_for(cache_dir, t.deliverable_id, t.build_no, t.file_path)
                    ),
                    "status": statuses.get(t.output_path, "unknown"),
                }
                for t in deliv_tasks
            ],
        }
        write_json_atomic(deliv_dir / "manifest.json", deliv_manifest)

        folder_rel = str(deliv_dir.relative_to(product_dir))
        new_toc_entries.append(
            {
                "title": deliv.title,
                "folder": folder_rel,
                "deliverable_id": deliv.deliverable_id,
                "buildNo": deliv.build_no,
                "toc": deliv.full_toc,
            }
        )
        new_deliv_entries.append(
            {
                "title": deliv.title,
                "folder": folder_rel,
                "deliverable_id": deliv.deliverable_id,
                "buildNo": deliv.build_no,
                "topic_count": len(deliv_tasks),
            }
        )

    skipped_dicts = [lk.to_dict() for lk in external_links]

    if kind == "deliverable" and isinstance(existing_toc, list):
        product_toc = _upsert_by_deliverable(
            [e for e in existing_toc if isinstance(e, dict)], new_toc_entries
        )
    else:
        product_toc = new_toc_entries
    write_json_atomic(product_dir / "toc.json", product_toc)

    if kind == "deliverable" and isinstance(existing_manifest, dict):
        merged_deliverables = _upsert_by_deliverable(
            [d for d in existing_manifest.get("deliverables", []) if isinstance(d, dict)],
            new_deliv_entries,
        )
        merged_source_url = url
        prev_url = existing_manifest.get("source_url")
        if isinstance(prev_url, str) and prev_url:
            try:
                prev_kind, _ = parse_sap_help_url(prev_url)
                if prev_kind == "product":
                    merged_source_url = prev_url
            except ValueError:
                pass

        merged_external: list[dict[str, str]] = []
        seen_ext: set[str] = set()
        for raw_lk in [*existing_manifest.get("external_links_skipped", []), *skipped_dicts]:
            if not isinstance(raw_lk, dict):
                continue
            lurl = str(raw_lk.get("url", ""))
            if lurl and lurl not in seen_ext:
                seen_ext.add(lurl)
                merged_external.append(raw_lk)

        succeeded_urls = {deliv.source_url for deliv, _, _ in deliverable_entries}
        merged_failed_map: dict[str, dict[str, str]] = {}
        for raw_fd in existing_manifest.get("failed_deliverables", []):
            if not isinstance(raw_fd, dict):
                continue
            furl = str(raw_fd.get("url", ""))
            if furl and furl not in succeeded_urls:
                merged_failed_map[furl] = raw_fd
        for fd in failed_deliverables:
            merged_failed_map[fd["url"]] = fd

        merged_stats = stats.to_dict()
        merged_stats["deliverables"] = len(merged_deliverables)
        merged_stats["total"] = sum(int(d.get("topic_count", 0)) for d in merged_deliverables)

        product_manifest = {
            "source_url": merged_source_url,
            "product": existing_manifest.get("product") or product_name,
            "version": existing_manifest.get("version") or version,
            "toc_file": "toc.json",
            "stats": merged_stats,
            "deliverables": merged_deliverables,
            "external_links_skipped": merged_external,
            "failed_deliverables": list(merged_failed_map.values()),
        }
    else:
        product_manifest = {
            "source_url": url,
            "product": product_name,
            "version": version,
            "toc_file": "toc.json",
            "stats": stats.to_dict(),
            "deliverables": new_deliv_entries,
            "external_links_skipped": skipped_dicts,
            "failed_deliverables": failed_deliverables,
        }

    write_json_atomic(product_dir / "manifest.json", product_manifest)


def print_download_plan(
    product_name: str,
    version: str,
    deliverable_entries: list[tuple[ResolvedDeliverable, Path, list[TopicTask]]],
    statuses: dict[Path, str],
    *,
    show_all: bool = False,
) -> None:
    """Print an aligned per-deliverable download plan summary table."""
    del product_name, version
    rows: list[tuple[int, str, int, int, int]] = []
    total_files = 0
    total_cached = 0
    for idx, (deliv, _, deliv_tasks) in enumerate(deliverable_entries, start=1):
        d_total = len(deliv_tasks)
        d_cached = sum(1 for t in deliv_tasks if statuses.get(t.output_path) == "cached")
        d_to_dl = d_total - d_cached
        rows.append((idx, _sanitize_display_text(deliv.title), d_total, d_cached, d_to_dl))
        total_files += d_total
        total_cached += d_cached

    total_to_dl = total_files - total_cached
    color = _supports_color(sys.stdout)
    unicode = _supports_unicode(sys.stdout)
    sep = "·" if unicode else "-"
    deliv_word = _pluralize(len(rows), "deliverable")
    topic_word = _pluralize(total_files, "topic")
    header = (
        f"Download plan ({len(rows):,} {deliv_word} {sep} "
        f"{total_files:,} {topic_word}: {total_cached:,} cached, {total_to_dl:,} to download):"
    )
    print(f"\n{_style(header, '1', color)}")

    pending = [r for r in rows if r[4] > 0]
    complete = [r for r in rows if r[4] == 0]
    if not show_all and complete and pending:
        complete_topics = sum(r[2] for r in complete)
        c_deliv_word = _pluralize(len(complete), "deliverable")
        c_topic_word = _pluralize(complete_topics, "topic")
        print(
            "  "
            + _style(
                f"{len(complete):,} {c_deliv_word} already cached ({complete_topics:,} {c_topic_word})",
                "2",
                color,
            )
        )
        display_rows = pending
    else:
        display_rows = rows

    if not display_rows:
        print()
        return

    idx_w = len(str(len(rows)))
    num_w = max(len(f"{r[2]:,}") for r in display_rows)
    term_cols = shutil.get_terminal_size((80, 24)).columns
    max_title_len = max(ProgressTracker._display_width(r[1]) for r in display_rows)
    title_w = min(max_title_len, max(24, term_cols - 34))

    for idx, title, d_total, d_cached, d_to_dl in display_rows:
        trunc_title = ProgressTracker._truncate(title, width=title_w)
        pad = " " * max(0, title_w - ProgressTracker._display_width(trunc_title))
        idx_col = _style(f"#{idx:>{idx_w}}", "2", color)
        count_col = f"{d_cached:>{num_w},} / {d_total:>{num_w},}"
        status_col = (
            _style("(cached)", "2", color)
            if d_to_dl == 0
            else f"({d_to_dl:,} to download)"
        )
        print(f"  {idx_col}  {trunc_title}{pad}  {count_col}  {status_col}")
    print()


def run_download(
    url: str,
    output_dir: Path,
    cache_dir: Path,
    threads: int,
    rate_limit: float,
    rate_limiter: RateLimiter | None = None,
    cache_only: bool = False,
    link_mode: str = DEFAULT_LINK_MODE,
    client: SapHelpClient | None = None,
    *,
    show_plan: bool = False,
    show_all_plan: bool = False,
    show_workers: bool = False,
    quiet: bool = False,
) -> dict[str, int]:
    """Download a product catalog or single deliverable following the TOC hierarchy."""
    if link_mode not in LINK_MODES:
        raise ValueError(f"Unsupported link_mode: {link_mode!r}")

    kind, params = parse_sap_help_url(url)
    owned_client: SapHelpClient | None = None
    if client is None:
        if rate_limiter is None:
            rate_limiter = RateLimiter(rate_limit)
        owned_client = SapHelpClient(rate_limiter=rate_limiter)
        active_client = owned_client
    else:
        active_client = client

    try:
        external_links: list[SkippedLink] = []
        if kind == "product":
            product_data = fetch_product_data(
                params, cache_dir, client=active_client, cache_only=cache_only
            )
            product_name = product_data.get("productName") or params["product"]
            version = product_data.get("versionId") or params["version"]
            deliverable_specs, external_links = extract_product_deliverables(product_data)
        else:
            deliverable_specs = [DeliverableSpec(title="", format="", url=url)]
            product_name = params["product_url"]
            version = params["version"]

        if not quiet:
            header_text = _sanitize_display_text(f"{product_name} ({version})")
            print(_style(header_text, "1", _supports_color(sys.stdout)))

        cached_toc_index = build_cached_toc_index(cache_dir) if cache_only else None
        resolved_deliverables, failed_deliverables = resolve_all_deliverables(
            deliverable_specs,
            cache_dir,
            active_client,
            threads,
            cache_only,
            cached_toc_index,
            quiet=quiet,
            show_workers=show_workers,
        )

        if kind == "deliverable" and resolved_deliverables:
            product_name = resolved_deliverables[0].product_name
            version = resolved_deliverables[0].version

        product_dir = output_dir / sanitize_name(f"{product_name} {version}")
        product_dir.mkdir(parents=True, exist_ok=True)

        existing_manifest = _read_json_if_type(product_dir / "manifest.json", dict) if kind == "deliverable" else None
        existing_toc = _read_json_if_type(product_dir / "toc.json", list) if kind == "deliverable" else None

        deliverable_entries, all_tasks = plan_deliverable_tasks(
            resolved_deliverables,
            product_dir,
            cache_dir,
            existing_manifest=existing_manifest,
        )

        stats = DownloadStats(deliverables=len(resolved_deliverables), total=len(all_tasks))
        statuses: dict[Path, str] = {}

        uncached_groups = materialize_cached_topics(
            all_tasks, cache_dir, link_mode, stats, statuses, quiet=quiet
        )
        uncached_count = sum(len(g) for g in uncached_groups)

        if len(deliverable_entries) > 1 or kind == "product":
            logger.info(
                "Download plan for %s (%s): %d deliverable(s), %d file(s) (%d cached, %d to download)",
                product_name,
                version,
                len(deliverable_entries),
                len(all_tasks),
                stats.cached,
                uncached_count,
            )
            if show_plan and not quiet:
                print_download_plan(
                    product_name,
                    version,
                    deliverable_entries,
                    statuses,
                    show_all=show_all_plan,
                )

        if stats.cached > 0:
            logger.info("Skipping %d cached topic(s) (already in cache).", stats.cached)

        if uncached_groups and cache_only:
            for group in uncached_groups:
                for task in group:
                    statuses[task.output_path] = "not_cached"
            logger.info("Skipping %d uncached topic(s) (--cache-only mode).", uncached_count)
            if not quiet:
                color = _supports_color(sys.stdout)
                unicode = _supports_unicode(sys.stdout)
                icon = _style("–" if unicode else "-", "33", color)
                topic_word = _pluralize(uncached_count, "topic")
                meta = _style("(--cache-only)", "2", color)
                print(
                    f"  {icon} {'Download':<8}  {uncached_count:,} uncached {topic_word} skipped {meta}"
                )
        elif uncached_groups:
            group_totals: dict[str, tuple[str, int]] = {}
            group_initial_done: dict[str, int] = {}
            for deliv, _, deliv_tasks in deliverable_entries:
                gid = str(deliv.deliverable_id)
                if gid in group_totals:
                    prev_title, prev_total = group_totals[gid]
                    group_totals[gid] = (prev_title, prev_total + len(deliv_tasks))
                else:
                    group_totals[gid] = (deliv.title, len(deliv_tasks))
                d_cached = sum(1 for t in deliv_tasks if statuses.get(t.output_path) == "cached")
                group_initial_done[gid] = group_initial_done.get(gid, 0) + d_cached
            download_uncached_topics(
                uncached_groups,
                cache_dir,
                active_client,
                threads,
                link_mode,
                stats,
                statuses,
                show_workers=show_workers,
                quiet=quiet,
                group_totals=group_totals,
                group_initial_done=group_initial_done,
            )

        write_manifests(
            url,
            kind,
            product_name,
            version,
            product_dir,
            cache_dir,
            deliverable_entries,
            statuses,
            stats,
            external_links,
            failed_deliverables,
            existing_toc=existing_toc,
            existing_manifest=existing_manifest,
        )
        return stats.to_dict()
    finally:
        if owned_client is not None:
            owned_client.close()


def list_documents(
    url: str,
    cache_dir: Path,
    rate_limiter: RateLimiter | None = None,
    cache_only: bool = False,
    client: SapHelpClient | None = None,
) -> None:
    """List downloadable documents in a product catalog (or topics in a deliverable)."""
    kind, params = parse_sap_help_url(url)
    owned_client: SapHelpClient | None = None
    if client is None:
        owned_client = SapHelpClient(rate_limiter=rate_limiter)
        active_client = owned_client
    else:
        active_client = client

    try:
        if kind == "product":
            product_data = fetch_product_data(
                params, cache_dir, client=active_client, cache_only=cache_only
            )
            product_name = product_data.get("productName") or params["product"]
            version = product_data.get("versionId") or params["version"]
            deliverables, skipped = extract_product_deliverables(product_data)

            print(f"Catalog: {product_name} ({version})")
            print(f"Downloadable documents ({len(deliverables)}):")
            for idx, spec in enumerate(deliverables, start=1):
                fmt = f" [{spec.format}]" if spec.format else ""
                print(f"  {idx:2d}. {spec.title}{fmt} -> {spec.url}")
            if skipped:
                print(f"External/skipped links ({len(skipped)}):")
                for lk in skipped:
                    fmt = f" [{lk.format}]" if lk.format else ""
                    reason = f" [{lk.reason}]" if lk.reason != "external" else ""
                    print(f"  - {lk.title}{fmt}{reason} -> {lk.url}")
            return

        cached_toc_index = build_cached_toc_index(cache_dir) if cache_only else None
        deliv = resolve_deliverable(
            url,
            "",
            cache_dir,
            client=active_client,
            cache_only=cache_only,
            cached_toc_index=cached_toc_index,
        )
        tasks: list[TopicTask] = []
        collect_toc_tasks(
            deliv.full_toc,
            Path("."),
            deliv.deliverable_id,
            deliv.build_no,
            tasks,
            set(),
        )
        print(f"Deliverable: {deliv.title} ({deliv.product_name} {deliv.version})")
        print(f"Topics ({len(tasks)}):")
        for idx, task in enumerate(tasks, start=1):
            print(f"  {idx:3d}. {task.output_path} ({task.file_path})")
    finally:
        if owned_client is not None:
            owned_client.close()


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Download SAP Help Portal product catalog and topic JSONs following the TOC structure."
    )
    parser.add_argument("urls", nargs="+", help="One or more SAP Help Portal /docs/... URLs")
    parser.add_argument("-o", "--output-dir", type=Path, default=DEFAULT_OUTPUT_DIR)
    parser.add_argument("-c", "--cache-dir", type=Path, default=DEFAULT_CACHE_DIR)
    parser.add_argument("-t", "--threads", type=int, default=DEFAULT_THREADS)
    parser.add_argument("-r", "--rate-limit", type=float, default=DEFAULT_RATE_LIMIT)
    parser.add_argument(
        "--link-mode",
        choices=LINK_MODES,
        default=DEFAULT_LINK_MODE,
        help=(
            "How cached topics are written into the output directory: "
            "'copy' (default), 'hardlink' (saves disk space, falls back to copy if unsupported), "
            "or 'symlink'"
        ),
    )
    parser.add_argument(
        "--list-documents",
        action="store_true",
        help="List documents that would be downloaded from the URL(s) without downloading topics",
    )
    parser.add_argument(
        "--cache-only",
        action="store_true",
        help="Regenerate output directly from the local cache without making network requests",
    )
    parser.add_argument(
        "--log-file",
        type=Path,
        default=DEFAULT_LOG_FILE,
        help=f"Path to the log file (default: {DEFAULT_LOG_FILE})",
    )
    parser.add_argument(
        "--log-level",
        default="INFO",
        choices=["DEBUG", "INFO", "WARNING", "ERROR"],
        help="Logging level for the log file (default: INFO)",
    )
    parser.add_argument(
        "--show-plan",
        action="store_true",
        help="Show per-deliverable download plan table before downloading",
    )
    parser.add_argument(
        "--show-workers",
        action="store_true",
        help="Show per-thread worker rows during downloads",
    )
    parser.add_argument(
        "-v",
        "--verbose",
        action="store_true",
        help="Show full download plan (including cached deliverables) and per-thread worker rows",
    )
    parser.add_argument(
        "-q",
        "--quiet",
        action="store_true",
        help="Suppress progress bars and informational output (errors still print to stderr)",
    )
    args = parser.parse_args()

    configure_logging(args.log_file, args.log_level)
    logger.info(
        "Started sap_help_downloader (urls=%s, output_dir=%s, cache_dir=%s, threads=%d, rate_limit=%.1f, link_mode=%s, list_documents=%s, cache_only=%s, show_plan=%s, show_workers=%s, verbose=%s, quiet=%s)",
        args.urls,
        args.output_dir,
        args.cache_dir,
        args.threads,
        args.rate_limit,
        args.link_mode,
        args.list_documents,
        args.cache_only,
        args.show_plan,
        args.show_workers,
        args.verbose,
        args.quiet,
    )

    rate_limiter = RateLimiter(args.rate_limit)
    try:
        if args.list_documents:
            with SapHelpClient(rate_limiter=rate_limiter) as list_client:
                for url in args.urls:
                    logger.info("Listing documents for: %s", url)
                    list_documents(
                        url=url,
                        cache_dir=args.cache_dir,
                        rate_limiter=rate_limiter,
                        cache_only=args.cache_only,
                        client=list_client,
                    )
            return

        show_plan = (args.show_plan or args.verbose) and not args.quiet
        show_all_plan = args.verbose and not args.quiet
        show_workers = (args.show_workers or args.verbose) and not args.quiet

        for idx, url in enumerate(args.urls):
            if idx > 0 and not args.quiet:
                print()
            logger.info("Processing: %s", url)
            stats = run_download(
                url=url,
                output_dir=args.output_dir,
                cache_dir=args.cache_dir,
                threads=args.threads,
                rate_limit=args.rate_limit,
                rate_limiter=rate_limiter,
                cache_only=args.cache_only,
                link_mode=args.link_mode,
                show_plan=show_plan,
                show_all_plan=show_all_plan,
                show_workers=show_workers,
                quiet=args.quiet,
            )
            summary = (
                f"Done ({url}): deliverables={stats['deliverables']}, total={stats['total']}, "
                f"downloaded={stats['downloaded']}, cached={stats['cached']}, failed={stats['failed']}"
            )
            logger.info(summary)
            if not args.quiet:
                color = _supports_color(sys.stdout)
                completed = stats["downloaded"] + stats["cached"]
                skipped = max(0, stats["total"] - completed - stats["failed"])
                topic_word = _pluralize(stats["total"], "topic")
                deliv_word = _pluralize(stats["deliverables"], "deliverable")
                log_note = _style(f"(log: {args.log_file})", "2", color)
                if completed == stats["total"] and stats["failed"] == 0:
                    print(
                        f"Done: {stats['total']:,} {topic_word} across "
                        f"{stats['deliverables']:,} {deliv_word} {log_note}"
                    )
                else:
                    extra_parts: list[str] = []
                    if stats["failed"] > 0:
                        extra_parts.append(_style(f"{stats['failed']:,} failed", "31", color))
                    if skipped > 0:
                        extra_parts.append(_style(f"{skipped:,} skipped", "2", color))
                    suffix = f" ({', '.join(extra_parts)})" if extra_parts else ""
                    print(
                        f"Done: {completed:,}/{stats['total']:,} {topic_word} across "
                        f"{stats['deliverables']:,} {deliv_word}{suffix} {log_note}"
                    )
    except FatalHTTPError as err:
        logger.error("Aborting due to %s", err)
        print(f"\n[ABORT] Stopping download: {err}", file=sys.stderr)
        sys.exit(1)
    except KeyboardInterrupt:
        logger.warning("Interrupted by user (KeyboardInterrupt)")
        print("\n[INTERRUPTED] Stopped by user.", file=sys.stderr)
        sys.exit(130)


if __name__ == "__main__":
    main()
