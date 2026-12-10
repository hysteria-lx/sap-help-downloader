#!/usr/bin/env python3
"""Unit tests for download_sap_help.py."""

from __future__ import annotations

import errno
import gzip
import http.client
import io
import json
import os
import sys
import tempfile
import threading
import unittest
import urllib.error
from pathlib import Path
from typing import Any
from unittest import mock

import download_sap_help as dl


class FakeHTTPResponse:
    """Minimal mock of http.client.HTTPResponse."""

    def __init__(
        self,
        status: int = 200,
        body: bytes = b"{}",
        reason: str = "OK",
        headers: dict[str, str] | None = None,
        will_close: bool = False,
    ) -> None:
        self.status = status
        self._body = body
        self.reason = reason
        self.will_close = will_close
        msg = http.client.HTTPMessage()
        for k, v in (headers or {}).items():
            msg[k] = v
        self.headers = msg
        self.read_calls = 0

    def read(self) -> bytes:
        self.read_calls += 1
        return self._body

    def getheader(self, name: str, default: str | None = None) -> str | None:
        val = self.headers.get(name)
        return val if val is not None else default


class TestRateLimiter(unittest.TestCase):
    """Tests for GCRA RateLimiter."""

    def test_invalid_parameters_rejected(self) -> None:
        for bad_rate in (0, -1, -0.5, float("nan"), float("inf"), float("-inf")):
            with self.subTest(bad_rate=bad_rate):
                with self.assertRaises(ValueError):
                    dl.RateLimiter(bad_rate)
        for bad_burst in (0.5, 0.0, -1.0, float("nan"), float("inf")):
            with self.subTest(bad_burst=bad_burst):
                with self.assertRaises(ValueError):
                    dl.RateLimiter(10.0, burst=bad_burst)

    def test_fractional_rates_and_pacing(self) -> None:
        for rate, expected_interval in ((0.5, 2.0), (2.5, 0.4)):
            with self.subTest(rate=rate):
                limiter = dl.RateLimiter(rate)
                self.assertEqual(limiter.burst, 1.0)
                sleeps: list[float] = []
                with (
                    mock.patch.object(dl.time, "monotonic", return_value=100.0),
                    mock.patch.object(dl.time, "sleep", side_effect=sleeps.append),
                ):
                    limiter.acquire()
                    limiter.acquire()
                    limiter.acquire()
                self.assertEqual(len(sleeps), 2)
                self.assertAlmostEqual(sleeps[0], expected_interval, places=6)
                self.assertAlmostEqual(sleeps[1], expected_interval * 2, places=6)

    def test_burst_then_smooth_pacing(self) -> None:
        limiter = dl.RateLimiter(10.0, burst=3.0)  # interval = 0.1s, burst = 3
        sleeps: list[float] = []
        with (
            mock.patch.object(dl.time, "monotonic", return_value=50.0),
            mock.patch.object(dl.time, "sleep", side_effect=sleeps.append),
        ):
            limiter.acquire()
            limiter.acquire()
            limiter.acquire()
            limiter.acquire()
            limiter.acquire()
        self.assertEqual(len(sleeps), 2)
        self.assertAlmostEqual(sleeps[0], 0.1, places=6)
        self.assertAlmostEqual(sleeps[1], 0.2, places=6)

    def test_abort_event_pre_set_and_mid_wait(self) -> None:
        limiter = dl.RateLimiter(0.5)
        abort_set = threading.Event()
        abort_set.set()
        with self.assertRaises(dl.DownloadAbortedError):
            limiter.acquire(abort_event=abort_set)

        abort_mid = threading.Event()
        limiter.acquire(abort_event=abort_mid)
        timer = threading.Timer(0.03, abort_mid.set)
        timer.start()
        try:
            start = dl.time.monotonic()
            with self.assertRaises(dl.DownloadAbortedError):
                limiter.acquire(abort_event=abort_mid)
            elapsed = dl.time.monotonic() - start
            self.assertLess(elapsed, 0.5)
        finally:
            timer.cancel()


class TestPathAndFilesystemHelpers(unittest.TestCase):
    """Tests for sanitize_name, unique_path, cache_file_for, write_json_atomic, and materialize_file."""

    def test_sanitize_name(self) -> None:
        self.assertEqual(dl.sanitize_name('a\\b/c:d*e?f"g<h>i|j'), "abcdefghij")
        self.assertEqual(dl.sanitize_name("hello\x00\x1f\x7f\n\tworld  ."), "hello world")
        self.assertEqual(dl.sanitize_name("...   "), "untitled")
        self.assertEqual(dl.sanitize_name("CON"), "_CON")
        self.assertEqual(dl.sanitize_name("nul.txt"), "_nul.txt")
        self.assertEqual(dl.sanitize_name("com3"), "_com3")

        long_cjk = "日本語テスト" * 20
        truncated = dl.sanitize_name(long_cjk, max_bytes=40)
        self.assertLessEqual(len(truncated.encode("utf-8")), 40)
        self.assertTrue(len(truncated) > 0)

    def test_unique_path_case_insensitive_and_unicode(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            used: set[str] = set()
            p1 = dl.unique_path(base, "Overview", ".json", used)
            p2 = dl.unique_path(base, "overview", ".json", used)
            p3 = dl.unique_path(base, "OVERVIEW", ".json", used)
            self.assertEqual(p1.name, "Overview.json")
            self.assertEqual(p2.name, "overview_2.json")
            self.assertEqual(p3.name, "OVERVIEW_3.json")

            p_nfc = dl.unique_path(base, "Café", "", used)
            p_nfd = dl.unique_path(base, "Cafe\u0301", "", used)
            self.assertEqual(p_nfc.name, "Café")
            self.assertEqual(p_nfd.name, "Cafe\u0301_2")

            legacy_used: set[Path] = {base / "Toc.json"}
            p_legacy = dl.unique_path(base, "toc", ".json", legacy_used)
            self.assertEqual(p_legacy.name, "toc_2.json")

    def test_cache_file_for_sanitization_and_containment(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cache_dir = Path(tmp)
            normal = dl.cache_file_for(cache_dir, 37703133, 219, "c3a57edc76b84037ac0e0056570527f2.html")
            self.assertEqual(
                normal,
                cache_dir / "37703133_219" / "c3a57edc76b84037ac0e0056570527f2.html.json",
            )

            with_frag = dl.cache_file_for(cache_dir, "1", "2", "sub\\topic.html?foo=1#sec")
            self.assertEqual(with_frag, cache_dir / "1_2" / "sub" / "topic.html.json")

            escaped = dl.cache_file_for(cache_dir, "../1", "2/..", "../../etc/passwd")
            self.assertTrue(escaped.resolve().is_relative_to(cache_dir.resolve()))
            self.assertNotIn("..", escaped.parts)

    def test_collect_toc_tasks_deep_budget(self) -> None:
        long_title = "A" * 140
        node: dict[str, Any] = {"t": long_title, "u": "leaf.html", "c": []}
        for _ in range(10):
            node = {"t": long_title, "u": "", "c": [node]}

        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp) / "Deliverable"
            tasks: list[dl.TopicTask] = []
            dl.collect_toc_tasks([node], base, 1, 1, tasks, set(), cache_dir=Path(tmp) / "cache")
            self.assertEqual(len(tasks), 1)
            leaf_path = tasks[0].output_path
            parent_lengths = [len(p.encode("utf-8")) for p in leaf_path.relative_to(base).parts]
            self.assertEqual(parent_lengths[0], 5 + 140)  # "01 - " + 140 chars
            self.assertLess(parent_lengths[-1], parent_lengths[0])

    def test_write_json_atomic_concurrent_and_cleanup(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "sub" / "data.json"
            errors: list[Exception] = []

            def worker(idx: int) -> None:
                try:
                    for j in range(10):
                        dl.write_json_atomic(target, {"thread": idx, "iter": j})
                except Exception as exc:
                    errors.append(exc)

            threads = [threading.Thread(target=worker, args=(i,)) for i in range(8)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()

            self.assertEqual(errors, [])
            loaded = json.loads(target.read_text(encoding="utf-8"))
            self.assertIn("thread", loaded)
            leftovers = [p for p in target.parent.iterdir() if p.name != "data.json"]
            self.assertEqual(leftovers, [])

            fail_target = Path(tmp) / "sub" / "fail.json"
            with mock.patch("os.replace", side_effect=OSError("disk full")):
                with self.assertRaises(OSError):
                    dl.write_json_atomic(fail_target, {"ok": True})
            self.assertFalse(fail_target.exists())
            leftovers_after = [p for p in fail_target.parent.iterdir() if p.name != "data.json"]
            self.assertEqual(leftovers_after, [])

    def test_materialize_file_modes_and_repair(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "cache" / "topic.json"
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_text('{"status":"OK","body":"hello"}', encoding="utf-8")

            # Copy mode: creates file, skips when up-to-date, repairs 0-byte or stale file
            dst_copy = root / "out" / "copy.json"
            dl.materialize_file(src, dst_copy, link_mode="copy")
            self.assertEqual(dst_copy.read_text(encoding="utf-8"), src.read_text(encoding="utf-8"))

            with mock.patch.object(dl.shutil, "copy2") as mock_copy:
                dl.materialize_file(src, dst_copy, link_mode="copy")
                mock_copy.assert_not_called()

            dst_copy.write_text("", encoding="utf-8")
            dl.materialize_file(src, dst_copy, link_mode="copy")
            self.assertEqual(dst_copy.read_text(encoding="utf-8"), src.read_text(encoding="utf-8"))

            dst_copy.write_text('{"stale":true}', encoding="utf-8")
            dl.materialize_file(src, dst_copy, link_mode="copy")
            self.assertEqual(dst_copy.read_text(encoding="utf-8"), src.read_text(encoding="utf-8"))

            # Symlink mode and replacement by copy mode without mutating src
            dst_sym = root / "out" / "sym.json"
            dl.materialize_file(src, dst_sym, link_mode="symlink")
            self.assertTrue(dst_sym.is_symlink())
            self.assertEqual(Path(os.readlink(dst_sym)), src.resolve())

            dl.materialize_file(src, dst_sym, link_mode="copy")
            self.assertFalse(dst_sym.is_symlink())
            self.assertEqual(dst_sym.read_text(encoding="utf-8"), src.read_text(encoding="utf-8"))

            # Hardlink mode and EXDEV fallback
            dst_hard = root / "out" / "hard.json"
            dl.materialize_file(src, dst_hard, link_mode="hardlink")
            self.assertEqual(dst_hard.stat().st_ino, src.stat().st_ino)

            dst_exdev = root / "out" / "exdev.json"
            with mock.patch("os.link", side_effect=OSError(errno.EXDEV, "cross-device")):
                dl.materialize_file(src, dst_exdev, link_mode="hardlink")
            self.assertTrue(dst_exdev.is_file())
            self.assertNotEqual(dst_exdev.stat().st_ino, src.stat().st_ino)
            self.assertEqual(dst_exdev.read_text(encoding="utf-8"), src.read_text(encoding="utf-8"))


class TestUrlAndCatalogParsing(unittest.TestCase):
    """Tests for parse_sap_help_url, extract_product_deliverables, and resolve_deliverable."""

    def test_parse_sap_help_url(self) -> None:
        kind, params = dl.parse_sap_help_url("https://help.sap.com/docs/SAP_ASE?version=16.1.0.0")
        self.assertEqual(kind, "product")
        self.assertEqual(params, {"product": "SAP_ASE", "version": "16.1.0.0"})

        kind2, params2 = dl.parse_sap_help_url(
            "https://help.sap.com/docs/SAP%20ASE/196e39e13d6f42d3a82b2d244e4551d9/topic.html"
        )
        self.assertEqual(kind2, "deliverable")
        self.assertEqual(
            params2,
            {
                "product_url": "SAP ASE",
                "deliverable_url": "196e39e13d6f42d3a82b2d244e4551d9",
                "version": "LATEST",
                "topic_url": "topic.html",
            },
        )

        with self.assertRaises(ValueError):
            dl.parse_sap_help_url("https://help.sap.com/viewer/p/SAP_ASE")

    def test_extract_product_deliverables(self) -> None:
        product_data = {
            "kpTasks": [
                {
                    "contentCategories": [
                        {
                            "links": [
                                {
                                    "title": "Guide 1",
                                    "format": "html5.uacp",
                                    "href": "/docs/SAP_ASE/loio1?locale=en-US&version=16.1.0.0",
                                },
                                {
                                    "title": "Guide 1 Dup",
                                    "format": "html5.uacp",
                                    "href": "https://help.sap.com/docs/SAP_ASE/loio1?locale=en-US&version=16.1.0.0",
                                },
                                {
                                    "title": "Absolute Deliverable",
                                    "format": "html",
                                    "href": "https://help.sap.com/docs/SAP%20ASE/loio2/intro.html",
                                },
                                {
                                    "title": "Locked Guide",
                                    "format": "html5.uacp",
                                    "href": "/docs/SAP_ASE/loio3",
                                    "hasLock": True,
                                },
                                {
                                    "title": "Unreadable Guide",
                                    "format": "html5.uacp",
                                    "href": "/docs/SAP_ASE/loio4",
                                    "canRead": False,
                                },
                                {
                                    "title": "SySAM",
                                    "format": "html",
                                    "href": "https://help.sap.com/docs/SYSAM",
                                },
                                {
                                    "title": "SAP Note",
                                    "format": "html",
                                    "href": "https://me.sap.com/notes/12345",
                                },
                            ]
                        }
                    ]
                }
            ]
        }

        downloadable, skipped = dl.extract_product_deliverables(product_data)
        self.assertEqual([d.title for d in downloadable], ["Guide 1", "Absolute Deliverable"])
        self.assertEqual(
            [(s.title, s.reason) for s in skipped],
            [
                ("Locked Guide", "locked"),
                ("Unreadable Guide", "locked"),
                ("SySAM", "product_link"),
                ("SAP Note", "external"),
            ],
        )

    def test_resolve_deliverable_without_locale_or_state(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cache_dir = Path(tmp)
            mock_client = mock.MagicMock(spec=dl.SapHelpClient)
            mock_client.fetch_json.side_effect = [
                {
                    "status": "OK",
                    "data": {
                        "deliverable": {
                            "id": 999,
                            "buildNo": 42,
                            "productName": "SAP ASE",
                            "version": "16.1.0.0",
                        },
                        "filePath": "intro.html",
                    },
                },
                {
                    "status": "OK",
                    "data": {
                        "deliverable": {
                            "title": "AMC Guide",
                            "fullToc": [{"t": "Intro", "u": "intro.html", "c": []}],
                        }
                    },
                },
            ]

            res = dl.resolve_deliverable(
                "https://help.sap.com/docs/SAP%20ASE/196e39e13d6f42d3a82b2d244e4551d9/intro.html",
                "AMC Guide",
                cache_dir,
                client=mock_client,
            )
            self.assertEqual(res.deliverable_id, 999)
            self.assertEqual(res.build_no, 42)
            self.assertEqual(res.title, "AMC Guide")
            self.assertTrue(
                (cache_dir / "metadata" / "196e39e13d6f42d3a82b2d244e4551d9_LATEST_default_PRODUCTION.json").is_file()
            )

            with self.assertRaises(ValueError):
                dl.resolve_deliverable("https://help.sap.com/docs/SAP_ASE", "Bad", cache_dir, client=mock_client)


class TestSapHelpClientAndRetries(unittest.TestCase):
    """Tests for SapHelpClient keep-alive pooling, retries, redirects, and aborts."""

    def test_keep_alive_reuse_and_connection_close_eviction(self) -> None:
        conns_created: list[mock.MagicMock] = []

        def make_conn(*args: Any, **kwargs: Any) -> mock.MagicMock:
            c = mock.MagicMock()
            if len(conns_created) == 0:
                c.getresponse.side_effect = [
                    FakeHTTPResponse(200, gzip.compress(b'{"status":"OK","n":1}'), headers={"Content-Encoding": "gzip"}),
                    FakeHTTPResponse(200, b'{"status":"OK","n":2}', headers={"Connection": "close"}, will_close=True),
                ]
            else:
                c.getresponse.side_effect = [
                    FakeHTTPResponse(200, b'{"status":"OK","n":3}'),
                ]
            conns_created.append(c)
            return c

        with (
            mock.patch.object(dl.urllib.request, "getproxies", return_value={}),
            mock.patch("http.client.HTTPSConnection", side_effect=make_conn) as mock_cls,
        ):
            with dl.SapHelpClient(retries=1) as client:
                r1 = client.fetch_json("https://help.sap.com/api/1")
                r2 = client.fetch_json("https://help.sap.com/api/2")
                self.assertEqual(mock_cls.call_count, 1)
                self.assertEqual(r1["n"], 1)
                self.assertEqual(r2["n"], 2)

                r3 = client.fetch_json("https://help.sap.com/api/3")
                self.assertEqual(mock_cls.call_count, 2)
                self.assertEqual(r3["n"], 3)

    def test_redirects_followed(self) -> None:
        conn = mock.MagicMock()
        conn.getresponse.side_effect = [
            FakeHTTPResponse(302, b"redirecting", headers={"Location": "/http.svc/final"}),
            FakeHTTPResponse(200, b'{"status":"OK","done":true}'),
        ]
        with (
            mock.patch.object(dl.urllib.request, "getproxies", return_value={}),
            mock.patch("http.client.HTTPSConnection", return_value=conn),
        ):
            with dl.SapHelpClient(retries=1) as client:
                data = client.fetch_json("https://help.sap.com/http.svc/start")
                self.assertTrue(data["done"])
                self.assertEqual(conn.request.call_count, 2)

    def test_retries_transient_errors_with_jitter_and_eviction(self) -> None:
        transient_errors = [
            http.client.RemoteDisconnected("closed"),
            ConnectionResetError("reset"),
            http.client.IncompleteRead(b"partial"),
            gzip.BadGzipFile("bad gzip"),
            FakeHTTPResponse(503, b"unavailable", reason="Service Unavailable"),
        ]

        for err_or_resp in transient_errors:
            with self.subTest(case=type(err_or_resp).__name__):
                conns: list[mock.MagicMock] = []

                def make_conn(*args: Any, **kwargs: Any) -> mock.MagicMock:
                    c = mock.MagicMock()
                    idx = len(conns)
                    conns.append(c)
                    if isinstance(err_or_resp, FakeHTTPResponse):
                        c.getresponse.side_effect = [
                            err_or_resp,
                            FakeHTTPResponse(200, b'{"status":"OK"}'),
                        ]
                    elif isinstance(err_or_resp, gzip.BadGzipFile):
                        c.getresponse.side_effect = [
                            FakeHTTPResponse(200, b"not-gzip", headers={"Content-Encoding": "gzip"}),
                            FakeHTTPResponse(200, b'{"status":"OK"}'),
                        ]
                    elif idx == 0:
                        c.getresponse.side_effect = err_or_resp
                    else:
                        c.getresponse.return_value = FakeHTTPResponse(200, b'{"status":"OK"}')
                    return c

                with (
                    mock.patch.object(dl.urllib.request, "getproxies", return_value={}),
                    mock.patch("http.client.HTTPSConnection", side_effect=make_conn),
                    mock.patch.object(dl.random, "uniform", return_value=1.0),
                ):
                    with dl.SapHelpClient(retries=2) as client:
                        with mock.patch.object(client.abort_event, "wait", return_value=False) as mock_wait:
                            res = client.fetch_json("https://help.sap.com/http.svc/test")
                            self.assertEqual(res["status"], "OK")
                            mock_wait.assert_called_once_with(0.5)
                        if isinstance(err_or_resp, (FakeHTTPResponse, gzip.BadGzipFile)):
                            self.assertEqual(len(conns), 1)
                        else:
                            self.assertEqual(len(conns), 2)
                            conns[0].close.assert_called()

    def test_403_429_abort_and_404_no_retry_and_non_dict_rejected(self) -> None:
        for code in (403, 429):
            with self.subTest(code=code):
                conn = mock.MagicMock()
                conn.getresponse.return_value = FakeHTTPResponse(code, b"denied", reason="Denied")
                with (
                    mock.patch.object(dl.urllib.request, "getproxies", return_value={}),
                    mock.patch("http.client.HTTPSConnection", return_value=conn),
                ):
                    with dl.SapHelpClient(retries=3) as client:
                        with self.assertRaises(dl.FatalHTTPError) as ctx:
                            client.fetch_json("https://help.sap.com/http.svc/x")
                        self.assertEqual(ctx.exception.status_code, code)
                        self.assertTrue(client.abort_event.is_set())
                        self.assertIs(client.abort_cause, ctx.exception)
                        self.assertEqual(conn.request.call_count, 1)

        # 404 fails without retrying or setting abort_event
        conn404 = mock.MagicMock()
        conn404.getresponse.return_value = FakeHTTPResponse(404, b"missing", reason="Not Found")
        with (
            mock.patch.object(dl.urllib.request, "getproxies", return_value={}),
            mock.patch("http.client.HTTPSConnection", return_value=conn404),
        ):
            with dl.SapHelpClient(retries=3) as client:
                with self.assertRaises(urllib.error.HTTPError) as ctx404:
                    client.fetch_json("https://help.sap.com/http.svc/missing")
                self.assertEqual(ctx404.exception.code, 404)
                ctx404.exception.close()
                self.assertFalse(client.abort_event.is_set())
                self.assertEqual(conn404.request.call_count, 1)

        # Non-dict JSON rejected immediately without retry
        conn_list = mock.MagicMock()
        conn_list.getresponse.return_value = FakeHTTPResponse(200, b"[1, 2, 3]")
        with (
            mock.patch.object(dl.urllib.request, "getproxies", return_value={}),
            mock.patch("http.client.HTTPSConnection", return_value=conn_list),
        ):
            with dl.SapHelpClient(retries=3) as client:
                with self.assertRaises(ValueError):
                    client.fetch_json("https://help.sap.com/http.svc/list")
                self.assertEqual(conn_list.request.call_count, 1)

    def test_abort_wakes_retry_sleep_immediately(self) -> None:
        conn = mock.MagicMock()
        conn.getresponse.return_value = FakeHTTPResponse(503, b"err", reason="Unavailable")
        with (
            mock.patch.object(dl.urllib.request, "getproxies", return_value={}),
            mock.patch("http.client.HTTPSConnection", return_value=conn),
        ):
            with dl.SapHelpClient(retries=3) as client:
                timer = threading.Timer(0.03, client.trigger_abort)
                timer.start()
                try:
                    start = dl.time.monotonic()
                    with self.assertRaises(dl.DownloadAbortedError):
                        client.fetch_json("https://help.sap.com/http.svc/retry")
                    self.assertLess(dl.time.monotonic() - start, 0.4)
                finally:
                    timer.cancel()


class TestTopicValidationAndDeduplication(unittest.TestCase):
    """Tests for topic status validation, duplicate file_path dedupe, and abort accounting."""

    def test_non_ok_status_rejected_without_caching(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache_dir = root / "cache"
            out_path = root / "out" / "01 - Bad.json"
            task = dl.TopicTask(
                title="Bad Topic",
                file_path="bad.html",
                output_path=out_path,
                deliverable_id=10,
                build_no=1,
            )
            mock_client = mock.MagicMock(spec=dl.SapHelpClient)
            mock_client.fetch_json.return_value = {"status": "ERROR", "message": "denied"}

            with self.assertRaises(RuntimeError):
                dl.process_topic_group([task], cache_dir, mock_client)

            cpath = dl.cache_file_for(cache_dir, 10, 1, "bad.html")
            self.assertFalse(cpath.exists())
            self.assertFalse(out_path.exists())

    def test_duplicate_file_path_fetched_once_across_run_download(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache_dir = root / "cache"
            output_dir = root / "out"
            mock_client = mock.MagicMock(spec=dl.SapHelpClient)
            mock_client.abort_event = threading.Event()
            mock_client.abort_cause = None

            def fake_fetch(url: str) -> dict[str, Any]:
                if "deliverableMetadata" in url:
                    return {
                        "status": "OK",
                        "data": {
                            "deliverable": {
                                "id": 100,
                                "buildNo": 5,
                                "productName": "TestProd",
                                "version": "1.0",
                            },
                            "filePath": "shared.html",
                        },
                    }
                if "deliverableInfo=1" in url:
                    return {
                        "status": "OK",
                        "data": {
                            "deliverable": {
                                "title": "Test Guide",
                                "loio": "deliv1",
                                "version": "1.0",
                                "languageCode": "en-US",
                                "state": "PRODUCTION",
                                "fullToc": [
                                    {"t": "Topic A", "u": "shared.html", "c": []},
                                    {"t": "Topic B", "u": "shared.html", "c": []},
                                ],
                            }
                        },
                    }
                return {"status": "OK", "data": {"body": "shared content"}}

            mock_client.fetch_json.side_effect = fake_fetch
            stats = dl.run_download(
                "https://help.sap.com/docs/TestProd/deliv1?version=1.0&locale=en-US&state=PRODUCTION",
                output_dir=output_dir,
                cache_dir=cache_dir,
                threads=4,
                rate_limit=50.0,
                client=mock_client,
            )

            self.assertEqual(stats["total"], 2)
            self.assertEqual(stats["downloaded"], 2)
            self.assertEqual(stats["cached"], 0)
            self.assertEqual(stats["failed"], 0)

            topic_fetches = [
                call.args[0]
                for call in mock_client.fetch_json.call_args_list
                if "deliverableInfo=0" in call.args[0]
            ]
            self.assertEqual(len(topic_fetches), 1)

            guide_dir = output_dir / "TestProd 1.0" / "Test Guide"
            f1 = guide_dir / "01 - Topic A.json"
            f2 = guide_dir / "02 - Topic B.json"
            self.assertEqual(json.loads(f1.read_text(encoding="utf-8")), json.loads(f2.read_text(encoding="utf-8")))

    def test_download_aborted_calls_cancel_item_not_failed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tracker = dl.ProgressTracker("Topics", 2, 1)
            tracker._is_tty = False
            mock_client = mock.MagicMock(spec=dl.SapHelpClient)
            mock_client.fetch_json.side_effect = dl.DownloadAbortedError("https://x", "aborted")
            task = dl.TopicTask(
                title="Topic",
                file_path="t.html",
                output_path=root / "out" / "01 - Topic.json",
                deliverable_id=1,
                build_no=1,
            )
            with self.assertRaises(dl.DownloadAbortedError):
                dl.process_topic_group([task], root / "cache", mock_client, progress=tracker)
            self.assertEqual(tracker.done, 0)
            self.assertEqual(tracker.counts["failed"], 0)
            self.assertEqual(tracker._slots[0]["active"], "idle")


class FakeTTYStringIO(io.StringIO):
    """In-memory UTF-8 TTY stream for testing ProgressTracker rendering."""

    @property
    def encoding(self) -> str:
        return "utf-8"

    def isatty(self) -> bool:
        return True


class TestProgressTracker(unittest.TestCase):
    """Tests for ProgressTracker rendering, throttling, duration formatting, and counts."""

    def test_format_duration(self) -> None:
        self.assertEqual(dl._format_duration(0.0), "0.0s")
        self.assertEqual(dl._format_duration(14.5), "14.5s")
        self.assertEqual(dl._format_duration(59.96), "1m 00s")
        self.assertEqual(dl._format_duration(714.0), "11m 54s")
        self.assertEqual(dl._format_duration(3665.0), "1h 01m 05s")
        self.assertEqual(dl._format_duration(14.6, whole_seconds=True), "15s")
        self.assertEqual(dl._format_duration(701.0, whole_seconds=True), "11m 41s")
        self.assertEqual(dl._format_duration(3900.0, whole_seconds=True), "1h 05m")

    def test_clip_ansi_preserves_escapes_and_resets(self) -> None:
        styled = dl._style("Troubleshooting: Error Messages", "36", True)
        self.assertEqual(dl.ProgressTracker._clip_ansi(styled, 40), styled)

        clipped = dl.ProgressTracker._clip_ansi(styled, 15)
        self.assertTrue(clipped.endswith("...\033[0m"))
        plain = dl._ANSI_RE.sub("", clipped)
        self.assertLessEqual(len(plain), 15)
        self.assertEqual(plain, "Troubleshoot...")

        mixed = dl._style("OK", "32", True) + " plain text tail"
        clipped_mixed = dl.ProgressTracker._clip_ansi(mixed, 10)
        self.assertFalse(clipped_mixed.endswith("\033[0m"))
        self.assertEqual(dl._ANSI_RE.sub("", clipped_mixed), "OK plai...")

    def test_non_tty_milestones_never_skipped_or_duplicated(self) -> None:
        buf = io.StringIO()
        with (
            mock.patch.object(sys.stdout, "isatty", return_value=False),
            mock.patch("sys.stdout", buf),
            mock.patch.object(dl.time, "monotonic", return_value=10.0),
        ):
            tracker = dl.ProgressTracker(
                "Download",
                50,
                1,
                clear_workers_on_success=True,
                unit="topic",
                download_verb="downloaded",
            )
            for i in range(50):
                tracker.start_item(f"Topic {i}")
                tracker.finish_item("downloaded")
            tracker.finish()

        lines = [line for line in buf.getvalue().splitlines() if line.strip()]
        self.assertEqual(len(lines), 3)
        self.assertIn("1/50", lines[0])
        self.assertIn("25/50", lines[1])
        self.assertIn("50 topics downloaded", lines[2])
        self.assertNotIn("50/50", lines[2])
        self.assertNotIn("resolved", tracker.counts)

    def test_tty_render_delay_skips_live_bar_for_instant_phase(self) -> None:
        buf = FakeTTYStringIO()
        times = iter([10.0, 10.02, 10.03, 10.04, 10.05, 10.06])
        with (
            mock.patch("sys.stdout", buf),
            mock.patch.dict(os.environ, {"NO_COLOR": "", "TERM": "xterm-256color"}, clear=False),
            mock.patch.object(dl.time, "monotonic", side_effect=lambda: next(times, 10.08)),
        ):
            tracker = dl.ProgressTracker(
                "TOCs",
                2,
                1,
                unit="deliverable",
                show_rate=False,
                show_eta=False,
                render_delay=0.15,
            )
            tracker.start_item("Guide 1")
            tracker.finish_item("cached")
            tracker.start_item("Guide 2")
            tracker.finish_item("cached")
            tracker.finish()

        out = buf.getvalue()
        plain = dl._ANSI_RE.sub("", out)
        self.assertNotIn("━", plain)
        self.assertNotIn("dl:0", plain)
        self.assertNotIn("err:0", plain)
        self.assertIn("✓ TOCs", plain)
        self.assertIn("2 deliverables", plain)
        self.assertIn("cached", plain)

    def test_tty_live_bar_eta_context_and_errors(self) -> None:
        buf = FakeTTYStringIO()
        clock_now = [100.0]

        def fake_monotonic() -> float:
            return clock_now[0]

        with (
            mock.patch("sys.stdout", buf),
            mock.patch.dict(os.environ, {"NO_COLOR": "", "TERM": "xterm-256color"}, clear=False),
            mock.patch.object(dl.time, "monotonic", side_effect=fake_monotonic),
        ):
            tracker = dl.ProgressTracker(
                "Download",
                10,
                2,
                unit="topic",
                render_delay=0.15,
                group_totals={"1": ("Guide One", 10), "2": ("Guide Two", 5)},
                group_initial_done={"1": 4},
            )
            clock_now[0] = 101.0
            tracker.start_item("Guide One / Topic A", group_key="1", detail="Topic A")

            # Simulate second worker active concurrently on Guide Two
            barrier = threading.Event()
            done_evt = threading.Event()

            def other_worker() -> None:
                clock_now[0] = 101.5
                tracker.start_item("Guide Two / Topic B", group_key="2", detail="Topic B")
                barrier.set()
                done_evt.wait(timeout=2.0)

            t = threading.Thread(target=other_worker)
            t.start()
            self.assertTrue(barrier.wait(timeout=2.0))
            try:
                clock_now[0] = 102.0
                tracker.finish_item("downloaded")
            finally:
                done_evt.set()
                t.join(timeout=2.0)

            clock_now[0] = 102.5
            tracker.finish_item("failed")
            clock_now[0] = 103.0
            tracker.start_item("Guide One / Topic C", group_key="1", detail="Topic C")
            clock_now[0] = 103.5
            tracker.finish()

        plain = dl._ANSI_RE.sub("", buf.getvalue())
        self.assertIn("━", plain)
        self.assertIn("ETA ", plain)
        self.assertIn("/s", plain)
        self.assertIn("Guide One (5/10)", plain)
        self.assertIn("(+1 guide)", plain)
        self.assertNotIn("dl:0", plain)
        self.assertNotIn("cache:0", plain)
        self.assertNotIn("err:0", plain)
        self.assertNotIn("idle", plain)
        self.assertIn("err:1", plain)
        self.assertIn("✗ Download", plain)
        self.assertIn("1 failed", plain)

    def test_tty_show_workers_clears_on_success_and_keeps_on_failure(self) -> None:
        buf_ok = FakeTTYStringIO()
        clock_ok = [10.0]
        with (
            mock.patch("sys.stdout", buf_ok),
            mock.patch.dict(os.environ, {"NO_COLOR": "1"}, clear=False),
            mock.patch.object(dl.time, "monotonic", side_effect=lambda: clock_ok[0]),
        ):
            tracker = dl.ProgressTracker(
                "Download",
                1,
                2,
                clear_workers_on_success=True,
                show_workers=True,
                unit="topic",
                render_delay=0.15,
            )
            clock_ok[0] = 10.5
            tracker.start_item("Topic A")
            clock_ok[0] = 11.2
            tracker.finish_item("downloaded")
            tracker.finish()

        raw_ok = buf_ok.getvalue()
        # NO_COLOR suppresses SGR color codes (only cursor/erase CSI sequences remain)
        self.assertNotIn("\033[32m", raw_ok)
        self.assertNotIn("\033[36m", raw_ok)
        self.assertIn("T01", raw_ok)
        self.assertIn("\033[J", raw_ok)
        final_frame = raw_ok.split("\033[?2026h")[-1]
        self.assertIn("✓ Download", final_frame)
        self.assertNotIn("T01", final_frame)

        buf_err = FakeTTYStringIO()
        clock_err = [10.0]
        with (
            mock.patch("sys.stdout", buf_err),
            mock.patch.dict(os.environ, {"NO_COLOR": "1"}, clear=False),
            mock.patch.object(dl.time, "monotonic", side_effect=lambda: clock_err[0]),
        ):
            tracker_err = dl.ProgressTracker(
                "Download",
                1,
                2,
                clear_workers_on_success=True,
                show_workers=True,
                unit="topic",
                render_delay=0.15,
            )
            clock_err[0] = 10.5
            tracker_err.start_item("Topic Bad")
            clock_err[0] = 11.2
            tracker_err.finish_item("failed")
            tracker_err.finish()

        plain_err = dl._ANSI_RE.sub("", buf_err.getvalue())
        self.assertIn("✗ Download", plain_err)
        self.assertIn("T01    1 err:1", plain_err)

    def test_tty_interrupted_and_quiet(self) -> None:
        buf_int = FakeTTYStringIO()
        with (
            mock.patch("sys.stdout", buf_int),
            mock.patch.dict(os.environ, {"NO_COLOR": "", "TERM": "xterm-256color"}, clear=False),
            mock.patch.object(dl.time, "monotonic", return_value=10.0),
        ):
            tracker = dl.ProgressTracker("Download", 3, 1, unit="topic")
            tracker.start_item("Topic 1")
            tracker.finish_item("downloaded")
            tracker.finish()
        plain_int = dl._ANSI_RE.sub("", buf_int.getvalue())
        self.assertIn("! Download", plain_int)
        self.assertIn("interrupted", plain_int)

        buf_quiet = FakeTTYStringIO()
        with mock.patch("sys.stdout", buf_quiet):
            qtracker = dl.ProgressTracker("Download", 2, 1, quiet=True)
            qtracker.start_item("Topic 1")
            qtracker.finish_item("downloaded")
            qtracker.finish()
        self.assertEqual(buf_quiet.getvalue(), "")

    def test_cancel_item_resets_slot(self) -> None:
        with mock.patch.object(sys.stdout, "isatty", return_value=False):
            tracker = dl.ProgressTracker("Test", 5, 2)
        tracker.start_item("Working")
        slot_idx = tracker._slot_for_current_thread()
        self.assertEqual(tracker._slots[slot_idx]["active"], "Working")
        tracker.cancel_item()
        self.assertEqual(tracker._slots[slot_idx]["active"], "idle")
        self.assertEqual(tracker.done, 0)
        self.assertEqual(tracker.counts["failed"], 0)


class TestManifestMergingAndInterrupt(unittest.TestCase):
    """Tests for single-deliverable manifest merging and KeyboardInterrupt handling."""

    def test_single_deliverable_merges_and_preserves_product_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache_dir = root / "cache"
            output_dir = root / "out"

            def seed_deliverable(did: int, bno: int, loio: str, title: str, topics: list[str]) -> None:
                dl.write_json_atomic(
                    cache_dir / "metadata" / f"{loio}_1.0_en-US_PRODUCTION.json",
                    {
                        "deliverable": {
                            "id": did,
                            "buildNo": bno,
                            "productName": "Test Product",
                            "version": "1.0",
                        },
                        "filePath": topics[0],
                    },
                )
                dl.write_json_atomic(
                    cache_dir / f"{did}_{bno}" / "toc.json",
                    {
                        "deliverable": {
                            "title": title,
                            "loio": loio,
                            "version": "1.0",
                            "languageCode": "en-US",
                            "state": "PRODUCTION",
                        },
                        "fullToc": [{"t": f"Topic {i}", "u": u, "c": []} for i, u in enumerate(topics, 1)],
                    },
                )
                for u in topics:
                    dl.write_json_atomic(cache_dir / f"{did}_{bno}" / f"{u}.json", {"status": "OK", "u": u})

            seed_deliverable(101, 1, "loioA", "Guide A", ["a1.html", "a2.html"])
            seed_deliverable(102, 1, "loioB", "Guide B", ["b1.html"])

            url_a = "https://help.sap.com/docs/TEST_PROD/loioA?version=1.0&locale=en-US&state=PRODUCTION"
            url_b = "https://help.sap.com/docs/TEST_PROD/loioB?version=1.0&locale=en-US&state=PRODUCTION"

            dl.run_download(url_a, output_dir, cache_dir, threads=2, rate_limit=10.0, cache_only=True)
            dl.run_download(url_b, output_dir, cache_dir, threads=2, rate_limit=10.0, cache_only=True)
            # Re-running Guide A should update in place, not duplicate
            dl.run_download(url_a, output_dir, cache_dir, threads=2, rate_limit=10.0, cache_only=True)

            prod_dir = output_dir / "Test Product 1.0"
            manifest = json.loads((prod_dir / "manifest.json").read_text(encoding="utf-8"))
            toc = json.loads((prod_dir / "toc.json").read_text(encoding="utf-8"))

            self.assertEqual([d["deliverable_id"] for d in manifest["deliverables"]], [101, 102])
            self.assertEqual([t["deliverable_id"] for t in toc], [101, 102])
            self.assertEqual(manifest["stats"]["deliverables"], 2)
            self.assertEqual(manifest["stats"]["total"], 3)

            # Product download followed by single-deliverable update preserves product source_url & skipped links
            dl.write_json_atomic(
                cache_dir / "products" / "TEST_PROD_1.0_default_PRODUCTION.json",
                {
                    "productName": "Test Product",
                    "versionId": "1.0",
                    "kpTasks": [
                        {
                            "contentCategories": [
                                {
                                    "links": [
                                        {
                                            "title": "Guide A",
                                            "format": "html5.uacp",
                                            "href": "/docs/TEST_PROD/loioA?version=1.0&locale=en-US&state=PRODUCTION",
                                        },
                                        {
                                            "title": "Ext Note",
                                            "format": "html",
                                            "href": "https://me.sap.com/notes/1",
                                        },
                                    ]
                                }
                            ]
                        }
                    ],
                },
            )
            prod_url = "https://help.sap.com/docs/TEST_PROD?version=1.0"
            dl.run_download(prod_url, output_dir, cache_dir, threads=2, rate_limit=10.0, cache_only=True)
            dl.run_download(url_b, output_dir, cache_dir, threads=2, rate_limit=10.0, cache_only=True)

            manifest2 = json.loads((prod_dir / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest2["source_url"], prod_url)
            self.assertEqual(len(manifest2["external_links_skipped"]), 1)
            self.assertEqual([d["deliverable_id"] for d in manifest2["deliverables"]], [101, 102])

    def test_keyboard_interrupt_sets_abort_and_exits_130(self) -> None:
        client = dl.SapHelpClient(retries=1)
        progress = mock.MagicMock(spec=dl.ProgressTracker)

        def failing_worker(_: int) -> int:
            raise KeyboardInterrupt()

        with self.assertRaises(KeyboardInterrupt):
            dl._run_concurrent([1, 2], failing_worker, 2, progress, client)
        self.assertTrue(client.abort_event.is_set())
        progress.finish.assert_called_once()
        client.close()

        with tempfile.TemporaryDirectory() as tmp:
            log_file = Path(tmp) / "test.log"
            with (
                mock.patch.object(
                    sys,
                    "argv",
                    [
                        "download_sap_help.py",
                        "https://help.sap.com/docs/SAP_ASE?version=16.1.0.0",
                        "--log-file",
                        str(log_file),
                    ],
                ),
                mock.patch.object(dl, "run_download", side_effect=KeyboardInterrupt()),
                mock.patch("sys.stderr", new_callable=io.StringIO),
            ):
                with self.assertRaises(SystemExit) as exit_ctx:
                    dl.main()
                self.assertEqual(exit_ctx.exception.code, 130)


class TestCleanOutputAndCliFlags(unittest.TestCase):
    """Tests for default/plan/verbose/quiet output modes and CLI flags."""

    def _seed_product_cache(self, cache_dir: Path) -> str:
        dl.write_json_atomic(
            cache_dir / "products" / "TEST_PROD_1.0_default_PRODUCTION.json",
            {
                "productName": "Test Product",
                "versionId": "1.0",
                "kpTasks": [
                    {
                        "contentCategories": [
                            {
                                "links": [
                                    {
                                        "title": "Guide Cached",
                                        "format": "html5.uacp",
                                        "href": "/docs/TEST_PROD/loioC?version=1.0&locale=en-US&state=PRODUCTION",
                                    },
                                    {
                                        "title": "Guide Pending",
                                        "format": "html5.uacp",
                                        "href": "/docs/TEST_PROD/loioP?version=1.0&locale=en-US&state=PRODUCTION",
                                    },
                                ]
                            }
                        ]
                    }
                ],
            },
        )
        for did, loio, title, cached_topics, uncached_topics in [
            (201, "loioC", "Guide Cached", ["c1.html", "c2.html"], []),
            (202, "loioP", "Guide Pending", ["p1.html"], ["p2.html"]),
        ]:
            all_topics = cached_topics + uncached_topics
            dl.write_json_atomic(
                cache_dir / "metadata" / f"{loio}_1.0_en-US_PRODUCTION.json",
                {
                    "deliverable": {
                        "id": did,
                        "buildNo": 1,
                        "productName": "Test Product",
                        "version": "1.0",
                    },
                    "filePath": all_topics[0],
                },
            )
            dl.write_json_atomic(
                cache_dir / f"{did}_1" / "toc.json",
                {
                    "deliverable": {
                        "title": title,
                        "loio": loio,
                        "version": "1.0",
                        "languageCode": "en-US",
                        "state": "PRODUCTION",
                    },
                    "fullToc": [
                        {"t": f"Topic {i}", "u": u, "c": []}
                        for i, u in enumerate(all_topics, 1)
                    ],
                },
            )
            for u in cached_topics:
                dl.write_json_atomic(cache_dir / f"{did}_1" / f"{u}.json", {"status": "OK", "u": u})
        return "https://help.sap.com/docs/TEST_PROD?version=1.0"

    def test_run_download_output_modes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache_dir = root / "cache"
            prod_url = self._seed_product_cache(cache_dir)

            buf_default = io.StringIO()
            with mock.patch("sys.stdout", buf_default):
                dl.run_download(
                    prod_url, root / "out1", cache_dir, threads=2, rate_limit=10.0, cache_only=True
                )
            out_default = dl._ANSI_RE.sub("", buf_default.getvalue())
            self.assertIn("Test Product (1.0)", out_default)
            self.assertIn("TOCs", out_default)
            self.assertIn("Cache", out_default)
            self.assertIn("--cache-only", out_default)
            self.assertNotIn("Download plan", out_default)
            self.assertNotIn("already in cache", out_default)

            buf_plan = io.StringIO()
            with mock.patch("sys.stdout", buf_plan):
                dl.run_download(
                    prod_url,
                    root / "out2",
                    cache_dir,
                    threads=2,
                    rate_limit=10.0,
                    cache_only=True,
                    show_plan=True,
                )
            out_plan = dl._ANSI_RE.sub("", buf_plan.getvalue())
            self.assertIn("Download plan (2 deliverables", out_plan)
            self.assertIn("1 deliverable already cached (2 topics)", out_plan)
            self.assertIn("Guide Pending", out_plan)
            self.assertNotIn("Guide Cached", out_plan)

            buf_all = io.StringIO()
            with mock.patch("sys.stdout", buf_all):
                dl.run_download(
                    prod_url,
                    root / "out3",
                    cache_dir,
                    threads=2,
                    rate_limit=10.0,
                    cache_only=True,
                    show_plan=True,
                    show_all_plan=True,
                )
            out_all = dl._ANSI_RE.sub("", buf_all.getvalue())
            self.assertIn("Guide Cached", out_all)
            self.assertIn("Guide Pending", out_all)

            buf_quiet = io.StringIO()
            with mock.patch("sys.stdout", buf_quiet):
                dl.run_download(
                    prod_url,
                    root / "out4",
                    cache_dir,
                    threads=2,
                    rate_limit=10.0,
                    cache_only=True,
                    show_plan=True,
                    quiet=True,
                )
            self.assertEqual(buf_quiet.getvalue(), "")

    def test_main_cli_flags_and_summary(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            log_file = Path(tmp) / "cli.log"
            url = "https://help.sap.com/docs/SAP_ASE?version=16.1.0.0"

            buf = io.StringIO()
            with (
                mock.patch.object(
                    sys,
                    "argv",
                    ["download_sap_help.py", url, "--show-plan", "--show-workers", "--log-file", str(log_file)],
                ),
                mock.patch.object(
                    dl,
                    "run_download",
                    return_value={"deliverables": 2, "total": 10, "downloaded": 4, "cached": 6, "failed": 0},
                ) as mock_run,
                mock.patch("sys.stdout", buf),
            ):
                dl.main()

            self.assertTrue(mock_run.call_args.kwargs["show_plan"])
            self.assertFalse(mock_run.call_args.kwargs["show_all_plan"])
            self.assertTrue(mock_run.call_args.kwargs["show_workers"])
            self.assertFalse(mock_run.call_args.kwargs["quiet"])
            out = dl._ANSI_RE.sub("", buf.getvalue())
            self.assertNotIn("Processing:", out)
            self.assertIn("Done: 10 topics across 2 deliverables", out)

            buf_v = io.StringIO()
            with (
                mock.patch.object(
                    sys,
                    "argv",
                    ["download_sap_help.py", url, "-v", "--log-file", str(log_file)],
                ),
                mock.patch.object(
                    dl,
                    "run_download",
                    return_value={"deliverables": 2, "total": 10, "downloaded": 0, "cached": 6, "failed": 1},
                ) as mock_run_v,
                mock.patch("sys.stdout", buf_v),
            ):
                dl.main()
            self.assertTrue(mock_run_v.call_args.kwargs["show_plan"])
            self.assertTrue(mock_run_v.call_args.kwargs["show_all_plan"])
            self.assertTrue(mock_run_v.call_args.kwargs["show_workers"])
            out_v = dl._ANSI_RE.sub("", buf_v.getvalue())
            self.assertIn("Done: 6/10 topics across 2 deliverables (1 failed, 3 skipped)", out_v)

            buf_q = io.StringIO()
            with (
                mock.patch.object(
                    sys,
                    "argv",
                    ["download_sap_help.py", url, "-q", "-v", "--log-file", str(log_file)],
                ),
                mock.patch.object(
                    dl,
                    "run_download",
                    return_value={"deliverables": 1, "total": 2, "downloaded": 2, "cached": 0, "failed": 0},
                ) as mock_run_q,
                mock.patch("sys.stdout", buf_q),
            ):
                dl.main()
            self.assertTrue(mock_run_q.call_args.kwargs["quiet"])
            self.assertFalse(mock_run_q.call_args.kwargs["show_plan"])
            self.assertEqual(buf_q.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
