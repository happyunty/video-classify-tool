#!/usr/bin/env python3
"""视频分类工具本地网页版（单文件，仅使用 Python 标准库）。

复用同目录 classify.py 核心逻辑，通过 monkeypatch C._http_get_full 采集实时请求与响应事件。
安全策略：GET 页面可无 token 打开，但所有 POST 接口均校验 token（X-Token 或 ?token=）、
Host（仅 127.0.0.1/localhost）及 Origin（若存在须为本机），未通过返回 403。
Allen 制作。
"""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import re
import secrets
import sys
import threading
import time
import urllib.parse
import webbrowser
from collections import deque
from datetime import datetime
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import classify as C  # noqa: E402

WEBUI_LOG_PATH = SCRIPT_DIR / "webui.log"
MAX_LOGS = 300
RE_YEAR_INPUT = re.compile(r"^\d{4}(?:-\d{2}-\d{2})?$")
ALLOWED_LOCAL_HOSTS = {"127.0.0.1", "localhost"}

SOURCE_KEYS = {
    "JavBus": "javbus",
    "Seesaa": "seesaa",
    "JavDB": "javdb",
    "DBJAV": "dbjav",
}


def _extract_host(netloc: str) -> str:
    """从 Host 头提取主机名（去除端口并转小写）。"""
    raw = (netloc or "").strip()
    if not raw:
        return ""
    if raw.startswith("["):
        end = raw.find("]")
        return raw[1:end].lower() if end != -1 else raw.lower()
    return raw.split(":", 1)[0].strip().lower()


def _is_valid_host(host_header: str) -> bool:
    """校验 Host 是否为 127.0.0.1 或 localhost。"""
    return _extract_host(host_header) in ALLOWED_LOCAL_HOSTS


def _is_valid_origin(origin_header: str) -> bool:
    """校验 Origin（若存在）是否为本机 http/https 来源。"""
    if not origin_header:
        return True
    parsed = urllib.parse.urlparse(origin_header.strip())
    if parsed.scheme not in ("http", "https"):
        return False
    return (parsed.hostname or "").lower() in ALLOWED_LOCAL_HOSTS


def _safe_print(msg: str) -> None:
    """Windows 控制台编码容错打印。"""
    try:
        print(msg, flush=True)
    except UnicodeEncodeError:
        enc = getattr(sys.stdout, "encoding", None) or "utf-8"
        safe = msg.encode(enc, errors="replace").decode(enc, errors="replace")
        print(safe, flush=True)


def _strip_input_path(raw: str) -> str:
    """去除用户粘贴路径首尾的空白与成对/单独引号。"""
    text = (raw or "").strip()
    quotes = ('"', "'", "\u201c", "\u201d", "\u2018", "\u2019")
    while text and text[0] in quotes:
        text = text[1:].strip()
    while text and text[-1] in quotes:
        text = text[:-1].strip()
    return text


def _detect_source(url: str) -> Tuple[str, str]:
    """根据 URL 域名识别来源名称与主机名。"""
    if not url:
        return "未知", ""
    host = (urllib.parse.urlparse(url).hostname or "").lower()
    if host in {d.lower() for d in getattr(C, "JAVBUS_DOMAINS", ())}:
        return "JavBus", host
    if any(k in host for k in ("javbus", "busfan", "cdnbus", "dmmsee")):
        return "JavBus", host
    if "seesaawiki" in host:
        return "Seesaa", host
    if "javdb" in host:
        return "JavDB", host
    if "dbjav" in host:
        return "DBJAV", host
    return host or "未知", host


def _compute_counts(rows: List[Dict[str, str]]) -> Dict[str, int]:
    counts = {"auto": 0, "multi": 0, "not_found": 0, "unrecognized": 0, "conflict": 0}
    for row in rows:
        st = row.get("status")
        if st == C.STATUS_AUTO:
            counts["auto"] += 1
        elif st == C.STATUS_MULTI:
            counts["multi"] += 1
        elif st == C.STATUS_NOT_FOUND:
            counts["not_found"] += 1
        elif st == C.STATUS_CONFLICT:
            counts["conflict"] += 1
        else:
            counts["unrecognized"] += 1
    return counts


def _make_row_target(
    filename: str,
    actress: str,
    release_date: str,
    existing_exact: Dict[str, str],
    existing_normalized: Dict[str, str],
) -> str:
    folder_name = C.resolve_actress_folder(
        actress, existing_exact, existing_normalized
    )
    return f"{folder_name}/{filename}"


def _apply_conflict_check(row, rows, target_dir, seen_targets=None):
    """同名冲突判定：与其它可移动行或已存在目标冲突则标冲突（O(n) 预建集合）。"""
    if row.get("status") != C.STATUS_AUTO or not row.get("target_path"):
        return row
    if seen_targets is None:
        seen_targets = {r["target_path"].casefold() for r in rows
                        if r is not row and r.get("status") == C.STATUS_AUTO and r.get("target_path")}
    key = row["target_path"].casefold()
    if key in seen_targets or (target_dir and (target_dir / row["target_path"]).exists()):
        row["status"] = C.STATUS_CONFLICT
    elif seen_targets is not None:
        seen_targets.add(key)
    return row


class AppState:
    """线程安全的运行状态与日志中心。"""

    def __init__(
        self,
        cache_path: Path,
        log_path: Path,
        auth_token: Optional[str] = None,
    ) -> None:
        self.lock = threading.Lock()
        self.io_lock = threading.Lock()
        self.cache_path = cache_path
        self.log_path = log_path
        self.webui_log_path = WEBUI_LOG_PATH
        self.auth_token: str = (auth_token or "").strip() or secrets.token_urlsafe(24)

        self.phase: str = "idle"
        self.mode: str = C.MODE_CLASSIFY
        self.dir_str: str = ""
        self.target_dir: Optional[Path] = None
        self.total: int = 0
        self.done: int = 0
        self.started_at: float = 0.0
        self._start_mono: float = 0.0
        self._elapsed_final: float = 0.0
        self.error: str = ""
        self.current: Dict[str, str] = {
            "code": "",
            "url": "",
            "source": "",
            "result": "",
            "level": "info",
        }
        self.source_hits: Dict[str, int] = {
            "cache": 0,
            "javbus": 0,
            "seesaa": 0,
            "javdb": 0,
            "dbjav": 0,
        }
        self.javdb_skipped: bool = False
        self.current_domain: str = ""
        self.rows: List[Dict[str, str]] = []
        self.logs: deque = deque(maxlen=MAX_LOGS)
        self._scan_code: str = ""
        self._existing_exact: Dict[str, str] = {}
        self._existing_norm: Dict[str, str] = {}

    def add_log(self, level: str, msg: str) -> None:
        ts = datetime.now().strftime("%H:%M:%S")
        full_ts = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        entry = {"time": ts, "level": level, "msg": msg}
        with self.lock:
            self.logs.append(entry)
            if "javdb" in msg.lower() and ("登录墙" in msg or "跳过" in msg):
                self.javdb_skipped = True
        line = f"[{full_ts}] [{level.upper()}] {msg}\n"
        try:
            with self.io_lock:
                self.webui_log_path.parent.mkdir(parents=True, exist_ok=True)
                with self.webui_log_path.open("a", encoding="utf-8") as f:
                    f.write(line)
        except OSError:
            pass

    def reset_for_scan(self, target_dir: Path, mode: str = C.MODE_CLASSIFY) -> None:
        with self.lock:
            self.phase = "scanning"
            self.mode = mode
            self.dir_str = str(target_dir)
            self.target_dir = target_dir
            self.total = 0
            self.done = 0
            self.started_at = time.time()
            self._start_mono = time.monotonic()
            self._elapsed_final = 0.0
            self.error = ""
            self.current = {
                "code": "",
                "url": "",
                "source": "",
                "result": "准备扫描…",
                "level": "info",
            }
            self.source_hits = {
                "cache": 0,
                "javbus": 0,
                "seesaa": 0,
                "javdb": 0,
                "dbjav": 0,
            }
            self.javdb_skipped = False
            self.current_domain = ""
            self.rows = []
            self._scan_code = ""
            self._existing_exact = {}
            self._existing_norm = {}

    def emit_event(self, event: Dict[str, Any]) -> None:
        etype = event.get("type")
        if etype == "request":
            code = str(event.get("code") or "")
            url = str(event.get("url") or "")
            source = str(event.get("source") or "")
            _, host = _detect_source(url)
            with self.lock:
                self.current = {
                    "code": code,
                    "url": url,
                    "source": source,
                    "result": f"正在请求 {source}…",
                    "level": "info",
                }
                if host:
                    self.current_domain = host
            self.add_log("info", f"请求 [{source}] {code or '-'}: {url}")
            return

        if etype == "response":
            url = str(event.get("url") or "")
            final_url = str(event.get("final_url") or url)
            status = event.get("status")
            elapsed = float(event.get("elapsed") or 0.0)
            source, host = _detect_source(final_url or url)
            with self.lock:
                code = self._scan_code
                if host:
                    self.current_domain = host
            lower_final = final_url.lower()
            is_wall = ("login" in lower_final) or ("verify" in lower_final)

            if status is None:
                msg = f"[{source}] {code} 请求超时或连接失败（{elapsed:.2f}s），自动切备用域名/下一来源: {url}"
                result_text = f"超时/连接失败（{elapsed:.2f}s），自动切备用域名/下一来源"
                level = "error"
            elif status == 404:
                msg = f"[{source}] {code} HTTP 404 查无此番号（{elapsed:.2f}s）: {url}"
                result_text = f"HTTP 404 查无此番号（{elapsed:.2f}s）"
                level = "error"
            elif status in (403, 429):
                msg = f"[{source}] {code} HTTP {status} 触发限制（{elapsed:.2f}s），自动切备用域名/跳过: {url}"
                result_text = f"HTTP {status} 触发限制（{elapsed:.2f}s），切备用域名/跳过"
                level = "error"
            elif status != 200:
                msg = f"[{source}] {code} HTTP {status}（{elapsed:.2f}s）: {url}"
                result_text = f"HTTP {status}（{elapsed:.2f}s）"
                level = "error"
            elif is_wall:
                if source == "JavDB" and "login" in lower_final:
                    with self.lock:
                        self.javdb_skipped = True
                    msg = f"[{source}] {code} 遇到登录墙，本次运行自动跳过 JavDB: {final_url}"
                    result_text = "JavDB 遇到登录墙，本次运行已跳过"
                else:
                    msg = f"[{source}] {code} 遇到验证页/登录墙，自动跳过/切备用域名: {final_url}"
                    result_text = "遇到验证页/登录墙，自动跳过/切备用域名"
                level = "warn"
            else:
                msg = f"[{source}] {code} HTTP 200（{elapsed:.2f}s）: {final_url}"
                result_text = f"HTTP 200 响应成功（{elapsed:.2f}s）"
                level = "info"

            with self.lock:
                self.current = {
                    "code": code,
                    "url": final_url or url,
                    "source": source,
                    "result": result_text,
                    "level": level,
                }
            self.add_log(level, msg)

    def snapshot(self) -> Dict[str, Any]:
        with self.lock:
            if self.phase == "scanning" and self._start_mono > 0:
                elapsed = max(0.0, time.monotonic() - self._start_mono)
                eta_sec: Optional[float] = None
                if self.done > 0 and self.total > self.done:
                    eta_sec = round((elapsed / self.done) * (self.total - self.done), 1)
                elif self.done >= self.total and self.total > 0:
                    eta_sec = 0.0
            else:
                elapsed = self._elapsed_final
                eta_sec = 0.0 if self.phase == "done" else None

            return {
                "phase": self.phase,
                "mode": self.mode,
                "dir": self.dir_str,
                "total": self.total,
                "done": self.done,
                "started_at": self.started_at,
                "elapsed": round(elapsed, 1),
                "eta_sec": eta_sec,
                "error": self.error,
                "current": dict(self.current),
                "counts": _compute_counts(self.rows),
                "source_hits": dict(self.source_hits),
                "javdb_skipped": self.javdb_skipped,
                "current_domain": self.current_domain,
                "rows": [dict(r) for r in self.rows],
                "logs": list(self.logs),
            }


def _install_http_hook(state: AppState) -> None:
    """包装 classify._http_get_full 以采集请求/响应实时事件（不改 classify.py）。"""
    orig = getattr(C, "_http_get_full_orig", None)
    if orig is None:
        orig = C._http_get_full
        setattr(C, "_http_get_full_orig", orig)

    def wrapped_http_get_full(
        url: str, accept_language: Optional[str] = None
    ):
        source, _host = _detect_source(url)
        with state.lock:
            code = state._scan_code
        state.emit_event(
            {
                "type": "request",
                "code": code,
                "url": url,
                "source": source,
            }
        )
        t0 = time.monotonic()
        try:
            text, final_url, status = orig(url, accept_language=accept_language)
        except Exception:
            elapsed = time.monotonic() - t0
            state.emit_event(
                {
                    "type": "response",
                    "url": url,
                    "final_url": url,
                    "status": None,
                    "elapsed": elapsed,
                }
            )
            raise
        elapsed = time.monotonic() - t0
        state.emit_event(
            {
                "type": "response",
                "url": url,
                "final_url": final_url,
                "status": status,
                "elapsed": elapsed,
            }
        )
        return text, final_url, status

    C._http_get_full = wrapped_http_get_full


def _run_scan(state: AppState, target_dir: Path, online: bool, mode: str = C.MODE_CLASSIFY) -> None:
    """后台扫描线程（逻辑对齐 classify.build_plan）。"""
    try:
        # 每次新扫描重置单次运行熔断与统计
        if hasattr(C, "_JAVBUS_WALLED_DOMAINS"):
            C._JAVBUS_WALLED_DOMAINS.clear()
        if hasattr(C, "_JAVDB_LOGIN_WALLED"):
            C._JAVDB_LOGIN_WALLED = False
        if hasattr(C, "ONLINE_STATS"):
            C.ONLINE_STATS["requests"] = 0
            C.ONLINE_STATS["hits"] = 0

        mode_label = ("改名模式" if mode == C.MODE_RENAME else "分类模式") + " · " + ("联网查番号" if online else "仅离线缓存")
        state.add_log("info", f"开始扫描目录: {target_dir}（{mode_label}；扫描预览会批量写缓存，含查不到的负缓存记账，不移动文件）")

        cache = C.load_cache(state.cache_path)
        existing_exact, existing_norm = C.scan_existing_actress_dirs(target_dir)
        videos = C.scan_videos(target_dir)

        with state.lock:
            state.total = len(videos)
            state._existing_exact = existing_exact
            state._existing_norm = existing_norm

        state.add_log(
            "info",
            f"共发现 {len(videos)} 个顶层视频文件，本地缓存 {len(cache)} 条记录",
        )

        rows: List[Dict[str, str]] = []
        seen_targets = set()
        pending_cache: List[Dict[str, str]] = []
        def flush_pending():
            if pending_cache:
                C.append_cache_records(state.cache_path, pending_cache)
                pending_cache.clear()
        for idx, video in enumerate(videos, start=1):
            filename = video.name
            code = C.extract_code(filename)

            with state.lock:
                state._scan_code = code

            if not code:
                row = {
                    "filename": filename,
                    "code": "",
                    "actress": "",
                    "title": "",
                    "new_filename": filename,
                    "release_date": "",
                    "target_path": "",
                    "source_url": "",
                    "status": C.STATUS_UNRECOGNIZED,
                }
                rows.append(row)
                with state.lock:
                    state.rows.append(row)
                    state.done = idx
                    state.current = {
                        "code": "未识别",
                        "url": "",
                        "source": "",
                        "result": f"未识别番号: {filename}",
                        "level": "warn",
                    }
                state.add_log("warn", f"未识别番号: {filename}")
                continue

            record = cache.get(code)
            if record is not None:
                with state.lock:
                    state.source_hits["cache"] += 1
                    state.current = {
                        "code": code,
                        "url": record.get("source_url", ""),
                        "source": "缓存",
                        "result": f"缓存命中: {record.get('actresses', '')}",
                        "level": "ok",
                    }
                state.add_log(
                    "ok",
                    f"缓存命中 {code} -> {record.get('actresses', '')} ({record.get('release_date', '')})",
                )
                negative = record.get("source_url") == "not_found" and not (record.get("actresses") or "").strip()
                if negative and online and not C.cache_check_fresh(record):
                    online_record = C.lookup_online(code)
                    record = online_record or C.negative_cache_record(code)
                    pending_cache.append(record)
                    cache[code] = record
                elif (
                    mode == C.MODE_RENAME and online and not negative
                    and not (record.get("title") or "").strip()
                    and record.get("source_url") != "manual"
                    and not C.cache_check_fresh(record)
                ):
                    online_record = C.lookup_online(code)
                    record = dict(record)
                    record["checked_at"] = datetime.now().strftime("%Y-%m-%d")
                    if online_record and (online_record.get("title") or "").strip():
                        record["title"] = online_record["title"]
                        state.add_log("ok", f"补查作品名 {code} -> {record['title']}")
                    pending_cache.append(record)
                    cache[code] = record
            elif online:
                with state.lock:
                    state.current = {
                        "code": code,
                        "url": "",
                        "source": "联网",
                        "result": f"缓存未命中，开始联网查询 {code}…",
                        "level": "info",
                    }
                state.add_log("info", f"缓存未命中，联网查询 {code}…")
                online_record = C.lookup_online(code)
                if getattr(C, "_JAVDB_LOGIN_WALLED", False):
                    with state.lock:
                        if not state.javdb_skipped:
                            state.javdb_skipped = True
                if online_record is not None:
                    pending_cache.append(online_record)
                    cache[code] = online_record
                    record = online_record
                    src_name, src_host = _detect_source(
                        online_record.get("source_url", "")
                    )
                    hit_key = SOURCE_KEYS.get(src_name)
                    with state.lock:
                        if hit_key:
                            state.source_hits[hit_key] += 1
                        if src_host:
                            state.current_domain = src_host
                        state.current = {
                            "code": code,
                            "url": online_record.get("source_url", ""),
                            "source": src_name,
                            "result": f"{src_name} 命中: {online_record.get('actresses', '')}（已写缓存）",
                            "level": "ok",
                        }
                    state.add_log(
                        "ok",
                        f"[{src_name}] 命中 {code} -> {online_record.get('actresses', '')} "
                        f"({online_record.get('release_date', '')})，已写入缓存",
                    )
                else:
                    record = C.negative_cache_record(code)
                    pending_cache.append(record)
                    cache[code] = record
                    with state.lock:
                        state.current = {
                            "code": code, "url": "", "source": "联网",
                            "result": f"{code} 全部来源均未查到（已记负缓存，30天内不重复联网）",
                            "level": "error",
                        }
                    state.add_log("error", f"查不到 {code}（{filename}，已记负缓存）")

            if record is None and not online:
                with state.lock:
                    state.current = {
                        "code": code,
                        "url": "",
                        "source": "离线",
                        "result": f"离线模式未命中缓存: {code}",
                        "level": "warn",
                    }
                state.add_log("warn", f"离线未命中 {code}（{filename}）")
            row = C.make_plan_row(
                filename, code, record, existing_exact, existing_norm, mode
            )
            _apply_conflict_check(row, rows, target_dir, seen_targets)
            if len(pending_cache) >= 25:
                flush_pending()

            rows.append(row)
            with state.lock:
                state.rows.append(row)
                state.done = idx

        flush_pending()
        rows.sort(
            key=lambda r: (
                C.STATUS_ORDER.get(r["status"], 99),
                r["actress"],
                r["release_date"],
                r["filename"],
            )
        )
        counts = _compute_counts(rows)
        with state.lock:
            state.rows = rows
            state._scan_code = ""
            state._elapsed_final = max(0.0, time.monotonic() - state._start_mono)
            state.phase = "done"
            state.current = {
                "code": "已完成",
                "url": "",
                "source": "",
                "result": (
                    f"扫描完成：单人 {counts['auto']}，多人 {counts['multi']}，"
                    f"查不到 {counts['not_found']}，未识别 {counts['unrecognized']}"
                ),
                "level": "ok",
            }
        state.add_log(
            "ok",
            f"扫描完成（共 {len(rows)} 个）：单人 {counts['auto']} / "
            f"多人 {counts['multi']} / 查不到 {counts['not_found']} / 未识别 {counts['unrecognized']}",
        )
    except Exception as exc:
        with state.lock:
            state._scan_code = ""
            state._elapsed_final = (
                max(0.0, time.monotonic() - state._start_mono)
                if state._start_mono > 0
                else 0.0
            )
            state.phase = "error"
            state.error = str(exc)
            state.current = {
                "code": "出错",
                "url": "",
                "source": "",
                "result": f"扫描失败: {exc}",
                "level": "error",
            }
        state.add_log("error", f"扫描失败: {exc}")


HTML_PAGE = r"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>视频分类工具</title>
<style>
  :root {
    --bg1: #1e2247;
    --bg2: #352a6b;
    --panel: rgba(255, 255, 255, 0.08);
    --panel-strong: rgba(18, 20, 44, 0.72);
    --border: rgba(255, 255, 255, 0.16);
    --text: #f5f7ff;
    --text-soft: #d4daf5;
    --green: #16a34a;
    --green-bright: #22c55e;
    --yellow: #d97706;
    --yellow-bright: #f59e0b;
    --red: #dc2626;
    --red-bright: #ef4444;
    --gray: #64748b;
    --accent: #6366f1;
    --accent-hover: #4f46e5;
  }
  * { box-sizing: border-box; }
  body {
    margin: 0;
    min-height: 100vh;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "Microsoft YaHei", "PingFang SC", sans-serif;
    font-size: 16px;
    line-height: 1.5;
    color: var(--text);
    background: linear-gradient(135deg, var(--bg1) 0%, var(--bg2) 100%);
    background-attachment: fixed;
  }
  .container {
    max-width: 1220px;
    margin: 0 auto;
    padding: 24px 20px 40px;
  }
  header {
    display: flex;
    align-items: baseline;
    justify-content: space-between;
    gap: 16px;
    margin-bottom: 18px;
    flex-wrap: wrap;
  }
  h1 {
    margin: 0;
    font-size: 32px;
    font-weight: 800;
    letter-spacing: 0.5px;
  }
  .status-pill {
    display: inline-block;
    padding: 6px 16px;
    border-radius: 999px;
    font-weight: 700;
    font-size: 16px;
    background: rgba(255, 255, 255, 0.14);
    border: 1px solid var(--border);
  }
  .card {
    background: var(--panel);
    border: 1px solid var(--border);
    border-radius: 16px;
    padding: 18px 20px;
    margin-bottom: 18px;
    box-shadow: 0 10px 28px rgba(8, 10, 28, 0.28);
  }
  .folder-row {
    display: flex;
    gap: 12px;
    align-items: center;
    flex-wrap: wrap;
  }
  .path-input {
    flex: 1 1 420px;
    min-width: 240px;
    padding: 13px 16px;
    font-size: 17px;
    color: var(--text);
    background: rgba(12, 14, 34, 0.65);
    border: 2px solid var(--border);
    border-radius: 12px;
    outline: none;
  }
  .path-input:focus {
    border-color: #818cf8;
  }
  .checkbox-wrap {
    display: inline-flex;
    align-items: center;
    gap: 8px;
    font-size: 16px;
    font-weight: 600;
    padding: 10px 14px;
    border-radius: 12px;
    background: rgba(12, 14, 34, 0.4);
    border: 1px solid var(--border);
    cursor: pointer;
    user-select: none;
  }
  .checkbox-wrap input {
    width: 19px;
    height: 19px;
    accent-color: #22c55e;
    cursor: pointer;
  }
  .hint {
    margin: 10px 0 0;
    font-size: 16px;
    color: var(--text-soft);
  }
  button {
    font-family: inherit;
    font-size: 17px;
    font-weight: 700;
    color: #fff;
    background: var(--accent);
    border: none;
    border-radius: 12px;
    padding: 12px 22px;
    cursor: pointer;
    transition: transform 0.08s ease, opacity 0.15s ease, background 0.15s ease;
  }
  button:hover:not(:disabled) {
    background: var(--accent-hover);
    transform: translateY(-1px);
  }
  button:disabled {
    opacity: 0.45;
    cursor: not-allowed;
    transform: none;
  }
  .btn-scan {
    background: linear-gradient(135deg, #4f46e5, #7c3aed);
    padding: 13px 26px;
  }
  .btn-scan:hover:not(:disabled) {
    background: linear-gradient(135deg, #4338ca, #6d28d9);
  }
  .btn-apply {
    background: linear-gradient(135deg, #16a34a, #15803d);
    padding: 15px 30px;
    font-size: 19px;
  }
  .btn-apply:hover:not(:disabled) {
    background: linear-gradient(135deg, #15803d, #166534);
  }
  .btn-undo {
    background: linear-gradient(135deg, #475569, #334155);
    padding: 15px 28px;
    font-size: 19px;
  }
  .btn-undo:hover:not(:disabled) {
    background: linear-gradient(135deg, #334155, #1e293b);
  }
  .btn-multi {
    background: #d97706;
    padding: 8px 14px;
    font-size: 16px;
  }
  .btn-multi:hover:not(:disabled) { background: #b45309; }
  .btn-fill {
    background: #dc2626;
    padding: 8px 14px;
    font-size: 16px;
  }
  .btn-fill:hover:not(:disabled) { background: #b91c1c; }

  .summary-grid {
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    gap: 16px;
    margin-bottom: 10px;
  }
  @media (max-width: 760px) {
    .summary-grid { grid-template-columns: 1fr; }
  }
  .stat-card {
    border-radius: 16px;
    padding: 20px 22px;
    display: flex;
    flex-direction: column;
    gap: 6px;
    box-shadow: 0 10px 24px rgba(0, 0, 0, 0.25);
  }
  .stat-card.green { background: linear-gradient(135deg, #16a34a, #15803d); }
  .stat-card.yellow { background: linear-gradient(135deg, #d97706, #b45309); }
  .stat-card.red { background: linear-gradient(135deg, #dc2626, #b91c1c); }
  .stat-label {
    font-size: 18px;
    font-weight: 700;
  }
  .stat-num {
    font-size: 48px;
    font-weight: 900;
    line-height: 1.05;
    font-variant-numeric: tabular-nums;
  }
  .summary-total {
    font-size: 18px;
    font-weight: 600;
    color: var(--text);
    margin: 4px 2px 18px;
  }

  .progress-head {
    display: flex;
    align-items: baseline;
    justify-content: space-between;
    gap: 16px;
    flex-wrap: wrap;
    margin-bottom: 10px;
  }
  .pct-big {
    font-size: 40px;
    font-weight: 900;
    font-variant-numeric: tabular-nums;
    line-height: 1;
  }
  .progress-meta {
    font-size: 17px;
    font-weight: 600;
    color: var(--text);
    display: flex;
    gap: 18px;
    flex-wrap: wrap;
  }
  .bar-track {
    width: 100%;
    height: 18px;
    border-radius: 999px;
    background: rgba(12, 14, 34, 0.65);
    overflow: hidden;
    border: 1px solid var(--border);
    margin-bottom: 16px;
  }
  .bar-fill {
    height: 100%;
    width: 0%;
    background: linear-gradient(90deg, #22c55e, #6366f1);
    border-radius: 999px;
    transition: width 0.25s ease;
  }
  .now-box {
    background: var(--panel-strong);
    border: 1px solid var(--border);
    border-radius: 14px;
    padding: 16px 18px;
    margin-bottom: 14px;
  }
  .now-top {
    display: flex;
    align-items: center;
    gap: 14px;
    flex-wrap: wrap;
    margin-bottom: 8px;
  }
  .now-title {
    font-size: 16px;
    font-weight: 700;
    color: var(--text-soft);
  }
  .now-code {
    font-size: 28px;
    font-weight: 900;
    letter-spacing: 0.5px;
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  }
  .now-url {
    display: block;
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 16px;
    color: #93c5fd;
    word-break: break-all;
    text-decoration: underline;
    margin-bottom: 8px;
  }
  .now-url:empty { display: none; }
  .now-result {
    font-size: 17px;
    font-weight: 700;
    padding: 8px 12px;
    border-radius: 10px;
    background: rgba(255, 255, 255, 0.08);
  }
  .now-result.ok { background: rgba(22, 163, 74, 0.35); color: #dcfce7; }
  .now-result.warn { background: rgba(217, 119, 6, 0.4); color: #fef3c7; }
  .now-result.error { background: rgba(220, 38, 38, 0.42); color: #fee2e2; }

  .source-tags {
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    align-items: center;
  }
  .tag {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    padding: 6px 14px;
    border-radius: 999px;
    font-size: 16px;
    font-weight: 700;
    background: rgba(255, 255, 255, 0.14);
    border: 1px solid var(--border);
  }
  .tag.skip {
    background: #d97706;
    border-color: #f59e0b;
    color: #fff;
  }
  .tag.domain {
    background: rgba(79, 70, 229, 0.45);
    border-color: rgba(129, 140, 248, 0.65);
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  }

  .table-wrap {
    overflow-x: auto;
  }
  table {
    width: 100%;
    border-collapse: separate;
    border-spacing: 0 8px;
    min-width: 780px;
  }
  th {
    text-align: left;
    padding: 10px 14px;
    font-size: 16px;
    font-weight: 700;
    color: var(--text-soft);
  }
  tbody tr {
    background: rgba(16, 18, 42, 0.7);
  }
  tbody td {
    padding: 13px 14px;
    font-size: 16px;
    vertical-align: middle;
    word-break: break-word;
  }
  tbody tr td:first-child {
    border-top-left-radius: 10px;
    border-bottom-left-radius: 10px;
    border-left: 7px solid var(--gray);
  }
  tbody tr td:last-child {
    border-top-right-radius: 10px;
    border-bottom-right-radius: 10px;
    white-space: nowrap;
  }
  tr.st-auto td:first-child { border-left-color: var(--green-bright); }
  tr.st-multi td:first-child { border-left-color: var(--yellow-bright); }
  tr.st-notfound td:first-child { border-left-color: var(--red-bright); }
  tr.st-unrec td:first-child { border-left-color: var(--gray); }

  .badge {
    display: inline-block;
    padding: 5px 12px;
    border-radius: 8px;
    font-size: 16px;
    font-weight: 800;
    color: #fff;
    white-space: nowrap;
  }
  .badge.auto { background: var(--green); }
  .badge.multi { background: var(--yellow); }
  .badge.notfound { background: var(--red); }
  .badge.unrec { background: var(--gray); }

  .empty-row {
    text-align: center;
    padding: 26px !important;
    font-size: 17px;
    color: var(--text-soft);
    border-left: none !important;
  }

  .actions-bar {
    display: flex;
    gap: 16px;
    align-items: center;
    flex-wrap: wrap;
    margin-bottom: 18px;
  }

  .notice-banner {
    padding: 12px 16px;
    border-radius: 12px;
    font-size: 16px;
    font-weight: 700;
    margin-bottom: 14px;
    display: none;
  }
  .notice-banner.show { display: block; }
  .notice-banner.ok { background: rgba(22, 163, 74, 0.4); border: 1px solid #22c55e; }
  .notice-banner.warn { background: rgba(217, 119, 6, 0.45); border: 1px solid #f59e0b; }
  .notice-banner.error { background: rgba(220, 38, 38, 0.45); border: 1px solid #ef4444; }
  .notice-details {
    margin: 8px 0 0;
    padding-left: 20px;
    font-size: 15px;
    font-weight: 600;
    line-height: 1.5;
    word-break: break-all;
  }
  .notice-details:empty { display: none; }

  details.log-box summary {
    cursor: pointer;
    font-size: 18px;
    font-weight: 700;
    padding: 4px 0;
    user-select: none;
  }
  .log-list {
    margin-top: 12px;
    max-height: 320px;
    overflow-y: auto;
    background: rgba(8, 10, 26, 0.8);
    border: 1px solid var(--border);
    border-radius: 12px;
    padding: 12px 14px;
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 15px;
    line-height: 1.55;
  }
  .log-item { padding: 3px 0; word-break: break-all; }
  .log-item.ok { color: #86efac; }
  .log-item.warn { color: #fde68a; }
  .log-item.error { color: #fca5a5; }
  .log-item.info { color: #e2e8f0; }

  .modal-backdrop {
    position: fixed;
    inset: 0;
    background: rgba(5, 7, 20, 0.72);
    display: none;
    align-items: center;
    justify-content: center;
    z-index: 999;
    padding: 16px;
  }
  .modal-backdrop.open { display: flex; }
  .modal {
    width: 100%;
    max-width: 560px;
    background: linear-gradient(135deg, #232752, #382c70);
    border: 2px solid rgba(255, 255, 255, 0.24);
    border-radius: 18px;
    padding: 24px;
    box-shadow: 0 24px 60px rgba(0, 0, 0, 0.55);
  }
  .modal h2 {
    margin: 0 0 10px;
    font-size: 24px;
  }
  .modal p {
    margin: 0 0 14px;
    font-size: 16px;
    color: var(--text-soft);
    word-break: break-all;
  }
  .actress-list {
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    margin-bottom: 18px;
    max-height: 280px;
    overflow-y: auto;
  }
  .actress-btn {
    background: rgba(255, 255, 255, 0.14);
    border: 2px solid rgba(255, 255, 255, 0.3);
    padding: 10px 18px;
    font-size: 17px;
  }
  .actress-btn:hover:not(:disabled) {
    background: #16a34a;
    border-color: #22c55e;
  }
  .field {
    margin-bottom: 14px;
  }
  .field label {
    display: block;
    font-size: 16px;
    font-weight: 700;
    margin-bottom: 6px;
  }
  .field input {
    width: 100%;
    padding: 12px 14px;
    font-size: 17px;
    color: var(--text);
    background: rgba(10, 12, 30, 0.72);
    border: 2px solid var(--border);
    border-radius: 10px;
    outline: none;
  }
  .field input:focus { border-color: #818cf8; }
  .modal-footer {
    display: flex;
    justify-content: flex-end;
    gap: 12px;
    margin-top: 10px;
  }
  .btn-cancel { background: #475569; }
  .btn-cancel:hover:not(:disabled) { background: #334155; }

  footer {
    text-align: center;
    padding: 20px 0 6px;
    font-size: 16px;
    font-weight: 600;
    color: var(--text-soft);
  }
</style>
</head>
<body>
<div class="container">
  <header>
    <h1>视频分类工具</h1>
    <span id="phaseBadge" class="status-pill">待命</span>
  </header>

  <div id="noticeBanner" class="notice-banner" role="alert">
    <div id="noticeText"></div>
    <ul id="noticeDetails" class="notice-details"></ul>
  </div>

  <section class="card">
    <div class="folder-row">
      <input id="dirInput" class="path-input" type="text" placeholder="粘贴视频文件夹路径，例如 F:\迅雷下载\新建文件夹">
      <label class="checkbox-wrap">
        <input id="onlineCheck" type="checkbox" checked>
        <span>联网查番号</span>
      </label>
      <button id="scanBtn" class="btn-scan" type="button">开始扫描</button>
    </div>
    <p class="hint">浏览器拖拽拿不到真实路径，请粘贴文件夹路径（资源管理器地址栏复制）</p>
    <div style="display:flex;gap:12px;margin-top:14px;flex-wrap:wrap">
      <label style="flex:1;min-width:240px;border:2px solid #334155;border-radius:12px;padding:14px;cursor:pointer">
        <input type="radio" name="modeRadio" value="classify" checked>
        <strong style="font-size:18px">分类模式</strong>
        <div style="margin-top:6px;line-height:1.7">按演员名分文件夹，文件名不变。<br>存放：演员名/原文件（如 桃乃木かな/IPZZ-293.mp4）<br>多人出演点选归属，查不到留在原地。</div>
      </label>
      <label style="flex:1;min-width:240px;border:2px solid #334155;border-radius:12px;padding:14px;cursor:pointer">
        <input type="radio" name="modeRadio" value="rename">
        <strong style="font-size:18px">改名模式</strong>
        <div style="margin-top:6px;line-height:1.7">改成「番号 作品名 女优名」，番号原样不改。<br>全部进同一个「修改完成」文件夹。<br>多人名字列全员，查不到不改名不移动。</div>
      </label>
    </div>
  </section>

  <section>
    <div class="summary-grid">
      <div class="stat-card green">
        <span class="stat-label" id="lblAuto">单人 · 自动归</span>
        <span id="cntAuto" class="stat-num">0</span>
      </div>
      <div class="stat-card yellow">
        <span class="stat-label" id="lblMulti">多人 · 待点选</span>
        <span id="cntMulti" class="stat-num">0</span>
      </div>
      <div class="stat-card red">
        <span class="stat-label">查不到 · 待填名</span>
        <span id="cntNotFound" class="stat-num">0</span>
      </div>
    </div>
    <div id="summaryTotal" class="summary-total">共扫描 0 个（含未识别 0 个）</div>
  </section>

  <section class="card">
    <div class="progress-head">
      <div id="pctText" class="pct-big">0%</div>
      <div class="progress-meta">
        <span>已查 <strong id="metaDone">0</strong> / <strong id="metaTotal">0</strong></span>
        <span>还剩 <strong id="metaLeft">0</strong></span>
        <span>预计时间 <strong id="metaEta">--</strong></span>
        <span>已用时间 <strong id="metaElapsed">0s</strong></span>
      </div>
    </div>
    <div class="bar-track">
      <div id="barFill" class="bar-fill"></div>
    </div>

    <div class="now-box">
      <div class="now-top">
        <span class="now-title">正在查询</span>
        <span id="nowCode" class="now-code">--</span>
        <span id="nowSource" class="tag" style="display:none;"></span>
      </div>
      <a id="nowUrl" class="now-url" target="_blank" rel="noopener noreferrer"></a>
      <div id="nowResult" class="now-result">等待开始扫描</div>
    </div>

    <div class="source-tags">
      <span class="tag">缓存命中：<strong id="hitCache">0</strong></span>
      <span class="tag">JavBus 命中：<strong id="hitJavbus">0</strong></span>
      <span class="tag">Seesaa 命中：<strong id="hitSeesaa">0</strong></span>
      <span id="tagJavdbHit" class="tag" style="display:none;">JavDB 命中：<strong id="hitJavdb">0</strong></span>
      <span id="tagDbjavHit" class="tag" style="display:none;">DBJAV 命中：<strong id="hitDbjav">0</strong></span>
      <span id="tagJavdbSkip" class="tag skip" style="display:none;">JavDB 已跳过</span>
      <span id="tagDomain" class="tag domain" style="display:none;">当前域名：<strong id="curDomain"></strong></span>
    </div>
  </section>

  <section class="card">
    <div class="table-wrap">
      <table>
        <thead>
          <tr>
            <th>原文件名</th>
            <th>新文件名</th>
            <th>目标位置</th>
            <th>演员</th>
            <th>状态</th>
            <th>操作</th>
          </tr>
        </thead>
        <tbody id="planBody">
          <tr><td class="empty-row" colspan="6">暂无扫描结果，请先粘贴文件夹路径并点击「开始扫描」</td></tr>
        </tbody>
      </table>
    </div>
  </section>

  <section class="actions-bar">
    <button id="applyBtn" class="btn-apply" type="button" disabled>确认移动 0 个文件</button>
    <button id="undoBtn" class="btn-undo" type="button">撤销上次</button>
  </section>

  <section class="card">
    <details id="logDetails">
      <summary>实时日志（最近 <span id="logCount">0</span> 条）</summary>
      <div id="logList" class="log-list"></div>
    </details>
  </section>

  <footer>视频分类工具 · Allen 制作</footer>
</div>

<!-- 多人点选弹窗 -->
<div id="chooseModal" class="modal-backdrop" role="dialog" aria-modal="true">
  <div class="modal">
    <h2>点选演员</h2>
    <p id="chooseFilename"></p>
    <div id="chooseList" class="actress-list"></div>
    <div class="modal-footer">
      <button id="chooseCancelBtn" class="btn-cancel" type="button">取消</button>
    </div>
  </div>
</div>

<!-- 手动填名弹窗 -->
<div id="fillModal" class="modal-backdrop" role="dialog" aria-modal="true">
  <div class="modal">
    <h2>手动填名</h2>
    <p id="fillFilename"></p>
    <div class="field">
      <label for="fillActressInput">演员名（必填）</label>
      <input id="fillActressInput" type="text" placeholder="例如：三上悠亜">
    </div>
    <div class="field">
      <label for="fillYearInput">年份（可留空，仅记录日期）</label>
      <input id="fillYearInput" type="text" placeholder="例如：2024 或 2024-05-01">
    </div>
    <div class="modal-footer">
      <button id="fillCancelBtn" class="btn-cancel" type="button">取消</button>
      <button id="fillSaveBtn" type="button">保存并设为自动归</button>
    </div>
  </div>
</div>

<script>
(function() {
  const PHASE_TEXT = {
    idle: "待命",
    scanning: "扫描中",
    done: "扫描完成",
    applied: "已移动",
    undone: "已撤销",
    error: "出错"
  };

  const authToken = new URLSearchParams(window.location.search).get("token") || "";

  let latestState = null;
  let lastRowsKey = "";
  let lastLogKey = "";
  let fillTargetFilename = "";
  let dirInitialized = false;

  const $ = (id) => document.getElementById(id);

  function showNotice(msg, kind, failedItems) {
    const el = $("noticeBanner");
    $("noticeText").textContent = msg || "";
    const list = $("noticeDetails");
    list.innerHTML = "";
    if (Array.isArray(failedItems) && failedItems.length > 0) {
      for (const item of failedItems) {
        const li = document.createElement("li");
        const fn = (item && item.filename) ? item.filename : "未知文件";
        const reason = (item && item.reason) ? item.reason : "未知原因";
        li.textContent = fn + "：" + reason;
        list.appendChild(li);
      }
    }
    const cls = (kind === "error" || kind === "warn") ? kind : "ok";
    el.className = "notice-banner show " + cls;
  }

  function clearNotice() {
    const el = $("noticeBanner");
    el.className = "notice-banner";
    $("noticeText").textContent = "";
    $("noticeDetails").innerHTML = "";
  }

  function fmtSec(sec) {
    if (sec === null || sec === undefined || Number.isNaN(Number(sec))) return "--";
    const s = Math.max(0, Math.round(Number(sec)));
    if (s < 60) return s + "s";
    const m = Math.floor(s / 60);
    const rem = s % 60;
    if (m < 60) return m + "m " + rem + "s";
    const h = Math.floor(m / 60);
    return h + "h " + (m % 60) + "m";
  }

  function statusMeta(st) {
    if (st === "单人自动归") return { tr: "st-auto", badge: "auto", label: "单人" };
    if (st === "多人待定") return { tr: "st-multi", badge: "multi", label: "多人" };
    if (st === "查不到") return { tr: "st-notfound", badge: "notfound", label: "查不到·不改不移" };
    if (st === "同名冲突") return { tr: "st-notfound", badge: "notfound", label: "同名冲突·跳过" };
    return { tr: "st-unrec", badge: "unrec", label: "未识别" };
  }

  async function apiPost(path, payload) {
    const headers = { "Content-Type": "application/json" };
    if (authToken) {
      headers["X-Token"] = authToken;
    }
    const resp = await fetch(path, {
      method: "POST",
      headers,
      body: JSON.stringify(payload || {})
    });
    const data = await resp.json().catch(() => ({}));
    if (!resp.ok || data.error) {
      throw new Error(data.error || ("请求失败: HTTP " + resp.status));
    }
    return data;
  }

  function renderRows(rows, isScanning) {
    const key = (isScanning ? "1" : "0") + "|" + JSON.stringify(rows);
    if (key === lastRowsKey) return;
    lastRowsKey = key;

    const tbody = $("planBody");
    tbody.innerHTML = "";
    if (!rows || rows.length === 0) {
      const tr = document.createElement("tr");
      const td = document.createElement("td");
      td.className = "empty-row";
      td.colSpan = 6;
      td.textContent = isScanning ? "正在扫描视频文件…" : "暂无扫描结果，请先粘贴文件夹路径并点击「开始扫描」";
      tr.appendChild(td);
      tbody.appendChild(tr);
      return;
    }

    const frag = document.createDocumentFragment();
    for (const row of rows) {
      const meta = statusMeta(row.status);
      const tr = document.createElement("tr");
      tr.className = meta.tr;

      const tdFile = document.createElement("td");
      tdFile.textContent = row.filename || "";
      tr.appendChild(tdFile);

      const tdNew = document.createElement("td");
      tdNew.textContent = row.new_filename || row.filename || "-";
      tr.appendChild(tdNew);

      const tdTarget = document.createElement("td");
      tdTarget.textContent = row.target_path || "留在原地";
      tr.appendChild(tdTarget);

      const tdActress = document.createElement("td");
      tdActress.textContent = row.actress || "-";
      tr.appendChild(tdActress);

      const tdStatus = document.createElement("td");
      const badge = document.createElement("span");
      badge.className = "badge " + meta.badge;
      badge.textContent = meta.label;
      tdStatus.appendChild(badge);
      tr.appendChild(tdStatus);

      const tdOp = document.createElement("td");
      if (row.status === "多人待定") {
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "btn-multi";
        btn.textContent = "点选演员";
        btn.disabled = isScanning;
        btn.addEventListener("click", () => openChooseModal(row));
        tdOp.appendChild(btn);
      } else if (row.status === "查不到") {
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "btn-fill";
        btn.textContent = "手动填名";
        btn.disabled = isScanning;
        btn.addEventListener("click", () => openFillModal(row));
        tdOp.appendChild(btn);
      } else {
        tdOp.textContent = "-";
      }
      tr.appendChild(tdOp);

      frag.appendChild(tr);
    }
    tbody.appendChild(frag);
  }

  function renderLogs(logs) {
    const count = logs ? logs.length : 0;
    $("logCount").textContent = String(count);
    const last = count > 0 ? logs[count - 1] : null;
    const key = count + "|" + (last ? last.time + last.msg : "");
    if (key === lastLogKey) return;
    lastLogKey = key;

    const list = $("logList");
    list.innerHTML = "";
    const frag = document.createDocumentFragment();
    for (const entry of (logs || [])) {
      const div = document.createElement("div");
      const lv = entry.level || "info";
      div.className = "log-item " + lv;
      div.textContent = "[" + (entry.time || "") + "] " + (entry.msg || "");
      frag.appendChild(div);
    }
    list.appendChild(frag);
    if ($("logDetails").open) {
      list.scrollTop = list.scrollHeight;
    }
  }

  function renderState(s) {
    latestState = s;
    const phase = s.phase || "idle";
    const isScanning = phase === "scanning";

    $("phaseBadge").textContent = PHASE_TEXT[phase] || phase;
    if (!dirInitialized && s.dir) {
      $("dirInput").value = s.dir;
      dirInitialized = true;
    }

    const c = s.counts || {};
    const autoCount = c.auto || 0;
    const multiCount = c.multi || 0;
    const notFoundCount = c.not_found || 0;
    const unrecCount = c.unrecognized || 0;
    const total = s.total || 0;
    const done = s.done || 0;

    const isRename = s.mode === "rename";
    $("lblAuto").textContent = isRename ? "可改名" : "单人 · 自动归";
    $("lblMulti").textContent = isRename ? "多人 · 列全名改名" : "多人 · 待点选";
    $("cntAuto").textContent = String(autoCount);
    $("cntMulti").textContent = String(multiCount);
    $("cntNotFound").textContent = String(notFoundCount);
    $("summaryTotal").textContent = "共扫描 " + total + " 个（含未识别 " + unrecCount + " 个）";

    const pct = total > 0 ? Math.min(100, Math.round((done / total) * 100)) : 0;
    $("pctText").textContent = pct + "%";
    $("barFill").style.width = pct + "%";
    $("metaDone").textContent = String(done);
    $("metaTotal").textContent = String(total);
    $("metaLeft").textContent = String(Math.max(0, total - done));
    $("metaEta").textContent = isScanning ? fmtSec(s.eta_sec) : (phase === "done" ? "0s" : "--");
    $("metaElapsed").textContent = fmtSec(s.elapsed || 0);

    const cur = s.current || {};
    $("nowCode").textContent = cur.code || "--";
    const srcTag = $("nowSource");
    if (cur.source) {
      srcTag.textContent = cur.source;
      srcTag.style.display = "inline-flex";
    } else {
      srcTag.style.display = "none";
    }
    const nowUrl = $("nowUrl");
    if (cur.url) {
      nowUrl.textContent = cur.url;
      nowUrl.href = cur.url;
    } else {
      nowUrl.textContent = "";
      nowUrl.removeAttribute("href");
    }
    const nowResult = $("nowResult");
    nowResult.textContent = cur.result || "等待开始扫描";
    nowResult.className = "now-result " + (cur.level === "ok" || cur.level === "warn" || cur.level === "error" ? cur.level : "");

    const hits = s.source_hits || {};
    $("hitCache").textContent = String(hits.cache || 0);
    $("hitJavbus").textContent = String(hits.javbus || 0);
    $("hitSeesaa").textContent = String(hits.seesaa || 0);
    const javdbHit = hits.javdb || 0;
    $("hitJavdb").textContent = String(javdbHit);
    $("tagJavdbHit").style.display = javdbHit > 0 ? "inline-flex" : "none";
    const dbjavHit = hits.dbjav || 0;
    $("hitDbjav").textContent = String(dbjavHit);
    $("tagDbjavHit").style.display = dbjavHit > 0 ? "inline-flex" : "none";
    $("tagJavdbSkip").style.display = s.javdb_skipped ? "inline-flex" : "none";
    if (s.current_domain) {
      $("curDomain").textContent = s.current_domain;
      $("tagDomain").style.display = "inline-flex";
    } else {
      $("tagDomain").style.display = "none";
    }

    $("scanBtn").disabled = isScanning;
    $("undoBtn").disabled = isScanning;
    const applyBtn = $("applyBtn");
    applyBtn.textContent = (isRename ? "确认改名并移动 " : "确认移动 ") + autoCount + " 个文件";
    applyBtn.disabled = isScanning || autoCount === 0;

    renderRows(s.rows || [], isScanning);
    renderLogs(s.logs || []);
  }

  async function poll() {
    try {
      const resp = await fetch("/api/state", { cache: "no-store" });
      if (!resp.ok) return;
      const data = await resp.json();
      renderState(data);
    } catch (_err) {
      // 忽略单次轮询网络抖动
    }
  }

  function openChooseModal(row) {
    $("chooseFilename").textContent = row.filename + (row.code ? "（" + row.code + "）" : "");
    const list = $("chooseList");
    list.innerHTML = "";
    const names = (row.actress || "").split(";").map(s => s.trim()).filter(Boolean);
    for (const name of names) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "actress-btn";
      btn.textContent = name;
      btn.addEventListener("click", async () => {
        try {
          await apiPost("/api/choose", { filename: row.filename, actress: name });
          closeChooseModal();
          showNotice("已选择：" + row.filename + " → " + name, "ok");
          poll();
        } catch (err) {
          showNotice(err.message, "error");
        }
      });
      list.appendChild(btn);
    }
    $("chooseModal").classList.add("open");
  }

  function closeChooseModal() {
    $("chooseModal").classList.remove("open");
  }

  function openFillModal(row) {
    fillTargetFilename = row.filename;
    $("fillFilename").textContent = row.filename + (row.code ? "（" + row.code + "）" : "");
    $("fillActressInput").value = "";
    $("fillYearInput").value = "";
    $("fillModal").classList.add("open");
    setTimeout(() => $("fillActressInput").focus(), 30);
  }

  function closeFillModal() {
    $("fillModal").classList.remove("open");
    fillTargetFilename = "";
  }

  $("scanBtn").addEventListener("click", async () => {
    clearNotice();
    const dir = $("dirInput").value;
    const online = $("onlineCheck").checked;
    const modeEl = document.querySelector('input[name="modeRadio"]:checked');
    const mode = modeEl ? modeEl.value : "classify";
    try {
      await apiPost("/api/scan", { dir, online, mode });
      dirInitialized = true;
      poll();
    } catch (err) {
      showNotice(err.message, "error");
    }
  });

  $("applyBtn").addEventListener("click", async () => {
    const autoCount = (latestState && latestState.counts && latestState.counts.auto) || 0;
    if (autoCount <= 0) return;
    const ok = window.confirm("确认处理这 " + autoCount + " 个文件吗？\n处理后可点击「撤销上次」恢复原名原位置。");
    if (!ok) return;
    clearNotice();
    try {
      const res = await apiPost("/api/apply", {});
      const failed = Array.isArray(res.failed) ? res.failed : [];
      const kind = failed.length > 0 ? ((res.moved || 0) > 0 ? "warn" : "error") : "ok";
      showNotice(res.summary || "移动完成", kind, failed);
      poll();
    } catch (err) {
      showNotice(err.message, "error");
    }
  });

  $("undoBtn").addEventListener("click", async () => {
    clearNotice();
    try {
      const res = await apiPost("/api/undo", {});
      const failed = Array.isArray(res.failed) ? res.failed : [];
      const kind = failed.length > 0 ? ((res.restored || 0) > 0 ? "warn" : "error") : "ok";
      showNotice(res.summary || "撤销完成", kind, failed);
      poll();
    } catch (err) {
      showNotice(err.message, "error");
    }
  });

  $("chooseCancelBtn").addEventListener("click", closeChooseModal);
  $("chooseModal").addEventListener("click", (e) => {
    if (e.target === $("chooseModal")) closeChooseModal();
  });

  $("fillCancelBtn").addEventListener("click", closeFillModal);
  $("fillModal").addEventListener("click", (e) => {
    if (e.target === $("fillModal")) closeFillModal();
  });

  $("fillSaveBtn").addEventListener("click", async () => {
    const actress = $("fillActressInput").value.trim();
    const year = $("fillYearInput").value.trim();
    if (!actress) {
      showNotice("请填写演员名", "error");
      $("fillActressInput").focus();
      return;
    }
    try {
      await apiPost("/api/fill", { filename: fillTargetFilename, actress, year });
      closeFillModal();
      showNotice("已保存并写入缓存：" + actress + (year ? " (" + year + ")" : " (未知日期)"), "ok");
      poll();
    } catch (err) {
      showNotice(err.message, "error");
    }
  });

  $("logDetails").addEventListener("toggle", () => {
    if ($("logDetails").open) {
      const list = $("logList");
      list.scrollTop = list.scrollHeight;
    }
  });

  $("dirInput").addEventListener("keydown", (e) => {
    if (e.key === "Enter" && !$("scanBtn").disabled) {
      $("scanBtn").click();
    }
  });

  if (!authToken) {
    showNotice("未检测到访问令牌（token），操作接口已锁定（403）。请使用启动时自动打开的带 ?token= 的完整链接访问。", "error");
  }
  poll();
  setInterval(poll, 800);
})();
</script>
</body>
</html>
"""


def make_handler(state: AppState):
    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, format: str, *args: Any) -> None:
            # 静音轮询请求日志，避免终端刷屏
            return

        def _send_json(self, payload: Dict[str, Any], status: int = 200) -> None:
            body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def _send_html(self, html_text: str, status: int = 200) -> None:
            body = html_text.encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def _read_json(self) -> Dict[str, Any]:
            raw_len = self.headers.get("Content-Length", "0")
            try:
                length = int(raw_len)
            except ValueError as exc:
                raise ValueError("无效的 Content-Length") from exc
            if length <= 0:
                return {}
            raw = self.rfile.read(length)
            data = json.loads(raw.decode("utf-8"))
            if not isinstance(data, dict):
                raise ValueError("请求体必须是 JSON 对象")
            return data

        def do_GET(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            path = parsed.path
            try:
                if path in ("/", "/index.html"):
                    self._send_html(HTML_PAGE)
                elif path == "/api/state":
                    self._send_json(state.snapshot())
                elif path == "/favicon.ico":
                    self.send_response(HTTPStatus.NO_CONTENT)
                    self.send_header("Content-Length", "0")
                    self.end_headers()
                else:
                    self._send_json({"error": f"未知接口: {path}"}, status=404)
            except Exception as exc:
                self._send_json({"error": str(exc)}, status=500)

        def _check_post_security(
            self, parsed: urllib.parse.ParseResult
        ) -> Optional[str]:
            if not _is_valid_host(self.headers.get("Host", "")):
                return "非法 Host 请求头（仅允许 127.0.0.1 / localhost）"
            origin = self.headers.get("Origin", "")
            if origin and not _is_valid_origin(origin):
                return "非法 Origin 请求头（仅允许本机来源）"
            header_token = (self.headers.get("X-Token") or "").strip()
            query_params = urllib.parse.parse_qs(parsed.query)
            query_token = (query_params.get("token", [""])[0] or "").strip()
            provided_token = header_token or query_token
            if not provided_token or not secrets.compare_digest(
                provided_token, state.auth_token
            ):
                return "缺少或无效的访问令牌（token）"
            return None

        def do_POST(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            path = parsed.path
            auth_error = self._check_post_security(parsed)
            if auth_error:
                state.add_log("warn", f"拦截非法 POST {path}: {auth_error}")
                self._send_json({"error": auth_error}, status=403)
                return
            try:
                data = self._read_json()
            except (json.JSONDecodeError, UnicodeDecodeError, ValueError) as exc:
                self._send_json({"error": f"JSON 解析失败: {exc}"}, status=400)
                return

            try:
                if path == "/api/scan":
                    self._handle_scan(data)
                elif path == "/api/choose":
                    self._handle_choose(data)
                elif path == "/api/fill":
                    self._handle_fill(data)
                elif path == "/api/apply":
                    self._handle_apply()
                elif path == "/api/undo":
                    self._handle_undo()
                else:
                    self._send_json({"error": f"未知接口: {path}"}, status=404)
            except Exception as exc:
                state.add_log("error", f"接口 {path} 异常: {exc}")
                self._send_json({"error": str(exc)}, status=500)

        def _handle_scan(self, data: Dict[str, Any]) -> None:
            raw_dir = str(data.get("dir", ""))
            cleaned = _strip_input_path(raw_dir)
            if not cleaned:
                self._send_json({"error": "请先输入视频文件夹路径"}, status=400)
                return
            target_dir = Path(cleaned)
            if not target_dir.exists():
                self._send_json({"error": f"目录不存在: {target_dir}"}, status=400)
                return
            if not target_dir.is_dir():
                self._send_json({"error": f"不是文件夹: {target_dir}"}, status=400)
                return
            online = bool(data.get("online", True))
            mode = str(data.get("mode", C.MODE_CLASSIFY))
            if mode not in (C.MODE_CLASSIFY, C.MODE_RENAME):
                self._send_json({"error": "未知模式"}, status=400)
                return
            with state.lock:
                if state.phase == "scanning":
                    self._send_json({"error": "正在扫描中，请稍候"}, status=409)
                    return
            state.reset_for_scan(target_dir, mode)
            t = threading.Thread(
                target=_run_scan,
                args=(state, target_dir, online, mode),
                daemon=True,
            )
            t.start()
            self._send_json(
                {
                    "ok": True,
                    "phase": "scanning",
                    "dir": str(target_dir),
                    "online": online,
                    "mode": mode,
                }
            )

        def _handle_choose(self, data: Dict[str, Any]) -> None:
            filename = str(data.get("filename", "")).strip()
            actress = str(data.get("actress", "")).strip()
            if not filename or not actress:
                self._send_json({"error": "缺少 filename 或 actress"}, status=400)
                return
            with state.lock:
                if state.phase == "scanning":
                    self._send_json({"error": "扫描进行中，暂不可点选"}, status=409)
                    return
                target_dir = state.target_dir
                target_row = next(
                    (r for r in state.rows if r["filename"] == filename), None
                )
                if target_row is None:
                    self._send_json({"error": f"未找到文件: {filename}"}, status=404)
                    return
                candidates = [
                    a.strip()
                    for a in target_row.get("actress", "").split(";")
                    if a.strip()
                ]
                if target_row.get("status") != C.STATUS_MULTI or actress not in candidates:
                    self._send_json(
                        {"error": f"演员「{actress}」不在该行可选名单内"},
                        status=400,
                    )
                    return
                if target_dir is not None and target_dir.is_dir():
                    exact, norm = C.scan_existing_actress_dirs(target_dir)
                else:
                    exact, norm = state._existing_exact, state._existing_norm
                target_path = _make_row_target(
                    filename,
                    actress,
                    target_row.get("release_date", ""),
                    exact,
                    norm,
                )
                target_row["actress"] = actress
                target_row["status"] = C.STATUS_AUTO
                target_row["target_path"] = target_path
                target_row["new_filename"] = filename
                _apply_conflict_check(target_row, state.rows, target_dir)
                updated_row = dict(target_row)
                counts = _compute_counts(state.rows)
            state.add_log(
                "ok",
                f"多人点选: {filename} -> {actress}（{target_path}）",
            )
            self._send_json({"ok": True, "row": updated_row, "counts": counts})

        def _handle_fill(self, data: Dict[str, Any]) -> None:
            filename = str(data.get("filename", "")).strip()
            actress = str(data.get("actress", "")).strip()
            year_val = str(data.get("year", "") or "").strip()
            if not filename or not actress:
                self._send_json({"error": "请填写演员名"}, status=400)
                return
            if year_val and not RE_YEAR_INPUT.match(year_val):
                self._send_json(
                    {"error": "年份请留空，或填写 4 位年份（如 2024）或 YYYY-MM-DD"},
                    status=400,
                )
                return
            with state.lock:
                if state.phase == "scanning":
                    self._send_json({"error": "扫描进行中，暂不可填名"}, status=409)
                    return
                target_dir = state.target_dir
                target_row = next(
                    (r for r in state.rows if r["filename"] == filename), None
                )
                if target_row is None:
                    self._send_json({"error": f"未找到文件: {filename}"}, status=404)
                    return
                if not target_row.get("code"):
                    self._send_json({"error": "未识别番号的文件不支持写缓存填名"}, status=400)
                    return
                code = target_row["code"]
                if target_dir is not None and target_dir.is_dir():
                    exact, norm = C.scan_existing_actress_dirs(target_dir)
                else:
                    exact, norm = state._existing_exact, state._existing_norm

            existing = C.load_cache(state.cache_path).get(code, {})
            with state.lock:
                row_title = target_row.get("title", "")
                row_date = target_row.get("release_date", "")
            record = {
                "code": code,
                "actresses": actress,
                "release_date": year_val or existing.get("release_date", "") or row_date,
                "source_url": "manual",
                "title": existing.get("title", "") or row_title,
                "checked_at": existing.get("checked_at", ""),
            }
            with state.io_lock:
                C.append_cache_record(state.cache_path, record)

            with state.lock:
                cur_mode = state.mode
            new_row = C.make_plan_row(
                filename, code, record, exact, norm, cur_mode
            )
            target_path = new_row["target_path"]
            with state.lock:
                target_row.update(new_row)
                _apply_conflict_check(target_row, state.rows, target_dir)
                updated_row = dict(target_row)
                counts = _compute_counts(state.rows)

            state.add_log(
                "ok",
                f"手动填名并写入缓存: {code} -> {actress}（{target_path}）",
            )
            self._send_json({"ok": True, "row": updated_row, "counts": counts})

        def _handle_apply(self) -> None:
            with state.lock:
                if state.phase == "scanning":
                    self._send_json({"error": "扫描进行中，暂不可移动"}, status=409)
                    return
                target_dir = state.target_dir
                rows_copy = [dict(r) for r in state.rows]
            if target_dir is None or not target_dir.is_dir():
                self._send_json({"error": "请先扫描有效的视频文件夹"}, status=400)
                return

            buf = io.StringIO()
            with state.io_lock:
                with contextlib.redirect_stdout(buf):
                    result = C.apply_plan(target_dir, rows_copy, state.log_path)

            if not isinstance(result, dict):
                result = {}
            lines = [ln.strip() for ln in buf.getvalue().splitlines() if ln.strip()]
            for ln in lines:
                if ln.startswith("[失败]"):
                    lv = "error"
                elif ln.startswith("[跳过]"):
                    lv = "warn"
                else:
                    lv = "ok"
                state.add_log(lv, ln)
                _safe_print(ln)

            failed = list(result.get("failed") or [])
            moved = int(result.get("moved") or 0)
            batch_id = str(result.get("batch_id") or "")
            summary = str(result.get("summary") or (lines[-1] if lines else "执行完成"))
            level = "warn" if failed and moved > 0 else ("error" if failed else "ok")
            with state.lock:
                state.phase = "applied"
                state.current = {
                    "code": "已移动",
                    "url": "",
                    "source": "",
                    "result": summary,
                    "level": level,
                }
            self._send_json(
                {
                    "ok": True,
                    "phase": "applied",
                    "batch_id": batch_id,
                    "moved": moved,
                    "skipped": len(failed),
                    "failed": failed,
                    "summary": summary,
                    "lines": lines,
                }
            )

        def _handle_undo(self) -> None:
            with state.lock:
                if state.phase == "scanning":
                    self._send_json({"error": "扫描进行中，暂不可撤销"}, status=409)
                    return

            buf = io.StringIO()
            with state.io_lock:
                with contextlib.redirect_stdout(buf):
                    result = C.undo_moves(state.log_path)

            if not isinstance(result, dict):
                result = {}
            lines = [ln.strip() for ln in buf.getvalue().splitlines() if ln.strip()]
            for ln in lines:
                if ln.startswith("[失败]"):
                    lv = "error"
                elif ln.startswith("[跳过]"):
                    lv = "warn"
                else:
                    lv = "ok"
                state.add_log(lv, ln)
                _safe_print(ln)

            failed = list(result.get("failed") or [])
            restored = int(result.get("restored") or 0)
            batch_id = str(result.get("batch_id") or "")
            removed_dirs = int(result.get("removed_dirs") or 0)
            summary = str(result.get("summary") or (lines[-1] if lines else "撤销完成"))
            level = "warn" if failed and restored > 0 else ("error" if failed else "ok")
            with state.lock:
                state.phase = "undone"
                state.current = {
                    "code": "已撤销",
                    "url": "",
                    "source": "",
                    "result": summary,
                    "level": level,
                }
            self._send_json(
                {
                    "ok": True,
                    "phase": "undone",
                    "batch_id": batch_id,
                    "restored": restored,
                    "skipped": len(failed),
                    "failed": failed,
                    "removed_dirs": removed_dirs,
                    "summary": summary,
                    "lines": lines,
                }
            )

    return Handler


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="视频分类工具本地网页版（仅使用 Python 标准库）。"
    )
    parser.add_argument(
        "--port",
        type=int,
        default=0,
        help="监听端口（默认 0，自动选择空闲端口）",
    )
    parser.add_argument(
        "--cache",
        type=Path,
        default=C.DEFAULT_CACHE,
        help=f"番号映射缓存 CSV 路径（默认: {C.DEFAULT_CACHE.name}）",
    )
    parser.add_argument(
        "--log",
        type=Path,
        default=C.DEFAULT_LOG,
        help=f"移动日志 CSV 路径（默认: {C.DEFAULT_LOG.name}）",
    )
    parser.add_argument(
        "--no-browser",
        action="store_true",
        help="启动时不自动打开浏览器",
    )
    return parser.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    token = secrets.token_urlsafe(24)
    state = AppState(cache_path=args.cache, log_path=args.log, auth_token=token)
    _install_http_hook(state)

    server = ThreadingHTTPServer(("127.0.0.1", args.port), make_handler(state))
    host, port = server.server_address
    base_url = f"http://{host}:{port}/"
    url = f"{base_url}?token={urllib.parse.quote(state.auth_token)}"

    _safe_print(f"视频分类工具网页版已启动（Allen 制作）：{url}")
    _safe_print(f"缓存文件：{args.cache}")
    _safe_print(f"移动日志：{args.log}")
    _safe_print(f"运行日志：{state.webui_log_path}")
    _safe_print("关闭此窗口或按 Ctrl+C 停止服务。")
    state.add_log("info", f"服务已启动：{base_url}（已启用令牌校验）")

    if not args.no_browser:
        try:
            webbrowser.open(url)
        except Exception as exc:
            state.add_log("warn", f"自动打开浏览器失败，请手动访问 {url}: {exc}")

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        _safe_print("\n正在停止服务...")
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
