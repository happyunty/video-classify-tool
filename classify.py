#!/usr/bin/env python3
"""视频按演员分类程序（仅使用 Python 标准库，默认 dry-run）。"""

from __future__ import annotations

import argparse
import csv
import html as html_lib
import re
import secrets
import os
import shutil
import sys
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_DIR = SCRIPT_DIR / "sample"
DEFAULT_CACHE = SCRIPT_DIR / "mapping_cache.csv"
DEFAULT_PLAN = SCRIPT_DIR / "plan.csv"
DEFAULT_LOG = SCRIPT_DIR / "move_log.csv"

VIDEO_EXTENSIONS = {".mp4", ".mkv", ".avi", ".wmv", ".mov", ".ts"}

STATUS_AUTO = "单人自动归"
STATUS_MULTI = "多人待定"
STATUS_NOT_FOUND = "查不到"
STATUS_UNRECOGNIZED = "未识别"
STATUS_CONFLICT = "同名冲突"
MODE_CLASSIFY = "classify"
MODE_RENAME = "rename"
RENAME_FOLDER = "修改完成"

STATUS_ORDER = {
    STATUS_AUTO: 0,
    STATUS_MULTI: 1,
    STATUS_NOT_FOUND: 2,
    STATUS_UNRECOGNIZED: 3,
    STATUS_CONFLICT: 4,
}

PLAN_COLUMNS = [
    "filename",
    "code",
    "actress",
    "title",
    "new_filename",
    "release_date",
    "target_path",
    "source_url",
    "status",
]
CACHE_COLUMNS = ["code", "actresses", "release_date", "source_url", "title", "checked_at"]
NEGATIVE_CACHE_DAYS = 30
_CACHE_THREAD_LOCK = threading.RLock()

LOG_COLUMNS = ["时间", "原路径", "新路径", "batch_id", "undone"]
LEGACY_BATCH_ID = "legacy"

# 常见非番号英文词（避免把 "BEST 2024"、"PART 100" 等误判为番号）
NON_CODE_PREFIXES = {
    "BEST",
    "HD",
    "FHD",
    "UHD",
    "SD",
    "DVD",
    "BD",
    "BR",
    "PART",
    "VOL",
    "EP",
    "CD",
    "DISC",
    "DISK",
    "SUB",
    "CHN",
    "ENG",
    "JPN",
    "UNC",
    "TOP",
    "NEW",
    "OLD",
    "HOT",
    "MIX",
    "CLIP",
    "LIVE",
    "VER",
    "YEAR",
    "DATE",
    "TIME",
    "FILM",
    "SHOW",
    "FULL",
    "RAW",
    "WEB",
    "RIP",
    "X",
    "AVC",
    "HEVC",
    "AAC",
    "FPS",
    "RES",
    "NO",
    "FANZA",
    "DMM",
    "JAV",
}

# FC2 番号（如 FC2-PPV-1234567、fc2ppv-7654321、FC2_1234567）
RE_FC2 = re.compile(
    r"(?<![A-Za-z0-9])FC2[-_\s]*(?:PPV[-_\s]*)?(\d{5,8})(?![A-Za-z0-9])",
    re.IGNORECASE,
)

# 带分隔符的标准番号（如 ABC-123、abc_123、abc 123、IPZZ-163-CD1、mide_974_720p）
RE_STANDARD_SEP = re.compile(
    r"(?<![A-Za-z0-9])([A-Za-z]{2,5})[-_\s]+(\d{3,5})(?![0-9]|[pPkK](?![A-Za-z]))",
    re.IGNORECASE,
)

# 无分隔符的番号与 FANZA 式补零番号（如 SSIS091、abc123、ipx00806）
RE_STANDARD_COMPACT = re.compile(
    r"(?<![A-Za-z0-9])([A-Za-z]{2,5})(\d{3,5})(?![0-9]|[A-Za-z]{2,})",
    re.IGNORECASE,
)

# 非法路径字符（跨平台保守替换）
RE_INVALID_PATH_CHARS = re.compile(r'[<>:"/\\|?*]')

RE_YEAR = re.compile(r"^(\d{4})")


def normalize_actress_name(name: str) -> str:
    """规范化演员名称（预留别名对照表接口）。

    将来可在此处接入别名对照表（例如 alias_map: dict[str, str]），
    将同一演员的曾用名、繁简体差异、译名或全半角写法统一映射到规范名。
    示例::

        ALIAS_MAP = {
            "佐佐木纱希": "佐々木さき",
            "Saki Sasaki": "佐々木さき",
        }
        cleaned = unicodedata.normalize("NFKC", name).strip()
        return ALIAS_MAP.get(cleaned, cleaned)
    """
    return unicodedata.normalize("NFKC", name).strip()


# ---- 联网查询（lookup_online）配置 ----
# 来源等级（2026-12-23 实测，见 README「联网查询」一节）：
#   FANZA/DMM 官方商品页：加拿大 IP 被地区限制（mono 跳
#     special.fanza.jp/not-available-in-your-region）+ 年龄验证页拦截，
#     程序无法直达；DMM 官方 API 需注册 api_id + affiliate_id（未注册）。
#   主查：JavBus 作品数据库（2026-12-23 Allen 定版升主查；番号直达
#     详情页、每番号只 1 次请求；
#     2026-12-23 实测连续 15 个番号全部 200、无登录/验证/限流，
#     日文演员名与 Seesaa 一致、多人全列，發行日期与 Seesaa
#     配信開始日同口径（5 个对照番号日期逐日一致，无跨月漂移）。
#     注：该站本身是磁力链接分享站，只取其作品元数据；
#     请求固定用站点繁体中文界面语言 zh-TW（ja 语言跳年龄验证页）；
#     备用域名自动切换（2026-12-23 Allen 批准）：javbus.com →
#     javbus.casa → busfan.casa → cdnbus.casa → dmmsee.casa
#     （站方公告的防屏蔽镜像，20 番号×5 域名实测全部 20/20、
#     解析一致）。某域名连接失败/超时、403、429 或跳验证页时，
#     本次运行熔断该域名、自动换下一个域名查同一番号；全部域名
#     熔断才落 Seesaa 次选。404 查无此番号不切换不熔断。
#     防的是域名被墙/单域名故障，站点本身倒了仍靠 Seesaa 兜底；
#     备用名单可能轮换，失效时更新 JAVBUS_DOMAINS 列表）。
#   次选：Seesaa「AV女優の名前特定wiki」按番号直达（日文演员名、
#     配信開始日；wiki 类数据库，数据源自 FANZA 商品信息；
#     不限量兜底）。
#   第三：JavDB 作品数据库（日文名为主、偶有繁体/旧艺名写法；
#     2026-12-23 实测访客约 5 个番号/10 次请求后搜索跳登录页，
#     等 75 秒未恢复；跳登录时自动放弃不绕过，且本次运行内不再
#     重试 JavDB，免得每个番号白等一次请求。日期为发行日口径，
#     比 Seesaa 配信開始日晚约 4-5 天，仅跨年作品年子文件夹可能差一年）。
#   备选：DBJAV 作品数据库（英文演员名，仅前面都查不到时用，
#     文件夹名会是英文，与已有日文文件夹可能不一致，计划表需留意）。
# 只查元数据（演员名/发行日期），不下载图片视频；不绕反爬、不用 Cookie。
ONLINE_USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
)
ONLINE_TIMEOUT = 15  # 单次请求超时（秒）
ONLINE_RETRIES = 2  # 网络错误/5xx 时的重试次数（不含首次）
ONLINE_INTERVAL = 1.5  # 相邻请求最小间隔（秒，限速）

# 联网统计（供终端汇报与验收：第二次跑应为 0 次请求）
ONLINE_STATS = {"requests": 0, "hits": 0}
_last_request_at = 0.0


def _http_get(url: str) -> Optional[str]:
    """限速 GET 一个页面并返回文本；失败返回 None（不抛异常）。"""
    text, _final_url, _status = _http_get_full(url)
    return text


def _http_get_full(url: str, accept_language: Optional[str] = None):
    """同 _http_get，但额外返回最终 URL 与 HTTP 状态码（供识别登录/验证墙）。

    状态码：成功为响应码，HTTP 错误为错误码，网络失败重试耗尽为 None。
    accept_language 可覆盖默认 Accept-Language（个别站点按语言分流）。
    """
    global _last_request_at
    for attempt in range(ONLINE_RETRIES + 1):
        wait = ONLINE_INTERVAL - (time.monotonic() - _last_request_at)
        if wait > 0:
            time.sleep(wait)
        _last_request_at = time.monotonic()
        ONLINE_STATS["requests"] += 1
        request = urllib.request.Request(
            url,
            headers={
                "User-Agent": ONLINE_USER_AGENT,
                "Accept-Language": accept_language or "ja,en;q=0.8",
            },
        )
        try:
            with urllib.request.urlopen(request, timeout=ONLINE_TIMEOUT) as resp:
                charset = resp.headers.get_content_charset() or "utf-8"
                return (
                    resp.read(2_000_000).decode(charset, "replace"),
                    resp.geturl(),
                    resp.status,
                )
        except urllib.error.HTTPError as exc:
            if exc.code < 500:
                return None, url, exc.code  # 403/404 等不重试
        except (urllib.error.URLError, TimeoutError, OSError):
            pass
        if attempt < ONLINE_RETRIES:
            time.sleep(2 * (attempt + 1))
    return None, url, None


def _clean_title_text(text: str, code: str, actresses: List[str]) -> str:
    """从页面标题文本剥离番号与结尾女优名，剩余为作品名（best-effort）。"""
    text = html_lib.unescape(re.sub(r"<[^>]+>", " ", text or ""))
    text = re.sub(r"\s+", " ", text).strip(" -|｜")
    # 去站点后缀
    text = re.split(r"\s*[-|｜]\s*(?:JavDB|DBJAV|JavBus|Seesaa).*?$", text, flags=re.I)[0].strip()
    # 去开头番号（带/不带分隔符）
    compact = re.sub(r"[^A-Za-z0-9]", "", code)
    text = re.sub(r"^" + re.escape(code) + r"\b[\s\-:：]*", "", text, flags=re.I)
    text = re.sub(r"^" + re.escape(compact) + r"\b[\s\-:：]*", "", text, flags=re.I)
    # 去结尾女优名（逐个，可能多人空格分隔）
    changed = True
    while changed:
        changed = False
        for name in actresses:
            if name and text.endswith(name):
                text = text[: -len(name)].strip(" -|｜")
                changed = True
    return text.strip(" -|｜")


def _extract_title(page: str, code: str, actresses: List[str], patterns) -> str:
    for pat in patterns:
        m = re.search(pat, page, re.S | re.I)
        if m:
            title = _clean_title_text(m.group(1), code, actresses)
            if title:
                return title
    return ""


def _lookup_seesaa(code: str) -> Optional[Dict[str, str]]:
    """Seesaa wiki 次选：番号直达作品页（EUC-JP，日文演员名）。"""
    url = "https://seesaawiki.jp/av_name/d/" + code.replace("-", "%2d")
    page = _http_get(url)
    if not page:
        return None
    code_match = re.search(r"<th>品番</th><td>([^<]+)</td>", page)
    if not code_match or code_match.group(1).strip().upper() != code.upper():
        return None
    cell_match = re.search(
        r"<th>出演女優</th><td[^>]*>(.*?)</td>", page, re.S
    )
    date_match = re.search(
        r"<th>配信開始日</th><td>(\d{4}-\d{2}-\d{2})</td>", page
    )
    if not cell_match or not date_match:
        return None
    actresses = [
        html_lib.unescape(name).strip()
        for name in re.findall(r"<b><a [^>]*>([^<]+)</a></b>", cell_match.group(1))
    ]
    actresses = [a for a in actresses if a]
    if not actresses:
        return None
    title = _extract_title(
        page, code, actresses, [r"<th>タイトル</th><td[^>]*>(.*?)</td>"]
    )
    return {
        "code": code,
        "actresses": ";".join(actresses),
        "release_date": date_match.group(1),
        "source_url": url,
        "title": title,
    }


# JavBus 域名列表：官方永久域名在前，其后为站方公告的防屏蔽
# 备用镜像（2026-12-23 实测 20 番号×5 域名全部成功、解析一致）。
# 名单可能轮换，某备用域名失效时更新此列表即可。
JAVBUS_DOMAINS = (
    "www.javbus.com",
    "www.javbus.casa",
    "www.busfan.casa",
    "www.cdnbus.casa",
    "www.dmmsee.casa",
)
# 本次运行已熔断的 JavBus 域名（每个域名独立熔断）
_JAVBUS_WALLED_DOMAINS = set()


def _javbus_walled(page: Optional[str], final_url: str, status) -> bool:
    """识别 JavBus 域名故障/墙：连接失败（status 为 None）、403、429、
    年龄验证页或反爬挑战页。404 查无此番号不算墙。"""
    if status is None or status in (403, 429):
        return True
    if "driver-verify" in (final_url or ""):
        return True
    if page and "star-name" not in page and any(
        marker in page
        for marker in (
            "Just a moment",
            "cf-challenge",
            "Age Verification",
            "驗證碼",
            "验证码",
        )
    ):
        return True
    return False


def _lookup_javbus(code: str) -> Optional[Dict[str, str]]:
    """JavBus 主查：番号直达详情页（每番号 1 次请求，日文演员名）。

    2026-12-23 实测连续 15 个番号全部 200、无登录/限流，
    發行日期与 Seesaa 配信開始日同口径。注意该站按语言分流：
    Accept-Language 以 ja 开头会跳年龄验证页（/doc/driver-verify，
    带验证码），用站点本身的繁体中文界面语言 zh-TW 则正常返回
    作品页（15/15 实测），故此处固定 zh-TW。

    备用域名自动切换：按 JAVBUS_DOMAINS 顺序查，某域名连接
    失败/超时、403、429 或跳验证页时，本次运行熔断该域名并
    自动换下一个域名查同一番号（不绕过验证）；全部域名熔断
    才返回 None 落到 Seesaa 次选。查无此番号返回 404，不切换、
    不熔断，直接落到下一来源。source_url 记录实际命中域名。
    只解析演员名与日期元数据，不取页面上的磁力链接等其他内容。
    """
    for domain in JAVBUS_DOMAINS:
        if domain in _JAVBUS_WALLED_DOMAINS:
            continue
        url = "https://" + domain + "/" + urllib.parse.quote(code)
        page, final_url, status = _http_get_full(
            url, accept_language="zh-TW,zh;q=0.9,en;q=0.6"
        )
        if _javbus_walled(page, final_url, status):
            _JAVBUS_WALLED_DOMAINS.add(domain)
            continue  # 熔断该域名，换下一个备用域名查同一番号
        if status == 404 or not page:
            return None  # 查无此番号，不切换不熔断，落到下一来源
        code_match = re.search(
            r"識別碼:</span>\s*<span[^>]*>([^<]+)</span>", page
        )
        if not code_match or code_match.group(1).strip().upper() != code.upper():
            return None
        date_match = re.search(r"發行日期:</span>\s*(\d{4}-\d{2}-\d{2})", page)
        if not date_match:
            return None
        actresses = []
        for name in re.findall(
            r'<div class="star-name"><a href="(?:https?://[^"]+)?/star/[^"]+"'
            r"[^>]*>([^<]+)</a></div>",
            page,
        ):
            name = html_lib.unescape(name).strip()
            if name and name not in actresses:
                actresses.append(name)
        if not actresses:
            return None
        title = _extract_title(page, code, actresses, [r"<h3[^>]*>(.*?)</h3>"])
        return {
            "code": code,
            "actresses": ";".join(actresses),
            "release_date": date_match.group(1),
            "source_url": final_url or url,
            "title": title,
        }
    return None  # 全部域名熔断，落到 Seesaa 次选


_JAVDB_LOGIN_WALLED = False  # 本次运行已撞登录墙则不再重试 JavDB


def _javdb_login_walled(final_url: str, page: Optional[str]) -> bool:
    """识别 JavDB 登录墙：最终 URL 落在 /login，或页面是登录表单。"""
    if "/login" in (final_url or ""):
        return True
    if page and '<div class="item">' not in page and "actor-female" not in page:
        lowered = page.lower()
        if "password" in lowered and ("登錄" in page or "登录" in page):
            return True
    return False


def _lookup_javdb(code: str) -> Optional[Dict[str, str]]:
    """JavDB 次选：搜索页找番号完全一致的条目，再解析详情页。

    访客额度用完会跳登录页（2026-12-23 实测约 5 个番号后）：
    识别到登录墙立即放弃、不绕过，本次运行后续番号直接跳过
    JavDB 走 DBJAV，省掉每个番号一次注定失败的请求与等待。
    """
    global _JAVDB_LOGIN_WALLED
    if _JAVDB_LOGIN_WALLED:
        return None
    search_url = "https://javdb.com/search?q=" + urllib.parse.quote(code) + "&f=all"
    search_html, final_url, _status = _http_get_full(search_url)
    if _javdb_login_walled(final_url, search_html):
        _JAVDB_LOGIN_WALLED = True
        return None
    if not search_html:
        return None
    detail_path = None
    for chunk in search_html.split('<div class="item">')[1:]:
        href = re.search(r'href="(/v/[^"]+)"', chunk)
        uid = re.search(r"<strong>([A-Za-z0-9-]+)</strong>", chunk)
        if href and uid and uid.group(1).upper() == code.upper():
            detail_path = href.group(1)
            break
    if not detail_path:
        return None
    detail_url = "https://javdb.com" + detail_path
    detail_html, final_url, _status = _http_get_full(detail_url)
    if _javdb_login_walled(final_url, detail_html):
        _JAVDB_LOGIN_WALLED = True
        return None
    if not detail_html or code.upper() not in detail_html.upper():
        return None
    actresses = [
        html_lib.unescape(name).strip()
        for name in re.findall(
            r'class="actor-female"[^>]*>([^<]+)<', detail_html
        )
    ]
    actresses = [a for a in actresses if a]
    date_match = re.search(
        r"<strong>日期:</strong>\s*&nbsp;<span[^>]*>(\d{4}-\d{2}-\d{2})</span>",
        detail_html,
    )
    if not actresses or not date_match:
        return None
    title = _extract_title(
        detail_html,
        code,
        actresses,
        [r"<h2[^>]*>(.*?)</h2>", r"<title>(.*?)</title>"],
    )
    return {
        "code": code,
        "actresses": ";".join(actresses),
        "release_date": date_match.group(1),
        "source_url": detail_url,
        "title": title,
    }


def _lookup_dbjav(code: str) -> Optional[Dict[str, str]]:
    """DBJAV 备选：按番号直达作品页（英文演员名）。"""
    slug = re.sub(r"[^a-z0-9]", "", code.lower())
    if not slug:
        return None
    url = f"https://dbjav.com/en/work/{slug}"
    page = _http_get(url)
    if not page:
        return None
    text = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "|", page))
    code_match = re.search(r"Product Code\|+\s*([A-Za-z0-9-]+)", text)
    if not code_match or code_match.group(1).upper() != code.upper():
        return None
    date_match = re.search(
        r"Release Date\|+\s*(\d{4}-\d{2}-\d{2})T(\d{2}):", text
    )
    if not date_match:
        return None
    # 演员链接 /en/actress/<slug> 带名字文本，去重保序（多人全列）
    actresses = []
    for name in re.findall(r'href="/en/actress/[^"]+"[^>]*>([^<]+)<', page):
        name = html_lib.unescape(name).strip()
        if name and name not in actresses:
            actresses.append(name)
    if not actresses:
        return None
    # 站点时间为 UTC，换算到日本日期（配信日口径）
    moment = datetime.strptime(
        f"{date_match.group(1)} {date_match.group(2)}", "%Y-%m-%d %H"
    ).replace(tzinfo=timezone.utc)
    release_date = (moment + timedelta(hours=9)).strftime("%Y-%m-%d")
    title = _extract_title(
        page, code, actresses, [r"<h1[^>]*>(.*?)</h1>", r"<title>(.*?)</title>"]
    )
    return {
        "code": code,
        "actresses": ";".join(actresses),
        "release_date": release_date,
        "source_url": url,
        "title": title,
    }


def lookup_online(code: str) -> Optional[Dict[str, str]]:
    """联网查询番号元数据：JavBus 主查（zh-TW），依次试 Seesaa、JavDB、DBJAV。

    返回与缓存同构的记录（actresses 多人用英文分号分隔）；查不到或
    请求失败返回 None，主流程走「查不到」单列，不崩溃、不写脏缓存。
    命中后由主流程调用 append_cache_record() 写回 mapping_cache.csv，
    同番号后续全部走缓存、不再联网。
    """
    for source in (_lookup_javbus, _lookup_seesaa, _lookup_javdb, _lookup_dbjav):
        try:
            record = source(code)
        except Exception:
            record = None
        if record:
            ONLINE_STATS["hits"] += 1
            return record
    return None


def _write_cache_rows(cache_path: Path, rows: List[Dict[str, str]]) -> None:
    cache_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = cache_path.with_name(f".{cache_path.name}.{secrets.token_hex(4)}.tmp")
    with tmp_path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=CACHE_COLUMNS)
        writer.writeheader()
        for row in rows:
            writer.writerow({k: row.get(k, "") for k in CACHE_COLUMNS})
    tmp_path.replace(cache_path)


def _read_cache_rows(cache_path: Path) -> List[Dict[str, str]]:
    if not cache_path.exists() or cache_path.stat().st_size == 0:
        return []
    rows = []
    with cache_path.open("r", encoding="utf-8-sig", newline="") as f:
        for row in csv.DictReader(f):
            if (row.get("code") or "").strip():
                rows.append({k: (row.get(k) or "").strip() for k in CACHE_COLUMNS})
    return rows


class _CacheFileLock:
    """跨进程缓存锁（POSIX flock / Windows msvcrt），拿不到锁拒绝写防并发覆盖。"""
    def __init__(self, cache_path):
        self.lock_path = cache_path.with_name(cache_path.name + ".lock"); self._fh = None
    def _lock(self, unlock=False):
        if os.name == "nt":
            import msvcrt; self._fh.seek(0)
            msvcrt.locking(self._fh.fileno(), msvcrt.LK_UNLCK if unlock else msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(self._fh.fileno(), fcntl.LOCK_UN if unlock else fcntl.LOCK_EX | fcntl.LOCK_NB)
    def __enter__(self):
        _CACHE_THREAD_LOCK.acquire()
        try:
            self.lock_path.parent.mkdir(parents=True, exist_ok=True)
            self._fh = self.lock_path.open("a+")
            for attempt in range(50):
                try:
                    self._lock(); return self
                except Exception:
                    if attempt == 49: raise
                    time.sleep(0.1)
        except Exception as exc:
            if self._fh: self._fh.close(); self._fh = None
            _CACHE_THREAD_LOCK.release()
            raise RuntimeError(f"缓存锁获取失败，拒绝并发写缓存: {exc}")
    def __exit__(self, *exc):
        try:
            if self._fh:
                try: self._lock(unlock=True)
                except Exception: pass
                self._fh.close()
        finally:
            _CACHE_THREAD_LOCK.release()
        return False


def _merge_cache_record(old: Dict[str, str], new: Dict[str, str]) -> Dict[str, str]:
    merged = dict(old)
    for k in CACHE_COLUMNS:
        val = (new.get(k) or "").strip()
        if val:
            merged[k] = val
    # 负缓存不得覆盖已有正记录
    if any((old.get(k) or "").strip() for k in ("actresses", "release_date", "title")) and new.get("source_url") == "not_found":
        for k in ("actresses", "release_date", "source_url", "title"):
            merged[k] = old.get(k, "")
    return merged


def append_cache_records(cache_path: Path, records: List[Dict[str, str]]) -> None:
    """批量合并写缓存：一次读、一次写，持跨进程锁。"""
    if not records:
        return
    with _CacheFileLock(cache_path):
        rows = _read_cache_rows(cache_path)
        index = {}
        for i, row in enumerate(rows):
            index[extract_code(row["code"]) or row["code"].upper()] = i
        for record in records:
            key = extract_code(record.get("code", "")) or record.get("code", "").upper()
            if not key:
                continue
            rec = {k: (record.get(k) or "").strip() for k in CACHE_COLUMNS}
            rec["code"] = key
            if key in index:
                rows[index[key]] = _merge_cache_record(rows[index[key]], rec)
                rows[index[key]]["code"] = key
            else:
                index[key] = len(rows)
                rows.append(rec)
        _write_cache_rows(cache_path, rows)


def append_cache_record(cache_path: Path, record: Dict[str, str]) -> None:
    append_cache_records(cache_path, [record])


def negative_cache_record(code: str) -> Dict[str, str]:
    return {"code": code, "actresses": "", "release_date": "",
            "source_url": "not_found", "title": "",
            "checked_at": datetime.now().strftime("%Y-%m-%d")}


def cache_check_fresh(record: Optional[Dict[str, str]]) -> bool:
    """负缓存/补查失败记账在 NEGATIVE_CACHE_DAYS 内视为新鲜，不重复联网。"""
    if not record:
        return False
    raw = (record.get("checked_at") or "").strip()
    if not raw:
        return False
    try:
        checked = datetime.strptime(raw[:10], "%Y-%m-%d")
    except ValueError:
        return False
    return datetime.now() - checked < timedelta(days=NEGATIVE_CACHE_DAYS)


def _normalize_number(digits: str) -> str:
    """规范化标准番号数字部分：去掉多余补零并至少保留 3 位。"""
    stripped = digits.lstrip("0") or "0"
    return stripped.zfill(3)


def extract_code(filename: str) -> str:
    """从文件名提取并规范化番号为大写连字符形式；无法识别时返回空字符串。

    支持：
    - 标准形式：ABC-123
    - 下划线 / 空格 / 无分隔：abc_123 / abc 123 / abc123
    - FANZA 式补零：abc00123 -> ABC-123
    - FC2 形式：FC2-PPV-1234567 / fc2ppv-7654321 -> FC2-PPV-1234567
    - 站点前缀/后缀及 -C/-U/-HD/-CD1/-BEST 等版本后缀（不包含在番号本体中）
    - 忽略 720p、2024、123456 等纯数字或非番号词
    """
    stem = Path(filename).stem

    # 1. 优先匹配 FC2
    fc2_match = RE_FC2.search(stem)
    if fc2_match:
        return f"FC2-PPV-{fc2_match.group(1)}"

    # 2. 匹配带分隔符的标准番号（跳过非番号前缀词）
    for match in RE_STANDARD_SEP.finditer(stem):
        prefix = match.group(1).upper()
        digits = match.group(2)
        if prefix in NON_CODE_PREFIXES:
            continue
        return f"{prefix}-{_normalize_number(digits)}"

    # 3. 匹配无分隔符 / FANZA 式补零番号
    for match in RE_STANDARD_COMPACT.finditer(stem):
        prefix = match.group(1).upper()
        digits = match.group(2)
        if prefix in NON_CODE_PREFIXES:
            continue
        # 避免把 720p / 1080p 或单词后紧跟分辨率数字误判
        end_pos = match.end()
        if end_pos < len(stem) and stem[end_pos] in ("p", "P", "k", "K"):
            if end_pos + 1 == len(stem) or not stem[end_pos + 1].isalpha():
                continue
        return f"{prefix}-{_normalize_number(digits)}"

    return ""


def load_cache(cache_path: Path) -> Dict[str, Dict[str, str]]:
    """读取 mapping_cache.csv，返回以规范化番号为键的字典。"""
    cache: Dict[str, Dict[str, str]] = {}
    if not cache_path.exists():
        return cache

    with cache_path.open("r", encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f)
        for row in reader:
            raw_code = (row.get("code") or "").strip()
            if not raw_code:
                continue
            key = extract_code(raw_code) or raw_code.upper()
            cache[key] = {
                "code": key,
                "actresses": (row.get("actresses") or "").strip(),
                "release_date": (row.get("release_date") or "").strip(),
                "source_url": (row.get("source_url") or "").strip(),
                "title": (row.get("title") or "").strip(),
                "checked_at": (row.get("checked_at") or "").strip(),
            }
    return cache


def scan_existing_actress_dirs(target_dir: Path) -> Tuple[Dict[str, str], Dict[str, str]]:
    """扫描目标根目录已有演员子文件夹，返回 (精确名映射, 规范化小写映射)。"""
    exact: Dict[str, str] = {}
    normalized: Dict[str, str] = {}
    if not target_dir.exists():
        return exact, normalized

    for entry in target_dir.iterdir():
        if entry.is_dir():
            exact[entry.name] = entry.name
            norm_key = normalize_actress_name(entry.name).casefold()
            normalized.setdefault(norm_key, entry.name)
    return exact, normalized


def sanitize_folder_name(name: str) -> str:
    """清理文件夹名中的非法路径字符。"""
    return RE_INVALID_PATH_CHARS.sub("_", name).strip().rstrip(".") or "未知演员"


def resolve_actress_folder(
    actress_name: str,
    existing_exact: Dict[str, str],
    existing_normalized: Dict[str, str],
) -> str:
    """优先复用目标根目录已有同名演员文件夹，避免一人两文件夹。"""
    normalized = normalize_actress_name(actress_name)
    if normalized in existing_exact:
        return existing_exact[normalized]
    norm_key = normalized.casefold()
    if norm_key in existing_normalized:
        return existing_normalized[norm_key]
    return sanitize_folder_name(normalized)


def extract_year(release_date: str) -> str:
    """从发行日期提取年份 YYYY；无法提取时返回 '未知日期'。"""
    match = RE_YEAR.match(release_date.strip())
    return match.group(1) if match else "未知日期"


def scan_videos(target_dir: Path) -> List[Path]:
    """扫描指定目录顶层的视频文件（仅按扩展名判断，不读取文件内容）。"""
    if not target_dir.exists():
        raise FileNotFoundError(f"目录不存在: {target_dir}")
    if not target_dir.is_dir():
        raise NotADirectoryError(f"不是目录: {target_dir}")

    files = [
        entry
        for entry in target_dir.iterdir()
        if entry.is_file() and entry.suffix.lower() in VIDEO_EXTENSIONS
    ]
    return sorted(files, key=lambda p: p.name)


WINDOWS_RESERVED = {"CON", "PRN", "AUX", "NUL"} | {
    f"{p}{i}" for p in ("COM", "LPT") for i in range(1, 10)
}


def sanitize_filename_component(text: str) -> str:
    """清洗文件名片段：非法/控制字符换空格，合并空格，去首尾空格与点。"""
    cleaned = re.sub(r'[\\/:*?"<>|\x00-\x1f]', " ", text or "")
    cleaned = re.sub(r"\s+", " ", cleaned).strip(" .")
    return cleaned


def build_new_filename(
    code: str, title: str, actresses: List[str], extension: str
) -> str:
    """改名模式新文件名：番号 作品名 女优名.扩展名（番号原样不改）。

    总长（不含扩展名）上限 180 字符，超长只截作品名，
    番号与女优名完整保留。
    """
    code_part = sanitize_filename_component(code)
    title_part = sanitize_filename_component(title)
    actress_part = sanitize_filename_component(" ".join(actresses))
    parts = [p for p in (code_part, title_part, actress_part) if p]
    stem = " ".join(parts)
    # 只截作品名：番号+女优名完整保留，上限放宽到 240 字符（Windows 单名上限 255 内）
    fixed_len = len(code_part) + (len(actress_part) + 1 if actress_part else 0)
    limit = min(240, max(180, fixed_len))
    if len(stem) > limit and title_part:
        title_part = title_part[: max(0, limit - fixed_len - 1)].strip(" .")
        parts = [p for p in (code_part, title_part, actress_part) if p]
        stem = " ".join(parts)
    if len(stem) > 240:
        # 番号+女优名本身超 240 的极端情况：保番号，女优名截到上限内避免移动失败
        actress_part = actress_part[: max(0, 240 - len(code_part) - 1)].strip(" .")
        stem = " ".join(p for p in (code_part, actress_part) if p)
    if stem.upper() in WINDOWS_RESERVED:
        stem += "_"
    return stem + extension


def make_plan_row(
    filename: str,
    code: str,
    record: Optional[Dict[str, str]],
    existing_exact: Dict[str, str],
    existing_normalized: Dict[str, str],
    mode: str = MODE_CLASSIFY,
) -> Dict[str, str]:
    """由缓存/联网记录生成一行计划（分类与改名双模式共用）。"""
    base = {
        "filename": filename,
        "code": code,
        "actress": "",
        "title": "",
        "new_filename": filename,
        "release_date": "",
        "target_path": "",
        "source_url": "",
        "status": STATUS_NOT_FOUND,
    }
    if not code:
        base["status"] = STATUS_UNRECOGNIZED
        return base
    if record is None:
        return base
    actresses = [
        a.strip() for a in record.get("actresses", "").split(";") if a.strip()
    ]
    base["release_date"] = record.get("release_date", "")
    base["source_url"] = record.get("source_url", "")
    base["title"] = (record.get("title") or "").strip()
    if not actresses:
        return base
    base["actress"] = ";".join(actresses)
    if mode == MODE_RENAME:
        # 无作品名且非手动填名：不改名不移动
        if not base["title"] and base["source_url"] != "manual":
            base["status"] = STATUS_NOT_FOUND
            return base
        new_name = build_new_filename(
            code, base["title"], actresses, Path(filename).suffix
        )
        base["new_filename"] = new_name
        base["target_path"] = f"{RENAME_FOLDER}/{new_name}"
        base["status"] = STATUS_AUTO
        return base
    if len(actresses) == 1:
        folder = resolve_actress_folder(
            actresses[0], existing_exact, existing_normalized
        )
        base["target_path"] = f"{folder}/{filename}"
        base["status"] = STATUS_AUTO
    else:
        base["status"] = STATUS_MULTI
    return base


def build_plan(
    target_dir: Path,
    cache_path: Path,
    online: bool = True,
    mode: str = MODE_CLASSIFY,
) -> List[Dict[str, str]]:
    """扫描生成计划。注意：扫描预览会批量写缓存（含负缓存记账），不移动文件。"""
    cache = load_cache(cache_path)
    existing_exact, existing_normalized = scan_existing_actress_dirs(target_dir)
    videos = scan_videos(target_dir)
    rows: List[Dict[str, str]] = []
    seen_targets = set()
    pending: List[Dict[str, str]] = []

    def flush_pending() -> None:
        if pending:
            append_cache_records(cache_path, pending)
            pending.clear()

    for video in videos:
        filename = video.name
        code = extract_code(filename)
        record = cache.get(code) if code else None
        negative = bool(record and record.get("source_url") == "not_found"
                        and not (record.get("actresses") or "").strip())
        if code and online and (record is None or (negative and not cache_check_fresh(record))):
            online_record = lookup_online(code)
            if online_record is not None:
                online_record.setdefault("checked_at", datetime.now().strftime("%Y-%m-%d"))
                pending.append(online_record)
                cache[code] = online_record
                record = online_record
            else:
                record = negative_cache_record(code)
                pending.append(record)
                cache[code] = record
        elif (
            code and record is not None and not negative
            and mode == MODE_RENAME
            and not (record.get("title") or "").strip()
            and record.get("source_url") != "manual"
            and online and not cache_check_fresh(record)
        ):
            online_record = lookup_online(code)
            record = dict(record)
            record["checked_at"] = datetime.now().strftime("%Y-%m-%d")
            if online_record and (online_record.get("title") or "").strip():
                record["title"] = online_record["title"]
            pending.append(record)
            cache[code] = record
        if len(pending) >= 25:
            flush_pending()
        row = make_plan_row(filename, code, record, existing_exact, existing_normalized, mode)
        if row["status"] == STATUS_AUTO and row["target_path"]:
            key = row["target_path"].casefold()
            if key in seen_targets or (target_dir / row["target_path"]).exists():
                row["status"] = STATUS_CONFLICT
            else:
                seen_targets.add(key)
        rows.append(row)
    flush_pending()
    rows.sort(key=lambda r: (STATUS_ORDER.get(r["status"], 99), r["actress"], r["release_date"], r["filename"]))
    return rows


def write_plan(plan_path: Path, rows: List[Dict[str, str]]) -> None:
    """将计划表写入 CSV。"""
    plan_path.parent.mkdir(parents=True, exist_ok=True)
    with plan_path.open("w", encoding="utf-8-sig", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=PLAN_COLUMNS)
        writer.writeheader()
        writer.writerows({k: r.get(k, "") for k in PLAN_COLUMNS} for r in rows)


def print_plan_preview(rows: List[Dict[str, str]], plan_path: Path) -> None:
    """在终端打印计划表预览与各状态计数。"""
    print(f"计划表已写入: {plan_path}（共 {len(rows)} 条）")
    print("-" * 100)
    header = f"{'状态':<8} | {'番号':<16} | {'演员':<16} | {'发行日期':<10} | {'文件名'} -> {'目标路径'}"
    print(header)
    print("-" * 100)
    for row in rows:
        target_display = row["target_path"] if row["target_path"] else "-"
        print(
            f"{row['status']:<8} | {row['code'] or '-':<16} | "
            f"{row['actress'] or '-':<16} | {row['release_date'] or '-':<10} | "
            f"{row['filename']} -> {target_display}"
        )
    print("-" * 100)

    counts = Counter(row["status"] for row in rows)
    print("状态统计:")
    for status in (STATUS_AUTO, STATUS_MULTI, STATUS_NOT_FOUND, STATUS_UNRECOGNIZED, STATUS_CONFLICT):
        print(f"  {status}: {counts.get(status, 0)}")


def generate_batch_id() -> str:
    """生成移动批次 ID（时间戳 + 随机十六进制串）。"""
    ts = datetime.now().strftime("%Y%m%d_%H%M%S")
    return f"{ts}_{secrets.token_hex(4)}"


def _read_log_rows(log_path: Path) -> List[Dict[str, str]]:
    """读取 move_log.csv 所有有效行，兼容旧版无 batch_id/undone 列的日志。"""
    rows: List[Dict[str, str]] = []
    with log_path.open("r", encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f)
        for row in reader:
            if not any((v or "").strip() for k, v in row.items() if k is not None):
                continue
            rows.append(
                {
                    "时间": (row.get("时间") or "").strip(),
                    "原路径": (row.get("原路径") or "").strip(),
                    "新路径": (row.get("新路径") or "").strip(),
                    "batch_id": (row.get("batch_id") or "").strip(),
                    "undone": (row.get("undone") or "").strip(),
                }
            )
    return rows


def _write_log_rows(log_path: Path, rows: List[Dict[str, str]]) -> None:
    """原子重写 move_log.csv（使用当前 LOG_COLUMNS 表头）。"""
    log_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = log_path.with_name(f".{log_path.name}.{secrets.token_hex(4)}.tmp")
    with tmp_path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=LOG_COLUMNS)
        writer.writeheader()
        for row in rows:
            writer.writerow({col: row.get(col, "") for col in LOG_COLUMNS})
    tmp_path.replace(log_path)


def _upgrade_log_if_needed(log_path: Path) -> None:
    """若旧日志缺少 batch_id 或 undone 列，原地补齐表头并保留旧数据。"""
    with log_path.open("r", encoding="utf-8-sig", newline="") as f:
        reader = csv.reader(f)
        header = next(reader, None)
    if not header:
        return
    if [h.strip() for h in header] == LOG_COLUMNS:
        return
    rows = _read_log_rows(log_path)
    _write_log_rows(log_path, rows)


def append_move_log(
    log_path: Path,
    src: Path,
    dst: Path,
    batch_id: str = "",
) -> None:
    """向 move_log.csv 追加一条移动记录（时间,原路径,新路径,batch_id,undone）。"""
    log_path.parent.mkdir(parents=True, exist_ok=True)
    if not batch_id:
        batch_id = generate_batch_id()
    file_exists = log_path.exists() and log_path.stat().st_size > 0
    if file_exists:
        _upgrade_log_if_needed(log_path)
    timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    with log_path.open("a", encoding="utf-8", newline="") as f:
        writer = csv.writer(f)
        if not file_exists:
            writer.writerow(LOG_COLUMNS)
        writer.writerow([timestamp, str(src.resolve()), str(dst.resolve()), batch_id, ""])


def apply_plan(
    target_dir: Path,
    rows: List[Dict[str, str]],
    log_path: Path,
) -> Dict[str, object]:
    """执行计划表中「单人自动归」文件的移动操作。

    每次执行生成一个 batch_id 写入 move_log.csv；
    逐文件 try/except，单文件失败或目标已存在时跳过不覆盖并继续处理其余文件。
    """
    moved = 0
    failed: List[Dict[str, str]] = []
    batch_id = generate_batch_id()
    seen_dsts = set()

    for row in rows:
        if row.get("status") != STATUS_AUTO or not row.get("target_path"):
            continue

        filename = row.get("filename", "")
        try:
            src = target_dir / filename
            dst = target_dir / row["target_path"]

            if not src.exists():
                reason = "源文件不存在"
                print(f"[跳过] {filename}: {reason}: {src}")
                failed.append({"filename": filename, "reason": reason})
                continue

            if str(dst).casefold() in seen_dsts:
                reason = "本批内目标重名，跳过不覆盖"
                print(f"[跳过] {filename}: {reason}: {dst}")
                failed.append({"filename": filename, "reason": reason})
                continue
            seen_dsts.add(str(dst).casefold())
            if dst.exists():
                reason = "目标文件已存在，跳过不覆盖"
                print(f"[跳过] {filename}: {reason}: {dst}")
                failed.append({"filename": filename, "reason": reason})
                continue

            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.move(str(src), str(dst))
            try:
                append_move_log(log_path, src, dst, batch_id=batch_id)
            except Exception as log_exc:
                reason = f"已移动但写日志失败: {log_exc}"
                print(f"[失败] {filename}: {reason}")
                failed.append({"filename": filename, "reason": reason})
                continue
            print(f"[移动] {src.name} -> {row['target_path']}")
            moved += 1
        except Exception as exc:
            reason = str(exc) or exc.__class__.__name__
            print(f"[失败] {filename}: {reason}")
            failed.append({"filename": filename, "reason": reason})

    used_batch_id = batch_id if moved > 0 else ""
    batch_display = f"批次 {used_batch_id}" if used_batch_id else "无新批次"
    summary = (
        f"执行完成（{batch_display}）: 已移动 {moved} 个，失败 {len(failed)} 个。"
        f"日志: {log_path}"
    )
    print(summary)
    return {
        "batch_id": used_batch_id,
        "moved": moved,
        "skipped": len(failed),
        "failed": failed,
        "summary": summary,
    }


def remove_empty_dirs(dirs: List[Path]) -> List[Path]:
    """自底向上只删除空目录（rmdir 语义）：非空绝不删、不递归强删。

    返回实际删除的目录列表。
    """
    removed: List[Path] = []
    for d in sorted(set(dirs), key=lambda p: len(p.parts), reverse=True):
        try:
            if d.is_dir() and not any(d.iterdir()):
                d.rmdir()
                removed.append(d)
                print(f"[清理空文件夹] {d}")
        except OSError:
            continue
    return removed


def find_empty_dirs(root: Path, max_depth: int = 2) -> List[Path]:
    """找出 root 下 max_depth 层内可清理的空目录（演员/年两层结构）。

    年子文件夹为空可删（旧版年月子文件夹空残留同样适用）；演员文件夹
    本身为空、或里面只剩空的子文件夹（删掉子层后变空）也可删。
    含任何文件的目录不列入。
    """
    root = root.resolve()
    removable: List[Path] = []
    if not root.is_dir():
        return removable
    for actress_dir in sorted(p for p in root.iterdir() if p.is_dir()):
        children = list(actress_dir.iterdir())
        subdirs = [p for p in children if p.is_dir()]
        files = [p for p in children if not p.is_dir()]
        empty_subs = [p for p in subdirs if not any(p.iterdir())] if max_depth >= 2 else []
        removable.extend(empty_subs)
        if not files and len(empty_subs) == len(subdirs):
            removable.append(actress_dir)
    return sorted(removable, key=lambda p: len(p.parts), reverse=True)


def clean_empty(root: Path) -> int:
    """列出 root 下两层内的空目录，确认后才删除。返回删除个数。"""
    if not root.is_dir():
        print(f"错误: 不是文件夹: {root}", file=sys.stderr)
        return 0
    targets = find_empty_dirs(root)
    if not targets:
        print(f"没有空文件夹需要清理: {root}")
        return 0
    print(f"以下 {len(targets)} 个空文件夹将被删除（非空文件夹不动）：")
    for d in targets:
        print(f"  {d}")
    try:
        ans = input("确认删除吗？(y/回车): ").strip().lower()
    except (EOFError, KeyboardInterrupt):
        ans = ""
    if ans != "y":
        print("已取消，没有删除任何文件夹。")
        return 0
    removed = remove_empty_dirs(targets)
    print(f"清理完成: 已删除 {len(removed)} 个空文件夹。")
    return len(removed)


def undo_moves(log_path: Path) -> Dict[str, object]:
    """根据 move_log.csv 逆序撤销最近一个未撤销批次，并清理本次变空的文件夹。

    旧日志无 batch_id 列时整体视为一个批次（legacy）；
    撤销完毕后在日志中为该批次写入 undone 标记，下次撤销自动指向再上一批。
    逐文件 try/except，单文件失败或原路径已存在时跳过不覆盖并继续处理其余文件。
    """
    if not log_path.exists():
        summary = f"未找到移动日志，无需撤销: {log_path}"
        print(summary)
        return {
            "batch_id": "",
            "restored": 0,
            "skipped": 0,
            "failed": [],
            "removed_dirs": 0,
            "summary": summary,
        }

    all_rows = _read_log_rows(log_path)
    valid_indices = [
        idx
        for idx, row in enumerate(all_rows)
        if row["原路径"] and row["新路径"]
    ]

    if not valid_indices:
        summary = f"移动日志为空，无需撤销: {log_path}"
        print(summary)
        return {
            "batch_id": "",
            "restored": 0,
            "skipped": 0,
            "failed": [],
            "removed_dirs": 0,
            "summary": summary,
        }

    target_batch_id: Optional[str] = None
    for idx in reversed(valid_indices):
        row = all_rows[idx]
        if not row["undone"]:
            target_batch_id = row["batch_id"] or LEGACY_BATCH_ID
            break

    if target_batch_id is None:
        summary = "所有批次均已撤销，无需撤销。"
        print(summary)
        return {
            "batch_id": "",
            "restored": 0,
            "skipped": 0,
            "failed": [],
            "removed_dirs": 0,
            "summary": summary,
        }

    batch_indices = [
        idx
        for idx in valid_indices
        if not all_rows[idx]["undone"]
        and (all_rows[idx]["batch_id"] or LEGACY_BATCH_ID) == target_batch_id
    ]

    restored = 0
    failed: List[Dict[str, str]] = []
    candidate_dirs: List[Path] = []

    for idx in reversed(batch_indices):
        row = all_rows[idx]
        src = Path(row["原路径"])
        dst = Path(row["新路径"])
        filename = dst.name or src.name or str(dst)
        try:
            # 目标结构为 视频文件夹/演员名/年/文件（旧版为年月层）：子层与演员层是清理候选，
            # 仅当演员层确实位于原文件所在文件夹之下时才纳入，避免误删别处目录。
            if dst.parent.parent == src.parent:
                # 新结构 演员名/文件 或 修改完成/文件
                candidate_dirs.append(dst.parent)
            elif dst.parent.parent.parent == src.parent:
                # 旧结构 演员名/年/文件
                candidate_dirs.extend([dst.parent, dst.parent.parent])

            if not dst.exists():
                reason = "目标文件不存在（可能已撤销或被移动）"
                print(f"[跳过] {filename}: {reason}: {dst}")
                failed.append({"filename": filename, "reason": reason})
                continue

            if src.exists():
                reason = "原路径已存在文件，跳过不覆盖"
                print(f"[跳过] {filename}: {reason}: {src}")
                failed.append({"filename": filename, "reason": reason})
                continue

            src.parent.mkdir(parents=True, exist_ok=True)
            shutil.move(str(dst), str(src))
            print(f"[撤销] {dst} -> {src}")
            restored += 1
        except Exception as exc:
            reason = str(exc) or exc.__class__.__name__
            print(f"[失败] {filename}: {reason}")
            failed.append({"filename": filename, "reason": reason})

    removed = remove_empty_dirs(candidate_dirs)
    undone_mark = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    for idx in batch_indices:
        all_rows[idx]["undone"] = undone_mark
    _write_log_rows(log_path, all_rows)

    summary = (
        f"撤销完成（批次 {target_batch_id}）: 已恢复 {restored} 个，"
        f"失败 {len(failed)} 个，清理空文件夹 {len(removed)} 个。"
    )
    print(summary)
    return {
        "batch_id": target_batch_id,
        "restored": restored,
        "skipped": len(failed),
        "failed": failed,
        "removed_dirs": len(removed),
        "summary": summary,
    }


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="视频整理工具：分类模式（演员名/原文件）或改名模式（番号 作品名 女优名进修改完成），默认 dry-run。"
    )
    parser.add_argument(
        "--dir",
        type=Path,
        default=DEFAULT_DIR,
        help=f"待扫描的视频目录（默认: {DEFAULT_DIR.name}/）",
    )
    parser.add_argument(
        "--cache",
        type=Path,
        default=DEFAULT_CACHE,
        help=f"番号映射缓存 CSV（默认: {DEFAULT_CACHE.name}）",
    )
    parser.add_argument(
        "--plan",
        type=Path,
        default=DEFAULT_PLAN,
        help=f"输出计划表 CSV（默认: {DEFAULT_PLAN.name}）",
    )
    parser.add_argument(
        "--log",
        type=Path,
        default=DEFAULT_LOG,
        help=f"移动日志 CSV（默认: {DEFAULT_LOG.name}）",
    )
    parser.add_argument(
        "--mode",
        choices=[MODE_CLASSIFY, MODE_RENAME],
        default=MODE_CLASSIFY,
        help="classify=分类模式（默认）；rename=改名模式",
    )
    online_group = parser.add_mutually_exclusive_group()
    online_group.add_argument(
        "--online",
        dest="online",
        action="store_true",
        default=True,
        help="缓存未命中时联网查番号（默认开启，命中后写回缓存）",
    )
    online_group.add_argument(
        "--offline",
        dest="online",
        action="store_false",
        help="不联网，只用本地缓存（未命中走「查不到」）",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--apply",
        action="store_true",
        help="执行「单人自动归」文件移动并记录到 move_log.csv",
    )
    mode.add_argument(
        "--undo",
        action="store_true",
        help="读取 move_log.csv 逆序把已移动文件恢复回原路径，并清理空文件夹",
    )
    mode.add_argument(
        "--clean-empty",
        action="store_true",
        help="列出 --dir 下两层内（演员/年，兼容旧年月残留）的空文件夹，确认后删除",
    )
    return parser.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)

    if args.undo:
        undo_moves(args.log)
        return 0

    if args.clean_empty:
        clean_empty(args.dir)
        return 0

    try:
        rows = build_plan(args.dir, args.cache, online=args.online, mode=args.mode)
    except (FileNotFoundError, NotADirectoryError) as exc:
        print(f"错误: {exc}", file=sys.stderr)
        return 1

    write_plan(args.plan, rows)
    print_plan_preview(rows, args.plan)
    if args.online:
        print(
            f"联网查询: 发出 {ONLINE_STATS['requests']} 次请求，"
            f"新查到 {ONLINE_STATS['hits']} 个番号（扫描预览已批量写缓存，含查不到的负缓存记账）"
        )
    else:
        print("离线模式（--offline）：未联网，只用本地缓存")

    if args.apply:
        print("\n开始执行移动 (--apply)...")
        apply_plan(args.dir, rows, args.log)
    else:
        print("\n当前为 dry-run 模式，未移动任何文件。确认无误后可加 --apply 执行。")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
