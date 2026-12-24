#!/usr/bin/env python3
"""视频分类工具交互向导（双击运行版）。

流程：选视频文件夹 -> 生成计划表（大字 HTML 预览 + CSV）-> 确认后才移动。
多人出演 / 查不到 / 未识别的文件不会自动移动，单列在计划表里。
移动记日志，可在启动菜单选「撤销」按日志还原。
"""
from __future__ import annotations

import html
import sys
import webbrowser
from collections import Counter
from datetime import datetime
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import classify  # noqa: E402

CACHE = SCRIPT_DIR / "mapping_cache.csv"
PLAN_CSV = SCRIPT_DIR / "分类计划表.csv"
PLAN_HTML = SCRIPT_DIR / "分类计划表.html"
LOG = SCRIPT_DIR / "move_log.csv"

STATUS_LABEL = {
    classify.STATUS_AUTO: "单人自动归",
    classify.STATUS_MULTI: "多人待定",
    classify.STATUS_NOT_FOUND: "查不到",
    classify.STATUS_UNRECOGNIZED: "未识别",
}


def pause(msg: str = "按回车键退出...") -> None:
    try:
        input(msg)
    except (EOFError, KeyboardInterrupt):
        pass


def ask_folder() -> Path | None:
    print("请把视频文件夹拖到这个窗口里，然后按回车；")
    print("也可以直接粘贴/输入文件夹的完整路径，例如 F:\\迅雷下载\\新建文件夹")
    while True:
        try:
            raw = input("\n视频文件夹路径: ").strip()
        except (EOFError, KeyboardInterrupt):
            return None
        raw = raw.strip("\ufeff").strip('"').strip("'").strip()
        if not raw:
            print("没有输入路径。")
            continue
        folder = Path(raw).expanduser()
        if not folder.exists():
            print(f"这个路径不存在，请检查后重新输入: {folder}")
            continue
        if not folder.is_dir():
            print(f"这不是一个文件夹，请重新输入: {folder}")
            continue
        return folder


def write_html_preview(rows: list[dict[str, str]], folder: Path) -> None:
    counts = Counter(r["status"] for r in rows)
    summary = "　".join(
        f"{STATUS_LABEL[s]} {counts.get(s, 0)} 个"
        for s in (classify.STATUS_AUTO, classify.STATUS_MULTI,
                  classify.STATUS_NOT_FOUND, classify.STATUS_UNRECOGNIZED)
    )
    trs = []
    for r in rows:
        actress = html.escape(r["actress"].replace(";", "、") or "-")
        target = html.escape(r["target_path"] or "（不自动移动）")
        source = r["source_url"]
        source_cell = (
            f'<a href="{html.escape(source, quote=True)}">来源</a>' if source else "-"
        )
        cls = {
            classify.STATUS_AUTO: "auto",
            classify.STATUS_MULTI: "multi",
            classify.STATUS_NOT_FOUND: "notfound",
            classify.STATUS_UNRECOGNIZED: "unrec",
        }.get(r["status"], "")
        trs.append(
            f'<tr class="{cls}"><td>{html.escape(r["status"])}</td>'
            f'<td>{html.escape(r["code"] or "-")}</td>'
            f"<td>{actress}</td>"
            f'<td>{html.escape(r["release_date"] or "-")}</td>'
            f'<td class="fn">{html.escape(r["filename"])}</td>'
            f'<td class="fn">{target}</td>'
            f"<td>{source_cell}</td></tr>"
        )
    doc = f"""<!DOCTYPE html>
<html lang="zh-CN"><head><meta charset="utf-8">
<title>分类计划表</title>
<style>
body {{ font-family: "Microsoft YaHei", sans-serif; font-size: 19px;
       background: #ffffff; color: #111; margin: 24px; }}
h1 {{ font-size: 28px; }}
.summary {{ font-size: 21px; font-weight: bold; margin: 12px 0; }}
table {{ border-collapse: collapse; width: 100%; }}
th, td {{ border: 1px solid #999; padding: 8px 10px; text-align: left;
          vertical-align: top; }}
th {{ background: #222; color: #fff; }}
tr.multi {{ background: #fff3cd; }}
tr.notfound, tr.unrec {{ background: #f8d7da; }}
td.fn {{ word-break: break-all; }}
</style></head><body>
<h1>分类计划表</h1>
<p>视频文件夹：{html.escape(str(folder))}<br>
生成时间：{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}　共 {len(rows)} 个文件</p>
<p class="summary">{summary}</p>
<p>黄色=多人出演待你定；红色=查不到/未识别。它们不会被自动移动。
确认无误后回到黑色窗口输入 y 才会移动「单人自动归」的文件。</p>
<table><tr><th>状态</th><th>番号</th><th>演员</th><th>发行日期</th>
<th>文件名</th><th>将移动到</th><th>来源</th></tr>
{''.join(trs)}
</table></body></html>
"""
    PLAN_HTML.write_text(doc, encoding="utf-8")


def do_classify() -> None:
    folder = ask_folder()
    if folder is None:
        return
    print(f"\n正在扫描: {folder}")
    print("只看这一层的文件名，不打开视频内容；已在演员子文件夹里的不会动。")
    print("缓存里没有的番号会联网查询（每个约 2-3 秒），请耐心等...\n")
    try:
        rows = classify.build_plan(folder, CACHE, online=True)
    except (FileNotFoundError, NotADirectoryError) as exc:
        print(f"错误: {exc}")
        return
    if not rows:
        print("这个文件夹这一层没有找到视频文件（mp4/mkv/avi/wmv/mov/ts）。")
        return
    classify.write_plan(PLAN_CSV, rows)
    write_html_preview(rows, folder)
    counts = Counter(r["status"] for r in rows)
    print("=" * 60)
    print(f"计划表已生成，共 {len(rows)} 个文件：")
    for s in (classify.STATUS_AUTO, classify.STATUS_MULTI,
              classify.STATUS_NOT_FOUND, classify.STATUS_UNRECOGNIZED):
        print(f"  {STATUS_LABEL[s]}: {counts.get(s, 0)} 个")
    print(f"联网查询: 发出 {classify.ONLINE_STATS['requests']} 次请求，"
          f"新查到 {classify.ONLINE_STATS['hits']} 个番号（已存缓存）")
    print(f"计划表文件: {PLAN_CSV}")
    print("=" * 60)
    try:
        webbrowser.open(PLAN_HTML.as_uri())
        print("已在浏览器打开大字计划表预览，请检查。")
    except Exception:
        print(f"浏览器没自动打开，请手动打开: {PLAN_HTML}")
    auto = counts.get(classify.STATUS_AUTO, 0)
    if auto == 0:
        print("\n没有可自动归类的文件，不移动任何东西。")
        return
    print(f"\n检查计划表无误后，输入 y 并回车，就会把 {auto} 个「单人自动归」")
    print("文件移动到 演员名/年子文件夹/ 里（原文件名不变）。")
    print("多人待定、查不到、未识别的文件不会动。直接回车 = 不移动。")
    try:
        ans = input("确认移动吗？(y/回车): ").strip().lower()
    except (EOFError, KeyboardInterrupt):
        ans = ""
    if ans != "y":
        print("\n已取消，没有移动任何文件。计划表保留着，随时可再跑。")
        return
    print("\n开始移动...")
    classify.apply_plan(folder, rows, LOG)
    print(f"\n移动日志: {LOG}")
    print("想撤销：重新双击运行，菜单选 2「撤销上次移动」，按日志全部还原。")


def do_clean_empty() -> None:
    print("清理空文件夹：只删你指定文件夹下两层内（演员/年，含旧年月残留）的空目录，")
    print("里面还有文件的文件夹绝不动。适合清掉撤销后留下的空演员文件夹。")
    folder = ask_folder()
    if folder is None:
        return
    targets = classify.find_empty_dirs(folder)
    if not targets:
        print(f"\n没有空文件夹需要清理: {folder}")
        return
    print(f"\n以下 {len(targets)} 个空文件夹将被删除：")
    for d in targets:
        print(f"  {d}")
    try:
        ans = input("\n确认删除吗？(y/回车): ").strip().lower()
    except (EOFError, KeyboardInterrupt):
        ans = ""
    if ans != "y":
        print("已取消，没有删除任何文件夹。")
        return
    removed = classify.remove_empty_dirs(targets)
    print(f"\n清理完成: 已删除 {len(removed)} 个空文件夹。")


def do_undo() -> None:
    if not LOG.exists():
        print("还没有移动日志，没有可撤销的移动。")
        return
    print("将按移动日志把已移动文件全部还原回原位置，")
    print("移动时建出的空演员/年文件夹会一并清理（还有文件的保留）。")
    try:
        ans = input("确认撤销吗？(y/回车): ").strip().lower()
    except (EOFError, KeyboardInterrupt):
        ans = ""
    if ans != "y":
        print("已取消。")
        return
    classify.undo_moves(LOG)


def main() -> int:
    print("=" * 60)
    print("视频分类工具（按演员 + 发行年份分类）")
    print("先出计划表，你确认后才移动；多人/查不到/未识别不自动动。")
    print("=" * 60)
    print("  1 = 分类视频（生成计划表，确认后移动）")
    print("  2 = 撤销上次移动（按日志还原，并清理空文件夹）")
    print("  3 = 清理空文件夹（删指定文件夹下两层内的空目录）")
    print("  0 = 退出")
    try:
        choice = input("\n请输入数字后回车: ").strip().strip("\ufeff")
    except (EOFError, KeyboardInterrupt):
        return 0
    if choice == "1":
        do_classify()
    elif choice == "2":
        do_undo()
    elif choice == "3":
        do_clean_empty()
    elif choice == "0":
        return 0
    else:
        print("输入不对，请输入 1、2、3 或 0。")
    pause()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
