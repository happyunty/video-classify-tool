@echo off
chcp 65001 >nul
title 视频分类工具
cd /d "%~dp0"
"%~dp0python\python.exe" "%~dp0wizard.py"
if errorlevel 1 (
  echo.
  echo 程序出错了，请把上面的报错截图发给 Muse。
  pause
)
