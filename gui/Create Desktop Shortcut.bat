@echo off
rem Puts a "Provari Solver" shortcut (with icon) on your desktop and in the Start menu.
powershell -NoProfile -ExecutionPolicy Bypass -File "%~dp0make_shortcut.ps1"
pause
