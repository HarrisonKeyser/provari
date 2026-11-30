@echo off
rem Starts the Provari Solver window without leaving a console open.
cd /d "%~dp0"

where pyw >nul 2>nul
if %errorlevel%==0 (
    start "" pyw -3 "%~dp0ProvariGUI.pyw"
    exit /b
)
where pythonw >nul 2>nul
if %errorlevel%==0 (
    start "" pythonw "%~dp0ProvariGUI.pyw"
    exit /b
)
where py >nul 2>nul
if %errorlevel%==0 (
    py -3 "%~dp0ProvariGUI.pyw"
    if errorlevel 1 pause
    exit /b
)
where python >nul 2>nul
if %errorlevel%==0 (
    python "%~dp0ProvariGUI.pyw"
    if errorlevel 1 pause
    exit /b
)

echo.
echo  Python 3 was not found on this computer.
echo.
echo  Install it from https://www.python.org/downloads/windows/
echo  (keep "tcl/tk and IDLE" ticked, and tick "Add python.exe to PATH"),
echo  then double-click this file again.
echo.
pause
