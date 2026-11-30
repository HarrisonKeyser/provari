$here   = Split-Path -Parent $MyInvocation.MyCommand.Path
$script = Join-Path $here 'ProvariGUI.pyw'
$icon   = Join-Path $here 'provari.ico'

# Prefer a windowless Python so no console appears; fall back to the .bat launcher.
$target = $null; $arguments = ''
foreach ($name in 'pyw', 'pythonw') {
    $cmd = Get-Command $name -ErrorAction SilentlyContinue
    if ($cmd) { $target = $cmd.Source; break }
}
if ($target) {
    if ((Split-Path -Leaf $target) -ieq 'pyw.exe') { $arguments = "-3 `"$script`"" } else { $arguments = "`"$script`"" }
} else {
    $target = Join-Path $here 'Start Provari Solver.bat'
}

$shell = New-Object -ComObject WScript.Shell
$places = @(
    [Environment]::GetFolderPath('Desktop'),
    (Join-Path ([Environment]::GetFolderPath('StartMenu')) 'Programs')
)
foreach ($dir in $places) {
    if (-not (Test-Path $dir)) { continue }
    $lnk = $shell.CreateShortcut((Join-Path $dir 'Provari Solver.lnk'))
    $lnk.TargetPath       = $target
    $lnk.Arguments        = $arguments
    $lnk.WorkingDirectory = $here
    $lnk.IconLocation     = "$icon,0"
    $lnk.Description      = 'Find and prove forced wins in Atomic chess'
    if ($target -like '*.bat') { $lnk.WindowStyle = 7 }
    $lnk.Save()
    Write-Host "Created shortcut in $dir"
}
Write-Host ''
Write-Host 'Done. Look for "Provari Solver" on your desktop or in the Start menu.'
