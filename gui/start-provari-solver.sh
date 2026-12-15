#!/bin/sh
# Starts Provari Solver on Linux (or macOS): Python 3.11 or newer, with Tkinter.
cd "$(dirname "$0")" || exit 1
for py in python3 python; do
  if command -v "$py" >/dev/null 2>&1; then
    if ! "$py" -c "import tkinter" 2>/dev/null; then
      echo "Python's Tkinter is missing. Install it: python3-tk (Debian, Ubuntu), python3-tkinter (Fedora), tk (Arch)." >&2
      exit 1
    fi
    exec "$py" ProvariGUI.pyw "$@"
  fi
done
echo "Python 3 wasn't found: install Python 3.11 or newer." >&2
exit 1
