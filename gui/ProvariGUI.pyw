#!/usr/bin/env python3
"""
Provari Solver - a point-and-click front end for provari, the Atomic chess
forced-win prover (https://github.com/aiorla/provari).

Set up a position on the board (or paste a FEN), press Solve, and provari
searches for a forced win. Wins are saved as proof files you can verify
and explore from the same window.

Needs only Python 3 with Tkinter (included with the python.org installer).
Look: the Sun Valley ttk theme by rdbende (MIT, in ./theme, recoloured), the
cburnett chess pieces (GPLv2+, in ./pieces). Rules: python-chess (GPL-3.0+, in ./lib).
Styled after solvedchess.com.
"""

import codecs
import datetime
import hashlib
import json
import math
import os
import queue
import re
import subprocess
import sys
import threading
import time
import tkinter as tk
import tkinter.font as tkfont
from tkinter import ttk, filedialog, messagebox

# python-chess (GPL-3.0+) ships in ./lib and supplies the Atomic chess rules.
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "lib"))
import chess  # noqa: E402
import chess.variant  # noqa: E402

APP_NAME = "Provari Solver"
APP_DIR = os.path.dirname(os.path.abspath(__file__))
PARENT_DIR = os.path.dirname(APP_DIR)
SETTINGS_FILE = os.path.join(APP_DIR, "settings.json")
HISTORY_FILE = os.path.join(APP_DIR, "history.json")
QUEUE_FILE = os.path.join(APP_DIR, "queue.json")
PROOFS_DIR = os.path.join(APP_DIR, "Proofs")
PIECES_DIR = os.path.join(APP_DIR, "pieces")
THEME_FILE = os.path.join(APP_DIR, "theme", "sv.tcl")
GAME_FILE = os.path.join(APP_DIR, "game.json")
CACHE_DIR = os.path.join(APP_DIR, "cache")
IS_WIN = os.name == "nt"
EXE_NAME = "provari.exe" if IS_WIN else "provari"
TB_SEP = ";" if IS_WIN else ":"
# provari has no "unlimited" setting, so "No time limit" passes a budget of ~16 weeks:
# the search ends when it finds a win, proves there is none, fills its memory, or you press Stop.
UNLIMITED_SECONDS = 10_000_000
START_FEN = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"

UI_FONT, MONO_FONT, PIECE_FONT = "Segoe UI", "Consolas", "Segoe UI Symbol"
if not IS_WIN:
    UI_FONT, MONO_FONT, PIECE_FONT = "DejaVu Sans", "DejaVu Sans Mono", "DejaVu Sans"

# Glyph fallback, used only if the piece images are missing.
FILLED = {"k": "♚", "q": "♛", "r": "♜", "b": "♝", "n": "♞", "p": "♟"}
OUTLINE = {"k": "♔", "q": "♕", "r": "♖", "b": "♗", "n": "♘", "p": "♙"}
PIECE_NAMES = {"k": "King", "q": "Queen", "r": "Rook", "b": "Bishop", "n": "Knight", "p": "Pawn"}

BOARD_THEMES = {
    # name: (light squares, dark squares)
    "Solved": ("#e9d3c1", "#b96b58"),
    "Green": ("#ebecd0", "#779556"),
    "Blue": ("#dee3e6", "#8ca2ad"),
    "Brown": ("#f0d9b5", "#b58863"),
}

# Colours of the plain-Tk parts (the ttk parts come from the recoloured Sun Valley theme).
PALETTES = {
    "dark": {
        "bg": "#0f1113", "panel": "#181a1d", "fg": "#edf0f4", "muted": "#a2a4a8", "text_bg": "#15171a",
        "text_fg": "#e6e8ec", "cmd": "#7f8184", "err": "#ff9b87", "good": "#c2ec9f", "head": "#ffc0a8",
        "sel": "#5a3328", "accent": "#f37d65", "soft_bg": "#442a24", "soft_fg": "#ffc0a8",
        "banner": {"info": ("#181a1d", "#edf0f4", "#323437"), "win": ("#17261a", "#c2ec9f", "#7fbf55"),
                   "lose": ("#341b19", "#ffb4a8", "#e5534b"), "warn": ("#2f2618", "#f3c969", "#d9a33a"),
                   "run": ("#2a1c18", "#ffc0a8", "#f37d65")},
    },
    "light": {
        "bg": "#fafafa", "panel": "#ffffff", "fg": "#1c1c1c", "muted": "#6b6b6b", "text_bg": "#ffffff",
        "text_fg": "#1c1c1c", "cmd": "#8a8a8a", "err": "#c42b1c", "good": "#0f7b0f", "head": "#b4432c",
        "sel": "#f6c9bb", "accent": "#d6583e", "soft_bg": "#fbe1d9", "soft_fg": "#8a2f1c",
        "banner": {"info": ("#f0f0f0", "#222222", "#bdbdbd"), "win": ("#dff6dd", "#0e5a0e", "#107c10"),
                   "lose": ("#fde7e9", "#a4262c", "#c42b1c"), "warn": ("#fff4ce", "#6b4d00", "#c19c00"),
                   "run": ("#fbe9e3", "#8a2f1c", "#d6583e")},
    },
}

STATUS_RE = re.compile(r"^\s*\d+(\.\d+)?\s*(ms|s|m|h)\b.*\bnodes\b")
SAN_RE = re.compile(r"^(O-O(-O)?|[KQRBN]?[a-h]?[1-8]?x?[a-h][1-8](=[QRBN])?)[+#]?$")
UCI_RE = re.compile(r"^[a-h][1-8][a-h][1-8][qrbn]?$")
# --------------------------------------------------------------------------- FEN

def parse_fen(fen):
    """Return (board[64], side, castling, ep, halfmove, fullmove). Square 0 = a8."""
    parts = fen.strip().split()
    if not parts:
        raise ValueError("The FEN is empty.")
    rows = parts[0].split("/")
    if len(rows) != 8:
        raise ValueError("The board part of a FEN needs 8 ranks separated by '/'.")
    board = []
    for row in rows:
        squares = []
        for ch in row:
            if ch.isdigit():
                squares.extend([None] * int(ch))
            elif ch.lower() in FILLED:
                squares.append(ch)
            else:
                raise ValueError(f"Unknown piece letter '{ch}' in the FEN.")
        if len(squares) != 8:
            raise ValueError(f"The rank '{row}' does not have 8 squares.")
        board.extend(squares)
    side = parts[1] if len(parts) > 1 else "w"
    if side not in ("w", "b"):
        raise ValueError("The side to move must be 'w' or 'b'.")
    castling = parts[2] if len(parts) > 2 else "-"
    ep = parts[3] if len(parts) > 3 else "-"
    half = parts[4] if len(parts) > 4 else "0"
    full = parts[5] if len(parts) > 5 else "1"
    return board, side, castling, ep, half, full


def board_to_placement(board):
    rows = []
    for r in range(8):
        row, empty = "", 0
        for c in range(8):
            p = board[r * 8 + c]
            if p is None:
                empty += 1
            else:
                if empty:
                    row += str(empty)
                    empty = 0
                row += p
        if empty:
            row += str(empty)
        rows.append(row)
    return "/".join(rows)


def sq_name(i):
    return "abcdefgh"[i % 8] + str(8 - i // 8)


# --------------------------------------------------------------------- utilities

def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def save_json(path, data):
    try:
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
        os.replace(tmp, path)
    except Exception:
        pass


def walk_limited(root, max_depth):
    root = os.path.abspath(root)
    base = root.rstrip(os.sep).count(os.sep)
    for dirpath, dirnames, filenames in os.walk(root):
        depth = dirpath.rstrip(os.sep).count(os.sep) - base
        if depth >= max_depth:
            dirnames[:] = []
        dirnames[:] = [d for d in dirnames if not d.startswith(".") and d not in ("__pycache__", "Proofs")]
        yield dirpath, filenames


def find_provari():
    found = []
    for root in (APP_DIR, PARENT_DIR):
        for dirpath, filenames in walk_limited(root, 4):
            if EXE_NAME in filenames:
                found.append(os.path.join(dirpath, EXE_NAME))
    found = sorted(set(found), reverse=True)  # newest version folder name sorts last -> first
    return found[0] if found else ""


# provari built with AtomicDB support (--outside, --partial), shipped beside the app
BUNDLED_PROVARI = os.path.join(APP_DIR, "provari", EXE_NAME)
_FEATURES = {}


def provari_features(exe):
    """The newer options this provari knows, from its --help: '--outside' (positions declared won
    elsewhere, taken as settled) and '--partial' (partial proofs, stop on request)."""
    try:
        key = (exe, os.path.getmtime(exe))
    except (OSError, TypeError):
        return set()
    if key not in _FEATURES:
        try:
            kw = {"creationflags": 0x08000000} if IS_WIN else {}
            out = subprocess.run([exe, "--help"], capture_output=True, text=True, timeout=15, **kw)
            text = (out.stdout or "") + (out.stderr or "")
        except Exception:
            text = ""
        _FEATURES[key] = {f for f in ("--outside", "--partial") if f in text}
        if "streams its tree" in text or "--graph" in text:
            _FEATURES[key].add("pgn-streams")  # writes a PGN tree as it goes, in little memory
        if "--graph" in text:
            _FEATURES[key].add("graph")  # writes a proof's positions, each once (see GraphProof)
    return _FEATURES[key]


def find_tablebases():
    dirs = []
    for root in (APP_DIR, PARENT_DIR):
        for dirpath, filenames in walk_limited(root, 3):
            if any(f.lower().endswith(".atbw") for f in filenames):
                dirs.append(os.path.abspath(dirpath))
    return TB_SEP.join(sorted(set(dirs)))


def open_in_explorer(path):
    try:
        if IS_WIN:
            os.startfile(path)  # noqa
        elif sys.platform == "darwin":
            subprocess.Popen(["open", path])
        else:
            subprocess.Popen(["xdg-open", path])
    except Exception as e:
        messagebox.showerror(APP_NAME, f"Could not open {path}:\n{e}")


# ------------------------------------------------------------------ process run

class Runner:
    """Runs one provari command at a time; reports lines through a queue."""

    def __init__(self):
        self.q = queue.Queue()
        self.proc = None
        self.stopped = False

    @property
    def busy(self):
        return self.proc is not None

    def start(self, args, tag, stoppable=False):
        """`stoppable`: provari runs with --partial and stops when told to on its input, writing
        its partial proof, rather than being ended at once."""
        self.stopped = False
        kw = {}
        if IS_WIN:
            kw["creationflags"] = 0x08000000  # CREATE_NO_WINDOW: no console pops up
        self.proc = subprocess.Popen(args, stdin=subprocess.PIPE if stoppable else subprocess.DEVNULL,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=APP_DIR, **kw)
        proc = self.proc
        t_out = threading.Thread(target=self._pump, args=(proc.stdout, "out"), daemon=True)
        t_err = threading.Thread(target=self._pump, args=(proc.stderr, "err"), daemon=True)
        t_out.start()
        t_err.start()

        def waiter():
            rc = proc.wait()
            t_out.join(2)
            t_err.join(2)
            self.q.put(("done", tag, rc))

        threading.Thread(target=waiter, daemon=True).start()

    def _pump(self, stream, kind):
        dec = codecs.getincrementaldecoder("utf-8")(errors="replace")
        buf = ""
        while True:
            try:
                chunk = stream.read1(4096)
            except Exception:
                chunk = b""
            if not chunk:
                break
            buf += dec.decode(chunk)
            buf = self._split(buf, kind)
            if buf and STATUS_RE.match(buf):
                self.q.put(("status", kind, buf.strip()))  # show it now; it is re-sent when complete
        buf += dec.decode(b"", final=True)
        if buf.strip():
            self._emit(buf, kind, "\n")

    def _split(self, buf, kind):
        i = 0
        while True:
            j_r, j_n = buf.find("\r", i), buf.find("\n", i)
            cands = [j for j in (j_r, j_n) if j != -1]
            if not cands:
                break
            j = min(cands)
            if buf[j] == "\r":
                if j + 1 >= len(buf):
                    break  # wait to see whether \n follows
                if buf[j + 1] == "\n":
                    self._emit(buf[i:j], kind, "\n")
                    i = j + 2
                else:
                    self._emit(buf[i:j], kind, "\r")
                    i = j + 1
            else:
                self._emit(buf[i:j], kind, "\n")
                i = j + 1
        return buf[i:]

    def _emit(self, text, kind, ending):
        if ending == "\r" or STATUS_RE.match(text):
            if text.strip():
                self.q.put(("status", kind, text.strip()))
        else:
            self.q.put(("line", kind, text))

    def stop(self, grace=0):
        """Stop provari: at once, or, with `grace` seconds and a stoppable run, by asking it to stop
        (it then writes its partial proof) and ending it only if it hasn't within the grace."""
        proc = self.proc
        if proc is None:
            return
        self.stopped = True
        if grace and proc.stdin is not None:
            try:
                proc.stdin.write(b"stop\n")
                proc.stdin.flush()

                def later():
                    try:
                        proc.wait(grace)
                    except Exception:
                        try:
                            proc.terminate()
                        except Exception:
                            pass
                threading.Thread(target=later, daemon=True).start()
                return
            except Exception:
                pass
        try:
            proc.terminate()
        except Exception:
            pass




# ----------------------------------------------------------------- hardware info

class SysInfo:
    """CPU and memory facts and live usage, without extra packages."""

    def __init__(self):
        self.logical = os.cpu_count() or 1
        self.physical = self._physical_cores() or self.logical
        self.cpu_name = self._cpu_name()
        self._prev_times = None
        self.cpu_busy = None  # smoothed fraction 0..1
        self.sample()

    # --- static facts
    def _physical_cores(self):
        try:
            if IS_WIN:
                import ctypes
                from ctypes import wintypes
                k32 = ctypes.WinDLL("kernel32", use_last_error=True)
                length = wintypes.DWORD(0)
                k32.GetLogicalProcessorInformationEx(0, None, ctypes.byref(length))  # 0 = RelationProcessorCore
                if not length.value:
                    return None
                buf = ctypes.create_string_buffer(length.value)
                if not k32.GetLogicalProcessorInformationEx(0, buf, ctypes.byref(length)):
                    return None
                raw, off, cores = buf.raw, 0, 0
                while off + 8 <= length.value:
                    size = int.from_bytes(raw[off + 4:off + 8], "little")
                    if size <= 0:
                        break
                    cores += 1
                    off += size
                return cores or None
            cores = set()
            phys = core = None
            with open("/proc/cpuinfo") as f:
                for line in f:
                    if line.startswith("physical id"):
                        phys = line.split(":")[1].strip()
                    elif line.startswith("core id"):
                        core = line.split(":")[1].strip()
                    elif not line.strip():
                        if core is not None:
                            cores.add((phys, core))
                        phys = core = None
            return len(cores) or None
        except Exception:
            return None

    def _cpu_name(self):
        try:
            if IS_WIN:
                import winreg
                key = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"HARDWARE\DESCRIPTION\System\CentralProcessor\0")
                return " ".join(str(winreg.QueryValueEx(key, "ProcessorNameString")[0]).split())
            with open("/proc/cpuinfo") as f:
                for line in f:
                    if line.startswith("model name"):
                        return " ".join(line.split(":", 1)[1].split())
        except Exception:
            pass
        return "CPU"

    # --- live usage
    def memory(self):
        """(total_mb, available_mb) or (None, None)."""
        try:
            if IS_WIN:
                import ctypes
                from ctypes import wintypes

                class MEMORYSTATUSEX(ctypes.Structure):
                    _fields_ = [("dwLength", wintypes.DWORD), ("dwMemoryLoad", wintypes.DWORD),
                                ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                                ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                                ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                                ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]
                st = MEMORYSTATUSEX()
                st.dwLength = ctypes.sizeof(MEMORYSTATUSEX)
                if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st)):
                    return st.ullTotalPhys / 2**20, st.ullAvailPhys / 2**20
                return None, None
            info = {}
            with open("/proc/meminfo") as f:
                for line in f:
                    k, v = line.split(":", 1)
                    info[k] = int(v.split()[0]) / 1024
            return info.get("MemTotal"), info.get("MemAvailable", info.get("MemFree"))
        except Exception:
            return None, None

    def _cpu_times(self):
        """(idle, total) cumulative ticks."""
        if IS_WIN:
            import ctypes
            from ctypes import wintypes
            idle, kern, user = wintypes.FILETIME(), wintypes.FILETIME(), wintypes.FILETIME()
            if not ctypes.windll.kernel32.GetSystemTimes(ctypes.byref(idle), ctypes.byref(kern), ctypes.byref(user)):
                return None

            def v(ft):
                return (ft.dwHighDateTime << 32) | ft.dwLowDateTime
            return v(idle), v(kern) + v(user)  # kernel time includes idle time
        with open("/proc/stat") as f:
            parts = [int(x) for x in f.readline().split()[1:]]
        idle = parts[3] + (parts[4] if len(parts) > 4 else 0)
        return idle, sum(parts[:8])

    def sample(self):
        """Update self.cpu_busy from the time since the last sample."""
        try:
            t = self._cpu_times()
        except Exception:
            t = None
        if t and self._prev_times:
            d_idle, d_total = t[0] - self._prev_times[0], t[1] - self._prev_times[1]
            if d_total > 0:
                busy = min(1.0, max(0.0, 1.0 - d_idle / d_total))
                self.cpu_busy = busy if self.cpu_busy is None else 0.5 * self.cpu_busy + 0.5 * busy
                self.cpu_now = busy
        self._prev_times = t
        return self.cpu_busy

    # --- advice
    def recommend(self, seconds, busy=None):
        """Recommended (threads, memory_mb, explanation) for a search of `seconds` (None = no limit)."""
        busy = self.cpu_busy if busy is None else busy
        busy = 0.0 if busy is None else busy
        cores = self.physical
        # One thread per physical core (hyper-threads add little to this kind of search),
        # leaving one core free on machines with 4+ cores so Windows stays responsive.
        cap = cores - 1 if cores >= 4 else cores
        free_cpus = self.logical * (1.0 - busy)
        threads = max(1, min(cap, int(free_cpus + 0.25)))
        why_threads = (f"{threads} thread{'s' if threads != 1 else ''}: one per physical core"
                       + (", leaving one core for Windows" if cores >= 4 else ""))
        if threads < cap:
            why_threads += f" - fewer than usual because other programs are using about {busy:.0%} of the CPU"
        why_threads += "."

        total, avail = self.memory()
        # provari's own default is ~192 MB for 10 s and ~1.5 GB for 60 s per thread (about 25 MB/s).
        unlimited = seconds is None
        need = float("inf") if unlimited else max(256.0, 25.6 * float(seconds)) * threads * 1.25
        if total and avail and unlimited:
            reserve = max(1536.0, 0.12 * total)
            mem = cap_mb = max(256.0, min(avail - reserve, 0.5 * total))
            why_mem = (f"{_gb(avail)} of {_gb(total)} RAM is free. With no time limit the search keeps going "
                       f"until its memory is full, so it gets as much as can be spared without slowing the PC "
                       f"down: {_gb(cap_mb)}. Close other programs first to give it more room.")
        elif total and avail:
            reserve = max(1536.0, 0.12 * total)        # keep room for Windows and your other programs
            cap_mb = max(256.0, min(avail - reserve, 0.5 * total))
            mem = min(need, cap_mb)
            why_mem = (f"{_gb(avail)} of {_gb(total)} RAM is free. A {seconds:g} s search on {threads} "
                       f"thread{'s' if threads != 1 else ''} can fill about {_gb(need)}")
            if mem < need:
                why_mem += (f"; {_gb(cap_mb)} is as much as can be spared without slowing the PC down. "
                            "If a search stops because its memory is full, close other programs or "
                            "shorten the time.")
            else:
                why_mem += ", which fits comfortably."
        else:
            mem = 4096 if unlimited else need
            why_mem = "Could not read the memory size; using provari's usual amount for this time."
        mem = max(256, int(mem // 256) * 256)
        return threads, mem, why_threads + "\n" + why_mem


def fmt_duration(sec):
    sec = int(sec + 0.5)
    h, rem = divmod(sec, 3600)
    m, s_ = divmod(rem, 60)
    return f"{h}:{m:02d}:{s_:02d}" if h else (f"{m}:{s_:02d}" if m else f"{sec} s")


def keep_awake(on):
    """Stop Windows from sleeping while a search runs (the screen may still turn off)."""
    if not IS_WIN:
        return
    try:
        import ctypes
        ES_CONTINUOUS, ES_SYSTEM_REQUIRED = 0x80000000, 0x00000001
        ctypes.windll.kernel32.SetThreadExecutionState(ES_CONTINUOUS | (ES_SYSTEM_REQUIRED if on else 0))
    except Exception:
        pass


def _gb(mb):
    return f"{mb / 1024:.1f} GB" if mb >= 1024 else f"{mb:.0f} MB"


# ------------------------------------------------------------------------ board

def _hex(rgb):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(round(c)))) for c in rgb)


def _rgb(hx):
    hx = hx.lstrip("#")
    return tuple(int(hx[i:i + 2], 16) for i in (0, 2, 4))


def blend(base, over, alpha):
    """Colour of `over` (rgb tuple or hex) painted with `alpha` on top of `base`."""
    b = _rgb(base) if isinstance(base, str) else base
    o = _rgb(over) if isinstance(over, str) else over
    return _hex(tuple(b[i] * (1 - alpha) + o[i] * alpha for i in range(3)))


def to_chess_sq(i):
    """Editor index (0 = a8) -> python-chess square (0 = a1)."""
    r, c = divmod(i, 8)
    return (7 - r) * 8 + c


def from_chess_sq(s):
    return (7 - s // 8) * 8 + s % 8


class PieceImages:
    """Piece pictures: pieces/<size>.png holds the 12 pieces (KQRBNPkqrbnp) side by side."""

    ORDER = "KQRBNPkqrbnp"

    def __init__(self):
        try:
            self.sizes = sorted(int(f[:-4]) for f in os.listdir(PIECES_DIR)
                                if f.endswith(".png") and f[:-4].isdigit())
        except OSError:
            self.sizes = []
        self.cache = {}

    def get(self, size):
        if not self.sizes:
            return None
        fit = [s for s in self.sizes if s <= size]
        s = fit[-1] if fit else self.sizes[0]
        if s not in self.cache:
            try:
                sheet = tk.PhotoImage(file=os.path.join(PIECES_DIR, f"{s}.png"))
                imgs = {}
                for k, p in enumerate(self.ORDER):
                    img = tk.PhotoImage(width=s, height=s)
                    img.tk.call(img, "copy", sheet, "-from", k * s, 0, (k + 1) * s, s)
                    imgs[p] = img
            except Exception:
                return None
            self.cache[s] = imgs
        return self.cache[s]


class Node:
    """A position in a move tree: the move that led here, and the moves played from here
    (children[0] is the main line, the rest are variations)."""

    __slots__ = ("move", "san", "parent", "children", "fen", "turn_before", "number", "comment", "value")

    def __init__(self, move=None, parent=None, san="", fen="", turn_before=True, number=1):
        self.move, self.parent, self.san, self.fen = move, parent, san, fen
        self.turn_before, self.number = turn_before, number  # who played the move, and its move number
        self.children = []
        self.comment = ""
        self.value = None

    def path(self):
        out, n = [], self
        while n.parent is not None:
            out.append(n)
            n = n.parent
        return out[::-1]

    def depth(self):
        d, n = 0, self
        while n.parent is not None:
            d, n = d + 1, n.parent
        return d


class GameModel:
    """The moves played on the board, as a tree: playing a different move from an earlier
    position adds a variation instead of overwriting anything."""

    def __init__(self, fen=START_FEN):
        self.reset(fen)

    def reset(self, fen):
        b = chess.variant.AtomicBoard(fen)  # raises ValueError if unreadable
        self.root = Node(fen=b.fen())
        self.root_fen = self.root.fen
        self.current = self.root

    @property
    def empty(self):
        return not self.root.children

    def board(self, node=None):
        return chess.variant.AtomicBoard((node or self.current).fen)

    def child(self, node, move):
        for c in node.children:
            if c.move == move:
                return c
        return None

    def add(self, node, move):
        """The child of `node` reached by `move`, created (as a new variation) if needed."""
        c = self.child(node, move)
        if c is None:
            b = chess.variant.AtomicBoard(node.fen)
            san, turn, number = b.san(move), b.turn, b.fullmove_number
            b.push(move)
            c = Node(move, node, san, b.fen(), turn, number)
            node.children.append(c)
        return c

    def play(self, move):
        self.current = self.add(self.current, move)

    def back(self):
        if self.current.parent is not None:
            self.current = self.current.parent

    def forward(self):
        if self.current.children:
            self.current = self.current.children[0]

    def to_start(self):
        self.current = self.root

    def to_end(self):
        while self.current.children:
            self.current = self.current.children[0]

    def sibling(self, d):
        """Switch to the previous / next variation at this move."""
        p = self.current.parent
        if p is not None and len(p.children) > 1:
            i = p.children.index(self.current)
            self.current = p.children[(i + d) % len(p.children)]

    def delete(self, node):
        """Remove `node` and everything after it."""
        if node.parent is None:
            return
        cur = self.current
        while cur is not None and cur is not node:
            cur = cur.parent
        if cur is node:  # the current position goes with it: step back to where the variation starts
            self.current = node.parent
        node.parent.children.remove(node)

    def promote(self, node):
        """Make `node`'s line the main line, all the way back to the start."""
        while node.parent is not None:
            p = node.parent
            p.children.remove(node)
            p.children.insert(0, node)
            node = p

    def add_line(self, node, moves):
        for m in moves:
            node = self.add(node, m)
        return node

    # saving and loading
    def to_json(self):
        def enc(n):
            return [n.move.uci(), [enc(c) for c in n.children]] if n.move else [None, [enc(c) for c in n.children]]
        path = [n.parent.children.index(n) for n in self.current.path()]
        return {"fen": self.root_fen, "tree": enc(self.root)[1], "current": path}

    @classmethod
    def from_json(cls, d):
        g = cls(d.get("fen") or START_FEN)
        stack = [(g.root, d.get("tree") or [])]
        while stack:
            node, kids = stack.pop()
            for uci, sub in kids:
                c = g.add(node, chess.Move.from_uci(uci))
                stack.append((c, sub))
        n = g.root
        for i in d.get("current") or []:
            if i < len(n.children):
                n = n.children[i]
        g.current = n
        return g


def proof_note(comment):
    """What provari's PGN comment says about a line, beyond 'mate in N': 'outside' where an outside
    verdict (AtomicDB) settles it, 'open' where a partial proof leaves it open, else None."""
    c = comment or ""
    if "outside verdict" in c:
        return "outside"
    if re.search(r"\bopen\b", c):
        return "open"
    return None


class LazyNode:
    """A position in a proof read lazily from provari's PGN export: its moves, board and
    'mate in N' are only worked out when the explorer looks at it."""

    __slots__ = ("tree", "parent", "san", "cont", "comment", "turn_before", "number",
                 "_children", "_move", "_fen", "_value", "_open")

    def __init__(self, tree, parent, san, cont, comment, turn_before, number, fen=None):
        self.tree, self.parent, self.san, self.cont, self.comment = tree, parent, san, cont, comment
        self.turn_before, self.number = turn_before, number
        self._children = self._move = self._value = self._open = None
        self._fen = fen

    def _resolve(self):
        b = chess.variant.AtomicBoard(self.parent.fen)
        self._move = b.parse_san(self.san)
        b.push(self._move)
        self._fen = b.fen()

    @property
    def move(self):
        if self.parent is not None and self._move is None:
            self._resolve()
        return self._move

    @property
    def fen(self):
        if self._fen is None:
            self._resolve()
        return self._fen

    @property
    def children(self):
        if self._children is None:
            # the side to move here and the move number, without setting up a board
            turn = not self.turn_before
            number = self.number + (1 if self.parent is not None and self.turn_before == chess.BLACK else 0)
            self._children = [LazyNode(self.tree, self, san, cont, comment, turn, number)
                              for san, comment, cont in self.tree.read_moves(self.cont)]
        return self._children

    @property
    def value(self):
        """The attacker's moves still to come along the longest line from here."""
        if self._value is None:
            m = re.search(r"mate in (\d+)", self.comment or "")
            if m:
                self._value = int(m.group(1))
            else:
                att = self.tree.attacker
                self._value = max(((1 if c.turn_before == att else 0) + c.value for c in self.children), default=0)
        return self._value

    @property
    def open(self):
        """Whether a line below ends open (a partial proof's): the value is then a lower bound."""
        if self._open is None:
            note = proof_note(self.comment)
            if note == "open":
                self._open = True
            elif note == "outside" or "mate in" in (self.comment or "") or not self.tree.partial:
                self._open = False
            else:
                self._open = any(c.open for c in self.children)
        return self._open

    def path(self):
        out, n = [], self
        while n.parent is not None:
            out.append(n)
            n = n.parent
        return out[::-1]


class LazyProof:
    """provari's PGN export of a proof, opened without reading it all: one pass finds where every
    bracketed variation ends, and moves are read from the file only for positions you visit."""

    TOKEN = re.compile(rb"\s*(\{[^}]*\}|\(|\)|\$\d+|\d+\.+|[^\s(){}]+)")

    def __init__(self, pgn_path, proof_path, progress=None):
        import mmap
        from array import array
        from bisect import bisect_left
        self._bisect = bisect_left
        self.path = proof_path
        self.partial = "-partial" in os.path.basename(proof_path or "")
        self._file = open(pgn_path, "rb")
        self.mm = mmap.mmap(self._file.fileno(), 0, access=mmap.ACCESS_READ)
        head = self.mm[:8192].decode("utf-8", "replace")
        m = re.search(r'\[FEN "([^"]+)"\]', head)
        self.fen = chess.variant.AtomicBoard(m.group(1) if m else START_FEN).fen()
        first = chess.variant.AtomicBoard(self.fen)
        m = re.search(r"after which (White|Black) wins at once", head)
        self.attacker = (m.group(1) == "White") if m else first.turn
        # the move text starts after the last header line
        start = 0
        for hm in re.finditer(rb"^\[[^\]\n]*\]\s*$", self.mm[:8192], re.M):
            start = hm.end()
        # where each "(" closes: openings in file order, and the matching ")" for each
        idx_path = pgn_path + ".idx"
        self.opens, self.closes = array("q"), array("q")
        if os.path.isfile(idx_path) and os.path.getmtime(idx_path) >= os.path.getmtime(pgn_path):
            with open(idx_path, "rb") as f:
                n = int.from_bytes(f.read(8), "little")
                self.opens.fromfile(f, n)
                self.closes.fromfile(f, n)
        else:
            # provari's comments ("mate in N", the intro) never contain brackets, so a plain scan is enough
            stack, opens, closes, mm = [], self.opens, self.closes, self.mm
            total = len(mm) or 1
            o, c, k = mm.find(b"(", start), mm.find(b")", start), 0
            while c != -1:
                if o != -1 and o < c:
                    stack.append(len(opens))
                    opens.append(o)
                    closes.append(-1)
                    o = mm.find(b"(", o + 1)
                else:
                    if stack:
                        closes[stack.pop()] = c
                    c = mm.find(b")", c + 1)
                k += 1
                if progress and k % 400000 == 0:
                    progress(c / total)
            try:
                with open(idx_path, "wb") as f:
                    f.write(len(opens).to_bytes(8, "little"))
                    opens.tofile(f)
                    closes.tofile(f)
            except OSError:
                pass
        self.root = LazyNode(self, None, "", start, "", not first.turn, first.fullmove_number, fen=self.fen)

    def close(self):
        try:
            self.mm.close()
            self._file.close()
        except Exception:
            pass

    @property
    def length(self):
        return self.root.value

    def _token(self, pos):
        m = self.TOKEN.match(self.mm, pos)
        if not m:
            return None, len(self.mm), len(self.mm)
        return m.group(1).decode("utf-8", "replace"), m.start(1), m.end()

    def _skip_group(self, open_pos):
        i = self._bisect(self.opens, open_pos)
        return self.closes[i] + 1

    def read_moves(self, pos):
        """[(san, comment, continuation)] for the move at `pos` and the alternatives bracketed after it."""
        while True:
            tok, s, e = self._token(pos)
            if tok is None or tok in (")", "1-0", "0-1", "1/2-1/2", "*"):
                return []
            if tok.startswith("{") or tok.startswith("$") or re.fullmatch(r"\d+\.+", tok):
                pos = e
                continue
            if tok == "(":  # not expected here; skip it
                pos = self._skip_group(s)
                continue
            break
        san = re.sub(r"^\d+\.+", "", tok)
        comment, sibs, p = "", [], e
        while True:
            tok, s, e = self._token(p)
            if tok is None:
                break
            if tok.startswith("{"):
                comment = (comment + " " + tok[1:-1].strip()).strip()
                p = e
            elif tok.startswith("$"):
                p = e
            elif tok == "(":
                sibs.extend(self.read_moves(e))
                p = self._skip_group(s)
            else:
                break
        return [(san, comment, p)] + sibs


class GraphNode:
    """A position of a proof read from provari's position graph (`provari line --graph`), reached
    along one line: the same face as LazyNode's, but every position is stored once in the file,
    however many lines reach it."""

    __slots__ = ("tree", "parent", "id", "san", "uci", "turn_before", "number", "_children", "_move", "_fen")

    def __init__(self, tree, parent, id, san, uci, turn_before, number):
        self.tree, self.parent, self.id, self.san, self.uci = tree, parent, id, san, uci
        self.turn_before, self.number = turn_before, number
        self._children = self._move = None
        self._fen = tree.fen_of(id)

    @property
    def move(self):
        if self._move is None and self.uci:
            self._move = chess.Move.from_uci(self.uci)
        return self._move

    @property
    def fen(self):
        return self._fen

    @property
    def comment(self):
        return self.tree.row(self.id)[1]

    @property
    def children(self):
        if self._children is None:
            turn = not self.turn_before
            number = self.number + (1 if self.parent is not None and self.turn_before == chess.BLACK else 0)
            self._children = [GraphNode(self.tree, self, c, san, uci, turn, number)
                              for san, uci, c in self.tree.row(self.id)[2]]
        return self._children

    @property
    def value(self):
        return self.tree.value_of(self.id)

    @property
    def open(self):
        return self.tree.open_of(self.id)

    def path(self):
        out, n = [], self
        while n.parent is not None:
            out.append(n)
            n = n.parent
        return out[::-1]


class GraphProof:
    """provari's position graph of a proof (`provari line --graph`): each position once, with
    its FEN, comment and moves, one JSON line each. Lines are read from the file as positions are
    visited; only where each line starts is kept in memory. Replaces the PGN tree, which repeats
    everything below a position for every line that transposes into it and can run to many
    gigabytes (with an index to match) for a proof of a few hundred kilobytes."""

    def __init__(self, graph_path, proof_path, progress=None):
        import mmap
        from array import array
        self.path = proof_path
        self.partial = "-partial" in os.path.basename(proof_path or "")
        self._file = open(graph_path, "rb")
        self.mm = mm = mmap.mmap(self._file.fileno(), 0, access=mmap.ACCESS_READ)
        end = mm.find(b"\n")
        head = json.loads(mm[:end])
        if head.get("graph") != 1:
            raise ValueError("not a proof graph provari wrote")
        first = chess.variant.AtomicBoard(head["fen"])
        self.fen = first.fen()
        self.attacker = head.get("attacker") == "white"
        starts, pos, total, k = array("q"), end + 1, len(mm) or 1, 0
        while pos < len(mm) and mm[pos:pos + 1] == b"[":
            starts.append(pos)
            pos = mm.find(b"\n", pos) + 1
            if pos == 0:
                raise ValueError("the proof graph is cut short")
            k += 1
            if progress and k % 200000 == 0:
                progress(pos / total)
        tail = json.loads(mm[pos:mm.find(b"\n", pos)] or b"{}")
        if tail.get("positions") != len(starts):
            raise ValueError("the proof graph is cut short")
        self.starts = starts
        self.index_bytes = len(starts) * starts.itemsize
        self._values = array("i", [-1]) * len(starts)   # each position's value, once worked out
        self._opens = bytearray(len(starts))             # 0 not yet known, 1 closed, 2 open
        self._last = (-1, None)
        self.root = GraphNode(self, None, 0, "", "", not first.turn, first.fullmove_number)

    def close(self):
        try:
            self.mm.close()
            self._file.close()
        except Exception:
            pass

    def row(self, i):
        """Position i's [fen, comment, [[san, uci, position], ...]]."""
        if self._last[0] == i:
            return self._last[1]
        s = self.starts[i]
        row = json.loads(self.mm[s:self.mm.find(b"\n", s)])
        self._last = (i, row)
        return row

    def fen_of(self, i):
        return self.row(i)[0]

    @property
    def length(self):
        return self.value_of(0)

    def value_of(self, i):
        """The attacker's moves still to come along the longest line from position i (its 'mate
        in N', or worked out from below)."""
        if self._values[i] >= 0:
            return self._values[i]
        stack = [i]
        while stack:
            j = stack[-1]
            if self._values[j] >= 0:
                stack.pop()
                continue
            fen, comment, moves = self.row(j)
            m = re.search(r"mate in (\d+)", comment)
            if m:
                self._values[j] = int(m.group(1))
                stack.pop()
                continue
            todo = [c for _, _, c in moves if self._values[c] < 0]
            if todo:
                stack.extend(todo)
                continue
            add = 1 if (fen.split()[1] == "w") == self.attacker else 0
            self._values[j] = max((add + self._values[c] for _, _, c in moves), default=0)
            stack.pop()
        return self._values[i]

    def open_of(self, i):
        """Whether a line below position i ends open (a partial proof's)."""
        if self._opens[i]:
            return self._opens[i] == 2
        stack = [i]
        while stack:
            j = stack[-1]
            if self._opens[j]:
                stack.pop()
                continue
            _, comment, moves = self.row(j)
            note = proof_note(comment)
            if note == "open":
                self._opens[j] = 2
            elif note == "outside" or "mate in" in comment or not self.partial:
                self._opens[j] = 1
            else:
                todo = [c for _, _, c in moves if not self._opens[c]]
                if todo:
                    stack.extend(todo)
                    continue
                self._opens[j] = 2 if any(self._opens[c] == 2 for _, _, c in moves) else 1
            stack.pop()
        return self._opens[i] == 2


def open_proof(export_path, proof_path, progress=None):
    """A proof's export, opened for exploring or sharing: a position graph, or an older PGN tree."""
    if export_path.endswith(".graph"):
        return GraphProof(export_path, proof_path, progress)
    return LazyProof(export_path, proof_path, progress)


class BoardView(ttk.Frame):
    """The board. 'play' mode allows only legal Atomic moves; 'edit' mode moves anything anywhere."""

    def __init__(self, master, sq, pieces, on_move, on_edit_change):
        super().__init__(master)
        self.sq = sq
        self.on_move = on_move
        self.on_edit_change = on_edit_change
        self.mode = "play"
        self.flipped = False
        self.theme = BOARD_THEMES["Solved"]
        self.bg = "#0f1113"
        self.images = pieces.get(int(sq * 0.92))
        # play mode state
        self.cboard = chess.variant.AtomicBoard()
        self.last_move = None
        self.interactive = True
        self.allowed = None
        # edit mode state
        self.edit_board = [None] * 64
        self.tool = tk.StringVar(value="move")
        # shared
        self.selected = None      # editor index
        self.drag_from = None
        self._dragging = False
        self.promo = None         # (from_idx, to_idx, [moves])

        self.canvas = tk.Canvas(self, width=sq * 8, height=sq * 8, highlightthickness=0, bd=0, cursor="hand2")
        self.canvas.pack()
        self.canvas.bind("<ButtonPress-1>", self._press)
        self.canvas.bind("<B1-Motion>", self._motion)
        self.canvas.bind("<ButtonRelease-1>", self._release)
        self.canvas.bind("<Button-3>", self._right_click)
        self.canvas.bind("<Button-2>", self._right_click)

    # ---- appearance
    def set_colors(self, name, bg):
        self.theme = BOARD_THEMES.get(name, BOARD_THEMES["Solved"])
        self.bg = bg
        self.canvas.configure(bg=bg)
        self.redraw()

    def flip(self):
        self.flipped = not self.flipped
        self.redraw()

    # ---- mode / content
    def set_mode(self, mode):
        self.mode = mode
        self.selected = None
        self.promo = None
        self.redraw()

    def show_position(self, board, last_move):
        self.cboard = board
        self.last_move = last_move
        self.selected = None
        self.promo = None
        self.redraw()

    def set_board(self, board):  # editor
        self.edit_board = list(board)
        self.selected = None
        self.redraw()

    # ---- geometry
    def _xy_to_sq(self, x, y):
        if x < 0 or y < 0:
            return None
        c, r = int(x // self.sq), int(y // self.sq)
        if not (0 <= c < 8 and 0 <= r < 8):
            return None
        if self.flipped:
            r, c = 7 - r, 7 - c
        return r * 8 + c

    def _sq_to_xy(self, i):
        r, c = divmod(i, 8)
        if self.flipped:
            r, c = 7 - r, 7 - c
        return c * self.sq, r * self.sq

    def piece_at(self, i):
        if self.mode == "edit":
            return self.edit_board[i]
        p = self.cboard.piece_at(to_chess_sq(i))
        return p.symbol() if p else None

    def _targets(self, i):
        """Legal moves of the piece on editor square i (play mode)."""
        frm = to_chess_sq(i)
        moves = [m for m in self.cboard.legal_moves if m.from_square == frm]
        if self.allowed is not None:  # proof explorer: the attacker may only play the proof's move
            moves = [m for m in moves if m in self.allowed]
        return moves

    # ---- drawing
    def redraw(self):
        cv, sq = self.canvas, self.sq
        light, dark = self.theme
        cv.delete("all")
        targets = {}
        if self.mode == "play" and self.selected is not None:
            for m in self._targets(self.selected):
                targets[from_chess_sq(m.to_square)] = m
        last = set()
        if self.mode == "play" and self.last_move is not None:
            last = {from_chess_sq(self.last_move.from_square), from_chess_sq(self.last_move.to_square)}
        check_sq = None
        if self.mode == "play" and self.cboard.is_check():
            k = self.cboard.king(self.cboard.turn)
            if k is not None:
                check_sq = from_chess_sq(k)
        coord_font = (UI_FONT, max(7, sq // 6), "bold")
        for i in range(64):
            x, y = self._sq_to_xy(i)
            r, c = divmod(i, 8)
            is_light = (r + c) % 2 == 0
            base = light if is_light else dark
            fill = base
            if i in last:
                fill = blend(base, (236, 202, 79), 0.40)
            if i == self.selected:
                fill = blend(base, (155, 199, 0), 0.42)
            if i == check_sq:
                fill = blend(base, (230, 40, 30), 0.55)
            cv.create_rectangle(x, y, x + sq, y + sq, fill=fill, outline="")
            ink = blend(dark if is_light else light, base, 0.15)
            if y == 7 * sq:
                cv.create_text(x + sq - 3, y + sq - 2, text="abcdefgh"[c], anchor="se", font=coord_font, fill=ink)
            if x == 0:
                cv.create_text(x + 3, y + 2, text=str(8 - r), anchor="nw", font=coord_font, fill=ink)
            p = self.piece_at(i)
            if p and not (self._dragging and i == self.drag_from):
                self._draw_piece(x + sq / 2, y + sq / 2, p)
            if i in targets:
                dot = blend(fill, (0, 0, 0), 0.28)
                if p:  # capture: ring
                    w = max(3, sq // 12)
                    cv.create_oval(x + w / 2 + 1, y + w / 2 + 1, x + sq - w / 2 - 1, y + sq - w / 2 - 1,
                                   outline=dot, width=w)
                else:
                    rr = sq * 0.15
                    cv.create_oval(x + sq / 2 - rr, y + sq / 2 - rr, x + sq / 2 + rr, y + sq / 2 + rr,
                                   fill=dot, outline="")
        self._round_corners()
        if self.promo:
            self._draw_promo()

    def _round_corners(self):
        """Mask the board's corners with the background colour so it looks rounded."""
        cv, n = self.canvas, self.sq * 8
        rad = max(6, int(self.sq * 0.16))
        steps = 8
        for cx, cy, sx, sy in ((0, 0, 1, 1), (n, 0, -1, 1), (0, n, 1, -1), (n, n, -1, -1)):
            pts = [cx, cy]
            for k in range(steps + 1):
                a = math.pi / 2 * k / steps
                pts += [cx + sx * (rad - rad * math.cos(a)), cy + sy * (rad - rad * math.sin(a))]
            cv.create_polygon(*pts, fill=self.bg, outline=self.bg)

    def _draw_piece(self, cx, cy, p, tag=None):
        tags = (tag,) if tag else ()
        if self.images:
            return self.canvas.create_image(cx, cy, image=self.images[p], tags=tags)
        f = (PIECE_FONT, int(self.sq * 0.62))
        low = p.lower()
        if p.isupper():
            self.canvas.create_text(cx, cy, text=FILLED[low], font=f, fill="#ffffff", tags=tags)
            return self.canvas.create_text(cx, cy, text=OUTLINE[low], font=f, fill="#000000", tags=tags)
        return self.canvas.create_text(cx, cy, text=FILLED[low], font=f, fill="#000000", tags=tags)

    def _promo_squares(self):
        frm, to, moves = self.promo
        x, y = self._sq_to_xy(to)
        step = self.sq if y == 0 else -self.sq
        return [(x, y + k * step, m) for k, m in enumerate(moves)]

    def _draw_promo(self):
        cv, sq = self.canvas, self.sq
        cv.create_rectangle(0, 0, sq * 8, sq * 8, fill="#000000", stipple="gray50", outline="")
        white = self.cboard.turn == chess.WHITE
        for x, y, m in self._promo_squares():
            cv.create_oval(x + 2, y + 2, x + sq - 2, y + sq - 2, fill="#e8e6e3", outline="#b0aaa4")
            sym = chess.piece_symbol(m.promotion)
            self._draw_piece(x + sq / 2, y + sq / 2, sym.upper() if white else sym)

    # ---- mouse
    def _press(self, e):
        i = self._xy_to_sq(e.x, e.y)
        if self.mode == "edit":
            return self._edit_press(i)
        if self.promo:
            for x, y, m in self._promo_squares():
                if x <= e.x < x + self.sq and y <= e.y < y + self.sq:
                    self.promo = None
                    self.selected = None
                    self.on_move(m)
                    return
            self.promo = None
            self.selected = None
            self.redraw()
            return
        if i is None or not self.interactive:
            return
        if self.selected is not None and i != self.selected and self._try_move(self.selected, i):
            return
        p = self.cboard.piece_at(to_chess_sq(i))
        if p and p.color == self.cboard.turn and self._targets(i):
            self.selected = i
            self.drag_from = i
            self._dragging = False
        else:
            self.selected = None
        self.redraw()

    def _try_move(self, a, b):
        cands = [m for m in self._targets(a) if m.to_square == to_chess_sq(b)]
        if not cands:
            return False
        if len(cands) > 1 or cands[0].promotion:
            order = [chess.QUEEN, chess.KNIGHT, chess.ROOK, chess.BISHOP]
            cands.sort(key=lambda m: order.index(m.promotion) if m.promotion in order else 9)
            self.promo = (a, b, cands)
            self.redraw()
            return True
        self.selected = None
        self.on_move(cands[0])
        return True

    def _motion(self, e):
        if self.drag_from is None:
            return
        if self.mode == "edit" and self.tool.get() != "move":
            return
        if not self._dragging:
            self._dragging = True
            self.redraw()
            self._draw_piece(e.x, e.y, self.piece_at(self.drag_from), tag="drag")
        else:
            self.canvas.coords("drag", e.x, e.y)
            self.canvas.tag_raise("drag")

    def _release(self, e):
        if self.drag_from is None:
            return
        i = self._xy_to_sq(e.x, e.y)
        src, dragging = self.drag_from, self._dragging
        self.drag_from = None
        self._dragging = False
        if self.mode == "edit":
            return self._edit_release(src, i, dragging)
        if dragging and i is not None and i != src and self._try_move(src, i):
            return
        if dragging and i != src:
            self.selected = None
        self.redraw()

    def _right_click(self, e):
        i = self._xy_to_sq(e.x, e.y)
        if self.mode == "edit" and i is not None:
            self.selected = None
            self.set_square(i, None)
        elif self.mode == "play":
            self.selected = None
            self.promo = None
            self.redraw()

    # ---- editor
    def _edit_press(self, i):
        if i is None:
            return
        tool = self.tool.get()
        if tool == "erase":
            self.set_square(i, None)
            return
        if tool != "move":
            self.set_square(i, None if self.edit_board[i] == tool else tool)
            return
        if self.selected is not None and i != self.selected:
            self._edit_move(self.selected, i)
            return
        if self.edit_board[i]:
            self.selected = i
            self.drag_from = i
            self._dragging = False
        else:
            self.selected = None
        self.redraw()

    def _edit_release(self, src, i, dragging):
        if dragging:
            if i is None:  # dragged off the board: remove the piece
                self.selected = None
                self.set_square(src, None)
                return
            if i != src:
                self._edit_move(src, i)
                return
        self.redraw()

    def _edit_move(self, a, b):
        self.edit_board[b] = self.edit_board[a]
        self.edit_board[a] = None
        self.selected = None
        self.redraw()
        self.on_edit_change()

    def set_square(self, i, p):
        self.edit_board[i] = p
        self.redraw()
        self.on_edit_change()


class Tooltip:
    palette = None

    def __init__(self, widget, text):
        self.widget, self.text, self.tip = widget, text, None
        widget.bind("<Enter>", self.show, add="+")
        widget.bind("<Leave>", self.hide, add="+")
        widget.bind("<ButtonPress>", self.hide, add="+")

    def show(self, _e=None):
        text = self.text() if callable(self.text) else self.text
        if self.tip or not text:
            return
        x = self.widget.winfo_rootx() + 10
        y = self.widget.winfo_rooty() + self.widget.winfo_height() + 4
        self.tip = tk.Toplevel(self.widget)
        self.tip.wm_overrideredirect(True)
        self.tip.wm_geometry(f"+{x}+{y}")
        p = Tooltip.palette or PALETTES["dark"]
        tk.Label(self.tip, text=text, background=p["panel"], foreground=p["fg"], relief="solid",
                 borderwidth=1, font=(UI_FONT, 9), padx=8, pady=5, justify="left", wraplength=420).pack()

    def hide(self, _e=None):
        if self.tip:
            self.tip.destroy()
            self.tip = None


# ------------------------------------------------------------------- AtomicDB

ATOMICDB_URL = "https://belzedar.duckdns.org"
SHARES_DIR = os.path.join(APP_DIR, "shares")
CAMPAIGNS_DIR = os.path.join(APP_DIR, "campaigns")


_PIECES = {"stamp": None, "won": {}}


def piece_proof_for(fen):
    """Where a Solve in pieces run proved this position itself: (its proof, mate in N), or None.
    A run's proof of a position above passes its won pieces to provari as positions declared won
    (as AtomicDB's verdicts are), so those lines end there."""
    try:
        names = sorted(f for f in os.listdir(CAMPAIGNS_DIR) if f.endswith(".json"))
        stamp = tuple((f, os.path.getmtime(os.path.join(CAMPAIGNS_DIR, f))) for f in names)
    except OSError:
        return None
    if stamp != _PIECES["stamp"]:
        won = {}
        for f in names:
            for k, piece in ((load_json(os.path.join(CAMPAIGNS_DIR, f), {}) or {}).get("pieces") or {}).items():
                if piece.get("status") == "won" and piece.get("proof"):
                    won[k] = (piece["proof"], piece.get("mate"))
        _PIECES.update(stamp=stamp, won=won)
    return _PIECES["won"].get(pos_key(fen))


class PiecesCampaign:
    """Solve in pieces: for positions too big for one search on this PC.

    A search of the position runs for a while (each piece gets `minutes`). If it doesn't win, its
    partial proof names the attacker's move it was working on and which of the defender's replies
    it had already proven: those it hadn't become pieces, each solved by a search of its own with
    all the memory - and split the same way if it is too big. Every piece won becomes a verdict
    (an outside verdict, with its moves) for the searches that follow, so the position above it
    then only needs the top of its tree: once all of a position's pieces are won, its search
    runs again and closes it. If provari proves a piece can't be won, the move above it is
    refuted (a verdict for the defender) and that position is searched again for another move.

    Pieces are worked depth first, the easiest of a split first. The state is saved after every
    step (campaigns/), so a stopped campaign carries on where it was."""
    TRIES = 3   # searches of one piece that end with nothing to split before giving up
    # Below the starting position a piece gets one search of up to BELOW times the minutes set
    # (ended sooner if its memory fills), not a split at the first time-out: a half-finished
    # search's move can be a poor one, and splitting on it digs into a line that isn't the win.
    # One long search rather than searching again for longer, so nothing is thrown away. Splitting
    # below MAX_DEPTH is taken as a sign of a poor move anyway: the line is given up, and the
    # position above it searched for another move.
    BELOW = 4
    MAX_DEPTH = 10

    def __init__(self, root_fen, attacker, minutes, most=None):
        self.path = self.path_for(root_fen, attacker)
        k = pos_key(root_fen)
        self.state = {"root": k, "root_fen": root_fen, "attacker": attacker, "minutes": minutes, "most": most,
                      "started": time.time(), "finished": False, "result": None, "searches": 0,
                      "pieces": {k: {"fen": root_fen, "parent": None, "via": "", "status": "todo", "mate": None,
                                     "proof": None, "tries": 0, "children": [], "depth": 0, "bound": None,
                                     "played": 0}},
                      "stack": [k], "verdicts": {}}

    @staticmethod
    def path_for(root_fen, attacker):
        tag = hashlib.sha1(f"{pos_key(root_fen)}|{attacker}".encode()).hexdigest()[:16]
        return os.path.join(CAMPAIGNS_DIR, f"{tag}.json")

    @classmethod
    def load(cls, root_fen, attacker):
        st = load_json(cls.path_for(root_fen, attacker), None)
        if not st or st.get("finished"):
            return None
        c = cls.__new__(cls)
        c.path, c.state = cls.path_for(root_fen, attacker), st
        return c

    def save(self):
        os.makedirs(CAMPAIGNS_DIR, exist_ok=True)
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(self.state, f)
        os.replace(tmp, self.path)

    @property
    def pieces(self):
        return self.state["pieces"]

    def _attacker_word(self):
        return self.state["attacker"].lower()

    def _defender_word(self):
        return "black" if self.state["attacker"] == "White" else "white"

    def counts(self):
        c = {}
        for p in self.pieces.values():
            c[p["status"]] = c.get(p["status"], 0) + 1
        return c

    def verdict_lines(self):
        return {k: (v[0], v[1], v[2]) for k, v in self.state["verdicts"].items()}

    def line_to(self, k):
        """The moves from the starting position to a piece."""
        parts = []
        while k is not None:
            p = self.pieces[k]
            if p["via"]:
                parts.append(p["via"])
            k = p["parent"]
        return " ".join(reversed(parts))

    def next_piece(self):
        """The piece to search next: a split piece whose pieces are all won (to close it), else
        the next one waiting, depth first. None when there's nothing left to do."""
        if self.state["finished"]:
            return None
        ready = [k for k, p in self.pieces.items() if p["status"] == "split"
                 and all(self.pieces[c]["status"] == "won" for c in p["children"])]
        if ready:
            return max(ready, key=lambda k: self.pieces[k]["depth"])
        st = self.state["stack"]
        while st:  # (it stays on the stack until its search has ended: a stopped one is searched again)
            p = self.pieces.get(st[-1])
            if p and p["status"] == "todo":
                return st[-1]
            st.pop()
        return None

    def _unstack(self, k):
        self.state["stack"] = [x for x in self.state["stack"] if x != k]

    def won(self, k, mate, proof=None, by="provari"):
        p = self.pieces[k]
        self._unstack(k)
        p.update(status="won", mate=mate, proof=proof, by=by)
        self.state["verdicts"][k] = [p["fen"], self._attacker_word(), mate]
        if k == self.state["root"]:
            self.state.update(finished=True, result="won")
        self.save()

    def _drop_below(self, k):
        """A position's split is no longer needed (its move was refuted): its pieces that aren't
        won are dropped, recursively. Won ones stay won: their verdicts still hold."""
        for c in self.pieces[k]["children"]:
            cp = self.pieces[c]
            if cp["status"] in ("todo", "split", "trying") and cp["parent"] == k:
                self._drop_below(c)
                cp["status"] = "dropped"
        self.pieces[k]["children"] = []

    def held(self, k):
        """provari proved the defender holds this piece: the move above it is refuted."""
        p = self.pieces[k]
        self._unstack(k)
        p["status"] = "held"
        self.state["verdicts"][k] = [p["fen"], self._defender_word(), None]
        parent = p["parent"]
        if parent is None:
            # with doubtful verdicts about, a 'no win' may only mean none was found in the lines tried
            self.state.update(finished=True, result="not found" if self.state.get("doubtful") else "held")
        else:
            self._drop_below(parent)
            pp = self.pieces[parent]
            pp.update(status="todo", tries=0)
            self.state["stack"].append(parent)
        self.save()

    def split(self, k, move, defences, open_sans):
        """Split a piece by its partial proof: `move` the attacker's move it played (None where the
        defender is to move), `defences` [(san, moves)], `open_sans` the defences not yet proven.
        The proven ones become verdicts; the open ones, pieces. Returns how many pieces it made."""
        p = self.pieces[k]
        self._unstack(k)
        b = chess.variant.AtomicBoard(p["fen"])
        via = ""
        if move:
            mv = b.parse_san(move)
            via = (f"{b.fullmove_number}. " if b.turn == chess.WHITE else f"{b.fullmove_number}... ") + b.san(mv)
            b.push(mv)
        made, children = [], []
        for san, moves in defences:
            bb = b.copy()
            try:
                r = bb.parse_san(san)
            except ValueError:
                continue
            rsan = bb.san(r)
            bb.push(r)
            ck, cfen = pos_key(bb.fen()), bb.fen()
            if san not in open_sans:
                if ck not in self.state["verdicts"]:
                    self.state["verdicts"][ck] = [cfen, self._attacker_word(), moves]
                continue
            cp = self.pieces.get(ck)
            if cp is None or cp["status"] in ("dropped", "todo"):
                cp = {"fen": cfen, "parent": k, "via": (via + " " if via else "") + rsan, "status": "todo",
                      "mate": None, "proof": None, "tries": 0, "children": [], "depth": p["depth"] + 1,
                      "bound": moves, "played": p.get("played", 0) + (1 if move else 0)}
                self.pieces[ck] = cp
                made.append(ck)
            children.append(ck)
        p.update(status="split", children=children, move=move)
        # the easiest last on the stack, so it comes first
        for ck in sorted(made, key=lambda c: -(self.pieces[c]["bound"] or 0)):
            self.state["stack"].append(ck)
        self.save()
        return len(made)

    def most_for(self, k):
        """With a move limit (Max moves, counted from the starting position): what's left of it for a
        piece, after the attacker moves that lead to it. None without a limit."""
        most = self.state.get("most")
        if not most:
            return None
        return most - self.pieces[k].get("played", 0)

    def minutes_for(self, k):
        """The longest a piece's search may run: the minutes set for the starting position, BELOW
        times that below it."""
        return self.state["minutes"] * (1 if self.pieces[k]["depth"] == 0 else self.BELOW)

    def too_deep(self, k):
        return self.pieces[k]["depth"] >= self.MAX_DEPTH

    def abandon(self, k):
        """Give up a line that went too deep: the position above it is searched again, this piece
        taken as one the attacker shouldn't head for (a doubtful verdict: it only steers the search,
        a proof never rests on it)."""
        p = self.pieces[k]
        self._unstack(k)
        p["status"] = "abandoned"
        self.state["verdicts"][k] = [p["fen"], self._defender_word(), None]
        self.state["doubtful"] = self.state.get("doubtful", 0) + 1
        parent = p["parent"]
        self._drop_below(parent)
        self.pieces[parent].update(status="todo", tries=0)
        self.state["stack"].append(parent)
        self.save()

    def failed(self, k, why):
        """A search of a piece ended with nothing to go on (no partial proof to split)."""
        p = self.pieces[k]
        p["tries"] += 1
        p["last_problem"] = why
        if p["tries"] >= self.TRIES:
            if p["parent"] is not None:
                self.save()
                return self.abandon(k)
            self._unstack(k)
            p["status"] = "given up"
            self.state.update(finished=True, result="gave up")
        self.save()

CRED_TARGET = "ProvariSolver/AtomicDB"


def pos_key(fen):
    """A position as AtomicDB keys it: the FEN without the move counters."""
    return " ".join(fen.split()[:4])


class AtomicDBError(Exception):
    pass


class AtomicDBAuthError(AtomicDBError):
    pass


def adb_transient(e):
    """Whether an AtomicDB error is one that passes (the server busy or down for a while, the network
    gone): worth trying again later rather than giving up."""
    if isinstance(e, AtomicDBAuthError):
        return False
    text = str(e)
    if re.search(r"\b(429|5\d\d)\b", text):
        return True  # busy, or the server (or a gateway in front of it) down for a while
    if re.search(r"\b4\d\d\b", text):
        return False
    return any(w in text.lower() for w in ("could not reach", "did not answer", "timed out", "connection",
                                            "bad gateway", "unavailable", "temporarily"))


class AtomicDBClient:
    """The documented AtomicDB API (see its Site Guide): query, request, my-queue, queue-cancel.
    Calls are spaced out (at most `rate` a second; the server allows 20) and retried on network
    errors, 5xx and 429 with a growing pause.  The spacing is shared by every client in the app,
    so several shares running at once still stay under the limit together; when several are
    waiting for a turn, the client with the highest `rank` goes first (a share's is its
    ShareJob.score; everything else - the search working with AtomicDB, the queue watcher, the
    window - ranks above every share)."""

    _turns = threading.Condition()
    _last = [0.0]
    _waiting = []          # heap of (-rank, ticket): the clients waiting for a turn
    _tickets = [0]
    TOP = float("inf")

    def __init__(self, base=ATOMICDB_URL, username="", password="", rate=18.0):
        self.base = base.rstrip("/")
        self.username, self.password = username, password
        self.gap = 1.0 / max(0.5, rate)
        self.calls = 0
        self.rank = self.TOP   # a number, or a function giving one

    def _turn(self):
        """Wait for this client's turn to call: the gap since the last call has passed and no
        higher-ranked client is waiting."""
        import heapq
        rank = self.rank() if callable(self.rank) else self.rank
        cv = AtomicDBClient._turns
        with cv:
            AtomicDBClient._tickets[0] += 1
            me = (-rank, AtomicDBClient._tickets[0])
            heapq.heappush(AtomicDBClient._waiting, me)
            try:
                while True:
                    if AtomicDBClient._waiting[0] == me:
                        wait = AtomicDBClient._last[0] + self.gap - time.time()
                        if wait <= 0:
                            AtomicDBClient._last[0] = time.time()
                            return
                        cv.wait(wait)
                    else:
                        cv.wait(1.0)
            finally:
                AtomicDBClient._waiting.remove(me)
                heapq.heapify(AtomicDBClient._waiting)
                cv.notify_all()

    def _creds(self):
        return {"username": self.username, "password": self.password}

    _tls = threading.local()   # one kept-alive connection per thread
    _ctx = None                # one TLS context for the whole app

    def _send(self, method, path, body, headers, timeout):
        """One HTTP exchange over this thread's kept-alive connection to AtomicDB.  Opening a new
        HTTPS connection for every call would redo the TLS handshake and (on Windows) reload the
        certificate store each time - real CPU work that, at ~18 calls a second, makes the window lag."""
        import http.client
        import ssl
        import urllib.error
        import urllib.parse
        import urllib.request
        u = urllib.parse.urlsplit(self.base)
        if urllib.request.getproxies().get(u.scheme):  # behind a proxy: let urllib handle it
            if AtomicDBClient._ctx is None:
                AtomicDBClient._ctx = ssl.create_default_context()
            req = urllib.request.Request(self.base + path, data=body, headers=headers, method=method)
            try:
                with urllib.request.urlopen(req, timeout=timeout,
                                            context=AtomicDBClient._ctx if u.scheme == "https" else None) as r:
                    return r.status, r.read()
            except urllib.error.HTTPError as e:
                return e.code, e.read()
        key = (u.scheme, u.hostname, u.port)
        conns = self._tls.__dict__.setdefault("conns", {})
        for fresh in (False, True):
            conn = conns.get(key)
            if conn is None or fresh:
                if conn is not None:
                    conn.close()
                if u.scheme == "https":
                    if AtomicDBClient._ctx is None:
                        AtomicDBClient._ctx = ssl.create_default_context()
                    conn = http.client.HTTPSConnection(u.hostname, u.port or 443, timeout=timeout,
                                                       context=AtomicDBClient._ctx)
                else:
                    conn = http.client.HTTPConnection(u.hostname, u.port or 80, timeout=timeout)
                conns[key] = conn
            try:
                conn.request(method, (u.path.rstrip("/") + path) or "/", body=body, headers=headers)
                r = conn.getresponse()
                raw = r.read()
                if r.getheader("Connection", "").lower() == "close":
                    conn.close()
                    conns.pop(key, None)
                return r.status, raw
            except (http.client.HTTPException, OSError):
                conn.close()
                conns.pop(key, None)
                if fresh:
                    raise OSError("connection failed")
                # a kept-alive connection the server had closed: try once more on a new one

    def _call(self, path, params=None, data=None, timeout=45):
        import urllib.parse
        path = path + ("?" + urllib.parse.urlencode(params) if params else "")
        body = urllib.parse.urlencode(data).encode() if data is not None else None
        headers = {"User-Agent": "ProvariSolver (+https://github.com/HarrisonKeyser/provari-gui)",
                   "Accept": "application/json"}
        if body is not None:
            headers["Content-Type"] = "application/x-www-form-urlencoded"
        delay = 5.0
        for attempt in range(5):
            self._turn()  # keep calls spaced out, the most urgent first
            self.calls += 1
            try:
                status, raw = self._send("POST" if body is not None else "GET", path, body, headers, timeout)
            except (OSError, TimeoutError) as e:
                if attempt == 4:
                    raise AtomicDBError(f"could not reach AtomicDB: {getattr(e, 'reason', e)}")
                time.sleep(delay)
                delay = min(delay * 2, 120)
                continue
            if status == 429 or status >= 500:
                if attempt == 4:
                    raise AtomicDBError(f"AtomicDB answered HTTP {status}")
                time.sleep(delay)
                delay = min(delay * 2, 120)
                continue
            try:
                payload = json.loads(raw.decode("utf-8", "replace")) if raw else None
            except ValueError:
                payload = None
            return status, payload
        raise AtomicDBError("AtomicDB did not answer")

    @staticmethod
    def _message(payload, status):
        if isinstance(payload, dict):
            for k in ("error", "detail", "message"):
                if payload.get(k):
                    return str(payload[k])
        return f"HTTP {status}"

    def query(self, fen):
        """The position row, or None if AtomicDB's tree doesn't have the position yet."""
        status, payload = self._call("/atomicdb/api/query", params={"fen": fen})
        if status == 404:
            return None
        if status != 200 or not isinstance(payload, dict):
            raise AtomicDBError(f"query failed: {self._message(payload, status)}")
        return payload

    def request(self, fen):
        status, payload = self._call("/atomicdb/api/request", data={"fen": fen, **self._creds()})
        if status in (401, 403):
            raise AtomicDBAuthError(self._message(payload, status))
        if not 200 <= status < 300:
            raise AtomicDBError(f"request refused: {self._message(payload, status)}")
        return payload if isinstance(payload, dict) else {}

    def my_queue(self):
        """{position key: task} for your PENDING and LEASED requests."""
        out, page, pages = {}, 1, 1
        while page <= pages:
            status, payload = self._call("/atomicdb/api/my-queue/", data={**self._creds(), "page": page})
            if status in (401, 403):
                raise AtomicDBAuthError(self._message(payload, status))
            if status != 200 or not isinstance(payload, dict):
                raise AtomicDBError(f"my-queue failed: {self._message(payload, status)}")
            for t in payload.get("tasks") or []:
                if t.get("fen"):
                    out[pos_key(t["fen"])] = t
            pages = int(payload.get("total_pages") or 1)
            self.queue_cap = int(payload.get("max_queue_tasks") or 10000)
            self.account = payload.get("account") or self.username
            page += 1
        return out

    def cancel(self, task_id):
        status, payload = self._call(f"/atomicdb/api/queue-cancel/{int(task_id)}/", data=self._creds())
        return 200 <= status < 300


class RequestPace:
    """Paces this account's requests to how fast AtomicDB's workers clear them, so the queue holds a
    few minutes of work rather than hours: a request sent now is searched soon, and the ones sent
    are the most useful at the time rather than whatever was asked for first.

    The measure is nodes, not positions: a mate in one is searched in a few hundred nodes, a hard
    position in the whole 128M, so a queue of easy positions clears in moments and one of hard
    positions takes long. It watches the account's queue (my-queue) and, for each request that
    leaves it, reads the nodes its search took (the row's analysis); that gives the nodes the
    workers search for this account per second, and what a request of each kind costs. Requests
    are then let through while the queue's work, in nodes, is under TARGET seconds of that.

    To begin with, before there is anything to measure: START requests at once, then one more
    every STEP seconds. Every requester (each share, and Work with AtomicDB) asks `take` before
    sending, in its own order of priority, so what waits is what matters least.

    Priorities: whichever comes first (`search_first`, the user's 'Prioritize requests for' setting)
    sends at priority 1: its requests go while its own work in the queue is under TARGET, whatever
    else is waiting. The other sends at priority 0: its requests go only while everything waiting
    is under TARGET, so it gives way. By default Work with AtomicDB's requests come first (they help
    the search running now); set to shares, finishing proofs already found comes first."""
    POLL = 15.0             # seconds between looks at the queue
    TARGET = 300.0          # seconds of the workers' work to keep queued
    WINDOW = 900.0          # seconds of finished requests the workers' speed is measured over
    WARMUP = 180.0          # seconds before measurements take over (sooner with enough of them)
    START, STEP = 100, 3.0  # to begin with: this many at once, then one every STEP seconds
    NOMINAL = 128_000_000   # a request's budget
    FLOOR = 25              # always let this many requests wait, however slow the workers: never an empty queue
    LOW_POLL = 5.0          # seconds between looks at the queue while it's below 2 x FLOOR
    SAMPLE = 20             # rows read per look to learn what finished requests cost
    APPEARS = 2.0           # seconds of leeway for a request made just before a look at my-queue

    def __init__(self, make_client):
        self.make_client = make_client
        self.enabled = True
        self.lock = threading.Lock()
        self.thread = None
        self.started = None            # when requests began (this run of the pacer)
        self.snap_t = 0.0              # when the last look at my-queue was asked for
        self.last_use = 0.0
        self.queue = {}                # key -> task, as my-queue last showed it
        self.seen = set()              # keys my-queue has shown
        self.sent = {}                 # key -> (time sent, hint, priority): requests made through take()
        self.held = {}                 # share -> (its score, when it was last held back): see take()
        self.done = []                 # (time, nodes) of requests that left the queue
        self.waits = []                # (time, seconds from request to done) of ours
        self.cost = {}                 # hint bucket -> nodes a request of it took (moving average)
        self.problem = ""
        self.last_priority = 0.0       # when the search running now last asked

    def searching(self):
        """Whether a search working with AtomicDB is sending (its requests go first)."""
        return time.time() - self.last_priority < 120

    @staticmethod
    def _bucket(hint):
        return None if hint is None else max(0, min(int(hint), 12))

    def _prior(self, b):
        # Before any are measured. Mates in one or two finish in hundreds of nodes, a mate in six in
        # thousands, a mate in eight in tens of millions; erring high keeps the queue short.
        if b is None:
            return self.NOMINAL
        return 1_000_000 if b <= 2 else 10_000_000 if b <= 6 else 80_000_000 if b <= 8 else self.NOMINAL

    def expected(self, hint, budget=None):
        b = self._bucket(hint)
        c = self.cost.get(b)
        if c is None:
            c = self._prior(b)
            if b is None and budget:
                c = budget
        if budget:
            c = min(c, budget)
        return c

    search_first = True  # Work with AtomicDB before shares (else shares first): see the class

    def level(self, kind):
        """The priority a requester of this kind ("search": Work with AtomicDB; "share") sends at."""
        return 1 if (kind == "search") == self.search_first else 0

    def _backlog(self, now, priority=0):
        """Nodes of work, and requests, waiting in the queue: what my-queue showed, and what has been
        sent since that may not show yet. With a priority, only requests of at least that one."""
        nodes, count = 0, 0
        for k, task in self.queue.items():
            _, hint, prio = self.sent.get(k) or (0, None, 0)
            if prio < priority:
                continue
            nodes += self.expected(hint, task.get("budget_nodes"))
            count += 1
        for k, (t, hint, prio) in self.sent.items():
            if prio < priority:
                continue
            # sent since the last look (that one would have listed it): it may be waiting. One sent
            # before it and not listed has been searched already (easy ones take seconds).
            if k not in self.queue and k not in self.seen and t > self.snap_t - self.APPEARS:
                nodes += self.expected(hint)
                count += 1
        return nodes, count

    def speed(self, now=None):
        """Nodes per second the workers search for this account, or None while unmeasured."""
        now = now or time.time()
        if self.started is None:
            return None
        span = min(self.WINDOW, now - self.started)
        recent = [n for t, n in self.done if now - t <= self.WINDOW]
        if span < 60 or len(recent) < 5:
            return None
        return sum(recent) / span

    def _allowed(self, now):
        """(nodes, requests) that may wait in the queue now."""
        elapsed = now - (self.started or now)
        v = self.speed(now)
        if v is None and elapsed < self.WARMUP:
            n = self.START + int(elapsed / self.STEP)
            return n * self.NOMINAL, n
        return (v or 0) * self.TARGET, None

    HELD = 6.0  # seconds a share held back keeps its claim (shares try again every couple of seconds)

    def take(self, key, hint=None, priority=0, who=None, score=0.0):
        """May a request for this position (`hint`: its mate distance, if known) go now? Counts it
        if so: call only when about to send it. `priority` 1 for the search running now, 0 for
        shares (see the class). Among shares (`who`, with its `score`), when the queue has room
        for only some, the one with the highest score goes first: a share that was held back in
        the last few seconds keeps any lower-scored share from taking the room it is waiting for."""
        now = time.time()
        with self.lock:
            if who is not None and not self._first(who, score, now):
                return False
            if who is not None:
                self.held.pop(who, None)
            return self._take(key, hint, priority, now, who, score)

    def _first(self, who, score, now):
        """Whether no higher-scored share is waiting for room (held back lately)."""
        for other, (sc, t) in list(self.held.items()):
            if now - t > self.HELD:
                del self.held[other]
            elif other != who and sc > score:
                self.held[who] = (score, now)
                return False
        return True

    def _take(self, key, hint, priority, now, who, score):
        self.last_use = now
        if priority:
            self.last_priority = now
        if self.started is None:
            self.started = now
        if self.thread is None or not self.thread.is_alive():
            self.thread = threading.Thread(target=self._run, daemon=True)
            self.thread.start()
        if self.enabled:
            nodes, count = self._backlog(now, priority)
            most_nodes, most_count = self._allowed(now)
            if count >= self.FLOOR:  # (below the floor, a request always goes)
                if (most_count is not None and count >= most_count) or \
                        nodes + self.expected(hint) > most_nodes:
                    if who is not None:
                        self.held[who] = (score, now)
                    return False
        self.sent[key] = (now, hint, priority)
        return True

    def describe(self, priority=0):
        now = time.time()
        with self.lock:
            v = self.speed(now)
            nodes, count = self._backlog(now, priority)
            waits = sorted(w for t, w in self.waits if now - t <= self.WINDOW)
        if v is None:
            return (f"starting out: {self.START} requests, then one every {self.STEP:g} s, until "
                    "the workers' speed is measured")
        def span(sec):
            return "under a minute" if sec < 60 else f"about {sec / 60:,.0f} min"
        typical = f"; requests lately took {span(waits[len(waits) // 2])} to come back" if waits else ""
        return (f"the workers search about {v / 1e6:,.1f}M nodes a second for you, so requests are "
                f"paced to keep {span(self.TARGET)} of work queued (now {count:,} "
                f"{'of the search' + chr(39) + 's own requests ' if priority else ''}waiting, "
                f"{span(nodes / v) if v else 'unknown'}){typical}")

    def low(self):
        """Fewer than FLOOR requests waiting: shares should top the queue up now."""
        with self.lock:
            return self._backlog(time.time())[1] < self.FLOOR

    def _run(self):
        while time.time() - self.last_use < 600:  # stops when nothing has asked for 10 minutes
            try:
                self._look()
            except Exception as e:  # the requesters carry on whatever happens here
                self.problem = f"{type(e).__name__}: {e}"
            with self.lock:
                count = self._backlog(time.time())[1]
            # a short queue is looked at more often, so it's topped up before it runs dry
            time.sleep(self.LOW_POLL if count < 2 * self.FLOOR else self.POLL)
        with self.lock:
            self.started = None  # a later start begins afresh
            self.thread = None

    def _look(self):
        client = self.make_client()
        asked = time.time()
        tasks = client.my_queue()
        now = time.time()
        with self.lock:
            gone = [k for k in set(self.queue) | set(self.sent)
                    if k not in tasks and (k in self.seen or self.sent[k][0] < asked - self.APPEARS)
                    ]
        finished = []
        for k in gone:
            hint = (self.sent.get(k) or (None, None, 0))[1]
            finished.append((k, hint, (self.queue.get(k) or {}).get("fen") or k + " 0 1"))
        sampled = {}
        for k, hint, fen in finished[:self.SAMPLE]:
            try:
                row = client.query(fen)
            except AtomicDBError:
                continue
            a = (row or {}).get("analysis") or {}
            n = a.get("nodes")
            if n is None:
                n = a.get("budget_nodes") or self.NOMINAL
            sampled[k] = int(n)
        with self.lock:
            mean = (sum(sampled.values()) / len(sampled)) if sampled else None
            for k, hint, fen in finished:
                n = sampled.get(k)
                if n is not None:
                    b = self._bucket(hint)
                    old = self.cost.get(b)
                    self.cost[b] = n if old is None else 0.8 * old + 0.2 * n
                else:
                    n = mean if mean is not None else self.expected(hint)
                self.done.append((now, n))
                if k in self.sent:
                    self.waits.append((now, now - self.sent[k][0]))
                    del self.sent[k]
                self.seen.discard(k)
            self.queue = tasks
            self.seen.update(tasks)
            self.snap_t = asked
            for k, (t, _, _) in list(self.sent.items()):
                if now - t > 6 * 3600:  # long forgotten: don't let it count for ever
                    del self.sent[k]
            cut = now - self.WINDOW
            self.done = [x for x in self.done if x[0] >= cut]
            self.waits = [x for x in self.waits if x[0] >= cut]


REQUEST_PACE = None   # the app's RequestPace, shared by every share and Work with AtomicDB
SHOW_MAKE_SHORTER = False  # "Make shorter for AtomicDB" (Prove settings, ShareJob mode "shorten"): kept, hidden


# Windows Credential Manager - or on Linux the desktop's keyring, through libsecret's secret-tool
# (GNOME Keyring, KWallet) - so "remember me" never writes the password to a plain file.
KEYRING = ("service", "provari-gui", "kind", "atomicdb")


def keyring_tool():
    """secret-tool, where the password can be kept in the desktop's keyring (Linux), or None."""
    import shutil
    return None if IS_WIN else shutil.which("secret-tool")


def can_remember():
    return IS_WIN or keyring_tool() is not None


def cred_save(username, password):
    if not IS_WIN:
        tool = keyring_tool()
        if not tool:
            return False
        try:
            cred_delete()
            r = subprocess.run([tool, "store", "--label=Provari Solver: AtomicDB", *KEYRING, "account", username],
                               input=password, text=True, capture_output=True, timeout=30)
            return r.returncode == 0
        except Exception:
            return False
    try:
        import ctypes
        from ctypes import wintypes

        class CREDENTIAL(ctypes.Structure):
            _fields_ = [("Flags", wintypes.DWORD), ("Type", wintypes.DWORD), ("TargetName", wintypes.LPWSTR),
                        ("Comment", wintypes.LPWSTR), ("LastWritten", wintypes.FILETIME),
                        ("CredentialBlobSize", wintypes.DWORD), ("CredentialBlob", ctypes.POINTER(ctypes.c_ubyte)),
                        ("Persist", wintypes.DWORD), ("AttributeCount", wintypes.DWORD),
                        ("Attributes", ctypes.c_void_p), ("TargetAlias", wintypes.LPWSTR),
                        ("UserName", wintypes.LPWSTR)]
        blob = password.encode("utf-16-le")
        buf = (ctypes.c_ubyte * len(blob)).from_buffer_copy(blob) if blob else None
        c = CREDENTIAL()
        c.Type = 1                    # CRED_TYPE_GENERIC
        c.TargetName = CRED_TARGET
        c.CredentialBlobSize = len(blob)
        c.CredentialBlob = ctypes.cast(buf, ctypes.POINTER(ctypes.c_ubyte)) if buf else None
        c.Persist = 2                 # CRED_PERSIST_LOCAL_MACHINE
        c.UserName = username
        return bool(ctypes.windll.advapi32.CredWriteW(ctypes.byref(c), 0))
    except Exception:
        return False


def cred_load():
    if not IS_WIN:
        tool = keyring_tool()
        if not tool:
            return None
        try:
            r = subprocess.run([tool, "search", "--unlock", *KEYRING], text=True, capture_output=True, timeout=30)
            user = pw = None
            for line in (r.stdout + "\n" + r.stderr).splitlines():
                k, _, v = line.partition(" = ")
                if k.strip() == "attribute.account":
                    user = v
                elif k.strip() == "secret":
                    pw = v
            return (user, pw) if user is not None and pw is not None else None
        except Exception:
            return None
    try:
        import ctypes
        from ctypes import wintypes

        class CREDENTIAL(ctypes.Structure):
            _fields_ = [("Flags", wintypes.DWORD), ("Type", wintypes.DWORD), ("TargetName", wintypes.LPWSTR),
                        ("Comment", wintypes.LPWSTR), ("LastWritten", wintypes.FILETIME),
                        ("CredentialBlobSize", wintypes.DWORD), ("CredentialBlob", ctypes.POINTER(ctypes.c_ubyte)),
                        ("Persist", wintypes.DWORD), ("AttributeCount", wintypes.DWORD),
                        ("Attributes", ctypes.c_void_p), ("TargetAlias", wintypes.LPWSTR),
                        ("UserName", wintypes.LPWSTR)]
        p = ctypes.POINTER(CREDENTIAL)()
        if not ctypes.windll.advapi32.CredReadW(CRED_TARGET, 1, 0, ctypes.byref(p)):
            return None
        try:
            c = p.contents
            pw = ctypes.string_at(c.CredentialBlob, c.CredentialBlobSize).decode("utf-16-le") \
                if c.CredentialBlobSize else ""
            return c.UserName or "", pw
        finally:
            ctypes.windll.advapi32.CredFree(p)
    except Exception:
        return None


def cred_delete():
    if not IS_WIN and keyring_tool():
        try:
            subprocess.run([keyring_tool(), "clear", *KEYRING], capture_output=True, timeout=30)
        except Exception:
            pass
    if IS_WIN:
        try:
            import ctypes
            ctypes.windll.advapi32.CredDeleteW(CRED_TARGET, 1, 0)
        except Exception:
            pass


ADB_WIN = {"WHITE_WIN": "white", "BLACK_WIN": "black"}


def adb_findings(fen, row, root_key):
    """What AtomicDB's row for `fen` tells a search: the verdicts [(key, fen, winner, moves)] on the
    position and on the children it declares won, and the children it has analysed but not solved,
    to look up in turn.

    AtomicDB's 'mate' on a move is signed from the mover's side (negative: the mover is mated) and
    counts the winner's moves along it, that move included when the winner makes it - so the
    child's own count is one less then."""
    verdicts, nxt = [], []
    if row is None:
        return verdicts, nxt
    b = chess.variant.AtomicBoard(fen)
    key = pos_key(fen)
    moves = row.get("moves") or []
    own = ADB_WIN.get(row.get("status"))
    if own and key != root_key:
        mates = [abs(m["mate"]) for m in moves
                 if isinstance(m.get("mate"), int) and ADB_WIN.get(m.get("status")) == own]
        count = None
        if mates and b.turn == (own == "white"):
            count = min(mates)
        elif mates and len(mates) == b.legal_moves.count():
            count = max(mates)
        verdicts.append((key, fen, own, count))
    for m in moves:
        try:
            mv = chess.Move.from_uci(m.get("uci") or "")
        except ValueError:
            continue
        if mv not in b.legal_moves:
            continue
        child = b.copy(stack=False)
        child.push(mv)
        if child.is_game_over():
            continue
        ck = pos_key(child.fen())
        winner = ADB_WIN.get(m.get("status"))
        if winner:
            if ck == root_key:
                continue
            mate = m.get("mate")
            count = None
            if isinstance(mate, int):
                count = max(0, abs(mate) - 1) if b.turn == (winner == "white") else abs(mate)
            verdicts.append((ck, child.fen(), winner, count))
        elif m.get("visits") or m.get("searched_nodes"):
            nxt.append(child.fen())
    return verdicts, nxt


def adb_unexplored(fen, row):
    """The children of a position that AtomicDB's row shows it has neither solved nor searched:
    those it never looked into, the moves its own analysis left 'unexplored'."""
    if not row:
        return []
    b = chess.variant.AtomicBoard(fen)
    listed = {m.get("uci"): m for m in row.get("moves") or []}
    out = []
    for mv in b.legal_moves:
        m = listed.get(mv.uci()) or {}
        if m.get("status") in ADB_WIN or m.get("visits") or m.get("searched_nodes"):
            continue
        child = b.copy(stack=False)
        child.push(mv)
        if child.is_game_over() or loses_at_once(child):
            continue  # nothing for AtomicDB's workers to do
        out.append(child.fen())
    return out


def loses_at_once(board):
    """Whether the side to move can win at once here: explode the king, or mate."""
    for mv in board.legal_moves:
        if board.is_capture(mv) or board.gives_check(mv):
            nb = board.copy(stack=False)
            nb.push(mv)
            if nb.is_variant_loss() or nb.is_checkmate():
                return True
    return False


def verdict_line(fen, winner, moves):
    """A verdict as provari's --outside reads one."""
    return f"{fen}\t{winner}" + (f"\t{moves}" if moves is not None else "")


def complete_count(client, fen, winner, found):
    """The mate count of a win AtomicDB declares where the loser is to move, when its row's move
    list leaves some replies out (adb_findings then has no count): the longest of the replies'
    own counts, each from `found` or from a lookup of its own. Returns (count or None, lookups)."""
    b = chess.variant.AtomicBoard(fen)
    counts, asked = [], 0
    for mv in b.legal_moves:
        c = b.copy(stack=False)
        c.push(mv)
        if c.is_game_over():
            return None, asked  # a reply that ends the game isn't a win for the winner: no count
        cf, ck = c.fen(), pos_key(c.fen())
        v = found.get(ck)
        if v and v[1] == winner and v[2] is not None:
            counts.append(v[2])
            continue
        try:
            row = client.query(cf)
        except AtomicDBError:
            return None, asked
        asked += 1
        own = next((x for x in adb_findings(cf, row, None)[0] if x[0] == ck), None)
        if not own or own[2] != winner or own[3] is None:
            return None, asked
        found.setdefault(ck, (cf, winner, own[3]))
        counts.append(own[3])
    return (max(counts) if counts else None), asked


def complete_counts(client, found, workers=4, cancelled=lambda: False):
    """complete_count for every win in `found` without a count where the loser is to move; the
    counts found are written into `found`. Returns the lookups made."""
    from concurrent.futures import ThreadPoolExecutor
    todo = [(k, vf, w) for k, (vf, w, n) in list(found.items())
            if n is None and (vf.split()[1] == "w") != (w == "white")]
    if not todo or cancelled():
        return 0
    with ThreadPoolExecutor(max(1, workers)) as pool:
        results = list(pool.map(lambda t: (t, complete_count(client, t[1], t[2], dict(found))), todo))
    asked = 0
    for (k, vf, w), (n, a) in results:
        asked += a
        if n is not None:
            found[k] = (vf, w, n)
    return asked


def atomicdb_survey(client, fen, attacker_white, lookups=0, cancelled=lambda: False, progress=None,
                    workers=4):
    """What AtomicDB knows near a position, for a search: its row for the position itself, the
    ceiling (the attacker moves of the win AtomicDB knows from there, if it knows one) and, with
    `lookups` > 0, the positions it declares won, from a breadth-first walk of its tree from there
    of at most that many lookups: {key: (fen, 'white'|'black', moves or None)}, and the positions
    looked up. A row's move list gives every explored child's status, so each lookup settles all
    the children it lists; only children AtomicDB has analysed but not solved are looked up in
    turn. A few lookups are in flight at once, as each waits on AtomicDB's answer."""
    from collections import deque
    from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
    root_key = pos_key(fen)
    seen, queue, found, done, looked = {root_key}, deque([fen]), {}, 0, set()
    root_row = None
    budget = max(1, lookups)
    with ThreadPoolExecutor(max(1, workers)) as pool:
        pending = {}
        while (queue or pending) and not cancelled():
            while queue and len(pending) < workers and done + len(pending) < budget:
                f = queue.popleft()
                pending[pool.submit(client.query, f)] = f
            if not pending:
                break
            finished, _ = wait(pending, return_when=FIRST_COMPLETED)
            for fut in finished:
                f = pending.pop(fut)
                done += 1
                looked.add(pos_key(f))
                try:
                    row = fut.result()
                except AtomicDBError:
                    row = None
                if f is fen:
                    root_row = row
                if lookups > 0:
                    verdicts, nxt = adb_findings(f, row, root_key)
                    for k, vf, w, n in verdicts:
                        found.setdefault(k, (vf, w, n))
                    for cf in nxt:
                        ck = pos_key(cf)
                        if ck not in seen:
                            seen.add(ck)
                            queue.append(cf)
            if progress:
                progress(done, len(found))
            if lookups <= 0:
                break
        for fut in pending:
            fut.cancel()
    if lookups > 0 and not cancelled():
        done += complete_counts(client, found, workers, cancelled)
    attacker = "white" if attacker_white else "black"
    ceiling = None
    if root_row and ADB_WIN.get(root_row.get("status")) == attacker:
        b = chess.variant.AtomicBoard(fen)
        mates = [abs(m["mate"]) for m in root_row.get("moves") or []
                 if ADB_WIN.get(m.get("status")) == attacker and isinstance(m.get("mate"), int)]
        if mates and b.turn == attacker_white:
            ceiling = min(mates)
        elif mates and len(mates) == b.legal_moves.count():
            ceiling = max(mates)
    return {"row": root_row, "ceiling": ceiling, "found": found, "looked": looked, "lookups": done}


def line_positions(root_fen, text):
    """The positions along the line in a provari status line ('... 4. Nd5 (2 left) e6 5. Nf7 ...'),
    played from the search's root."""
    m = re.search(r"\b\d+\.(?:\.\.)?\s", text or "")
    if not m:
        return []
    b = chess.variant.AtomicBoard(root_fen)
    out = []
    for tok in re.sub(r"\(\d+ left\)", " ", text[m.start():]).split():
        tok = re.sub(r"^\d+\.(?:\.\.)?", "", tok)
        if not tok:
            continue
        try:
            b.push_san(tok)
        except ValueError:
            break
        out.append(b.fen())
    return out


class LiveLookups:
    """While provari searches with AtomicDB's verdicts: looks up the positions on the line it is
    working on - where the search spends its effort - and hands every new verdict to provari as it
    arrives. Lines come every second or so; their newest positions go first, each looked up once
    per search (and per chain of searches)."""

    def __init__(self, client, root_fen, looked, found, workers=3):
        self.client, self.root_key = client, pos_key(root_fen)
        self.looked, self.found = looked, found          # shared with the job: keys, {key: verdict}
        self.want, self.queued = [], set()
        self.lock, self.wake, self.done = threading.Lock(), threading.Event(), threading.Event()
        self.out = queue.Queue()                           # verdict lines for provari
        self.info = {}                                     # key -> what AtomicDB said of it
        self.lookups = self.added = 0
        for _ in range(workers):
            threading.Thread(target=self._work, daemon=True).start()

    def offer(self, fens):
        with self.lock:
            for f in fens:
                k = pos_key(f)
                if k in self.looked or k in self.queued or k == self.root_key:
                    continue
                self.queued.add(k)
                self.want.append(f)
            if len(self.want) > 300:  # the line has moved on: drop the oldest
                for f in self.want[:-300]:
                    self.queued.discard(pos_key(f))
                del self.want[:-300]
        if self.want:
            self.wake.set()

    def recheck(self, fen):
        """Look a position up again (AtomicDB has just analysed it), ahead of the rest."""
        k = pos_key(fen)
        with self.lock:
            self.looked.discard(k)
            if k not in self.queued:
                self.queued.add(k)
                self.want.append(fen)
        self.wake.set()

    def stop(self):
        self.done.set()
        self.wake.set()

    def _work(self):
        while not self.done.is_set():
            self.wake.wait(1.0)
            with self.lock:
                if not self.want:
                    self.wake.clear()
                    continue
                f = self.want.pop()          # the newest, deepest first
                k = pos_key(f)
                self.queued.discard(k)
                if k in self.looked:
                    continue
                self.looked.add(k)
            try:
                row = self.client.query(f)
            except AtomicDBError:
                continue
            self.lookups += 1
            a = (row or {}).get("analysis") or {}
            self.info[k] = {"in_tree": row is not None, "status": (row or {}).get("status"),
                            "analysed": bool(row) and (bool(row.get("visits")) or max(
                                a.get("budget_nodes") or 0, a.get("nodes") or 0) >= ShareJob.NODES_PER_REQUEST),
                            "fresh": adb_unexplored(f, row)}
            verdicts, _ = adb_findings(f, row, self.root_key)
            for i, (vk, vf, w, n) in enumerate(verdicts):
                # a win whose row leaves replies out has no count yet: look those replies up
                if n is None and vk not in self.found and (vf.split()[1] == "w") != (w == "white"):
                    with self.lock:
                        known = dict(self.found)
                    n, asked = complete_count(self.client, vf, w, known)
                    self.lookups += asked
                    verdicts[i] = (vk, vf, w, n)
            new = []
            with self.lock:
                for vk, vf, w, n in verdicts:
                    if vk not in self.found:
                        self.found[vk] = (vf, w, n)
                        new.append(verdict_line(vf, w, n))
                self.added += len(new)
            for line in new:
                self.out.put(line)


class AtomicDBPartner:
    """'Work with AtomicDB': while provari searches, asks AtomicDB's workers to analyse the
    positions along the line provari is working on (`line`), and looks each up again once
    analysed, so that whatever AtomicDB solves reaches provari at once (through LiveLookups). A
    position AtomicDB has already searched or solved is not asked for again. At most `max_waiting`
    requests wait in AtomicDB's queue at once; the newest go first."""

    POLL = 30

    def __init__(self, client, live, root_fen, max_waiting=100, attacker_white=True):
        self.client, self.live, self.root_key = client, live, pos_key(root_fen)
        self.attacker_white = attacker_white
        self.max_waiting = max_waiting
        self.requested = {}            # key -> {"fen", "t", "done"}
        self.todo, self.pending = [], set()
        self.lock, self.done = threading.Lock(), threading.Event()
        self.sent = self.errors = 0
        self.searched = set()          # stuck positions AtomicDB had already searched or solved
        self.opened = set()            # defender positions on the line whose replies were sent
        self.replies = {}              # replies waiting for their own lookup: key -> fen
        self.raised = set()            # requests AtomicDB raised above 128M (asked for before)
        self.paced = False             # the last request waited for the workers (RequestPace)
        self.problem = ""
        threading.Thread(target=self._work, daemon=True).start()

    def line(self, fens):
        """provari's hardest line, as it reports it every second or so. Every position on it that
        AtomicDB hasn't searched or solved goes to its workers at once, and so does every reply
        AtomicDB never looked into from a defender position on it (a proof needs each of them won):
        the deep end of the line first, where the positions are small enough for AtomicDB's workers
        to finish - the ones provari stays stuck on are usually too big for them as well."""
        with self.lock:
            # replies found earlier, once their own lookup has come back (see below)
            for ck, cf in list(self.replies.items()):
                if self._consider(ck, cf):
                    del self.replies[ck]
            for f in fens:  # the root first, the deep end last: sent first (`_loop` takes the newest)
                k = pos_key(f)
                if k == self.root_key or not self._consider(k, f):
                    continue  # not looked up yet: on a later line
                info = self.live.info[k]
                if info["status"] not in ADB_WIN and k not in self.opened and \
                        chess.variant.AtomicBoard(f).turn != self.attacker_white:
                    # A reply its parent's move list shows unexplored may still have been searched on
                    # its own (asked for directly): it is looked up itself before it can be sent.
                    self.opened.add(k)
                    fresh = info.get("fresh") or []
                    self.live.offer(fresh)
                    for cf in fresh:
                        ck = pos_key(cf)
                        if ck not in self.requested and ck not in self.pending:
                            self.replies[ck] = cf

    def _consider(self, k, f):
        """Send a position if AtomicDB's own row for it shows no search and no verdict: True once
        decided, False while it hasn't been looked up yet."""
        info = self.live.info.get(k)
        if info is None:
            return False
        if info["status"] in ADB_WIN:
            return True
        if info["analysed"]:
            self.searched.add(k)
        elif k not in self.requested and k not in self.pending:
            self._want(k, f)
        return True

    def _want(self, k, f):
        self.requested[k] = {"fen": f, "t": None, "done": False}
        self.todo.append(f)
        if len(self.todo) > 5000:  # the line has long moved on from the oldest: forget them
            for old in self.todo[:1000]:
                self.requested.pop(pos_key(old), None)
            del self.todo[:1000]

    def solved(self):
        return sum(1 for k in self.requested if (self.live.info.get(k) or {}).get("status") in ADB_WIN)

    def waiting(self):
        return sum(1 for r in self.requested.values() if r["t"] and not r["done"])

    def stop(self):
        self.done.set()

    def _work(self):
        while not self.done.is_set():
            try:
                self._loop()
            except Exception as e:  # keep going: a bad answer must not end the partnership
                self.problem = f"{type(e).__name__}: {e}"
                time.sleep(5)

    def _loop(self):
        next_poll = time.time() + self.POLL
        while not self.done.wait(1.0):
            with self.lock:
                room = self.max_waiting - self.waiting()
                batch = self.todo[-room:] if room > 0 else []   # the newest first
                if batch:
                    del self.todo[-len(batch):]
            pace = REQUEST_PACE
            for i, f in enumerate(reversed(batch)):
                k = pos_key(f)
                if pace is not None and not pace.take(k, priority=pace.level("search")):
                    with self.lock:  # the workers are busy enough: these wait, newest still first
                        self.todo.extend(list(reversed(batch))[i:][::-1])
                    self.paced = True
                    break
                self.paced = False
                try:
                    self.client.request(f)
                    self.sent += 1
                    self.requested[k]["t"] = time.time()
                except AtomicDBAuthError:
                    self.problem = "AtomicDB refused the sign-in: sign in again on the AtomicDB tab."
                    self.done.set()
                    return
                except AtomicDBError as e:
                    self.errors += 1
                    self.problem = str(e)
                    with self.lock:
                        self.requested.pop(k, None)
            if time.time() < next_poll:
                continue
            next_poll = time.time() + self.POLL
            try:
                tasks = self.client.my_queue()
                self.pending = set(tasks)
            except AtomicDBError as e:
                self.problem = str(e)
                continue
            for k, task in tasks.items():
                r = self.requested.get(k)
                if r and r["t"] and k not in self.raised and \
                        (task.get("budget_nodes") or 0) > ShareJob.NODES_PER_REQUEST * 1.1:
                    self.raised.add(k)
                    self.problem = (f"AtomicDB raised a request to {(task.get('budget_nodes') or 0) / 1e6:,.0f}M "
                                    f"nodes, as the position had been asked for before: {r['fen']}")
            for k, r in list(self.requested.items()):
                if r["t"] and not r["done"] and k not in self.pending and time.time() - r["t"] > 30:
                    r["done"] = True
                    self.live.recheck(r["fen"])   # what AtomicDB found reaches provari from there


class ShareJob(threading.Thread):
    """Shares one proof with AtomicDB, a little at a time, until AtomicDB has re-solved its root.

    Two ways to go about it:
      top-down (the default): queue the starting position, and only where AtomicDB can't solve a
        position queue the proof's next positions below it. It waits for each answer before going
        deeper, but whenever AtomicDB finds a shorter win than the proof, the whole subtree is skipped.
      bottom-up: queue the highest positions of each line within mate in `reach` (the kind
        AtomicDB's workers solve on their own) all at once and work upwards: faster, but it pays
        for every line of the proof, including ones AtomicDB could have cut short.

    AtomicDB's workers prove every position themselves; the proof only tells them where to look.
    Each round it:
      1. reads your queue (one call) to see which requests are still waiting;
      2. walks the proof from the root, asking AtomicDB about each position it needs to (one query
         also gives the status of every move from there), and stops at anything AtomicDB has solved;
      3. queues the highest unsolved positions the proof says are mate in <= `reach` - the kind
         AtomicDB's workers find on their own - but holds back short defences (mate in <= LIGHT):
         once a position's long defences are solved, the position itself is queued, and AtomicDB's
         analysis of it usually covers the short ones; only those it doesn't are queued one by one;
      4. once everything below a position is solved, AtomicDB backs it up itself; if it doesn't,
         the position is queued once, and as a last resort the few moves the proof skips (those
         that lose at once) are queued;
      5. a queued position that comes back unsolved is never asked for again (that would buy a
         deeper, costlier search): its moves from the proof are tried instead, one move shorter.
    Its state is saved after every round, so a share can stop and resume at any time.
    """

    LIGHT = 4

    NODES_PER_REQUEST = 128_000_000   # AtomicDB's first rung
    PREVIEW_LOOKUPS = 600             # about half a minute of lookups at most for a preview
    NPS = 3_700_000                    # a worker's speed, as AtomicDB's own analyses report it

    def __init__(self, out_q, client, proof_path, pgn_path, reach=12, max_waiting=100, poll=60,
                 dry_run=False, mode="top"):
        super().__init__(daemon=True, name=("preview " if dry_run else "share ") + os.path.basename(proof_path))
        self.q, self.client = out_q, client
        self.proof_path, self.pgn_path = proof_path, pgn_path
        self.reach, self.max_waiting, self.poll, self.dry_run = reach, max_waiting, poll, dry_run
        self.mode = mode if mode in ("top", "bottom", "shorten") else "top"
        self.grace = max(30.0, poll * 0.75)  # after an analysis lands, time for AtomicDB to back it up
        self.min_age = 30.0                  # a request younger than this may not show in the queue yet
        self.samples = []
        self.score = 0.0   # how soon this share should get AtomicDB's attention (see _rescore)
        self.client.rank = lambda: self.score
        self.stop_event, self.poke = threading.Event(), threading.Event()
        self.room = 0                  # requests this share may still send before its next round
        os.makedirs(SHARES_DIR, exist_ok=True)
        self.state_path = os.path.join(SHARES_DIR, os.path.basename(proof_path) + ".json")
        self.state = self._load()

    # ---- state
    def _load(self):
        s = load_json(self.state_path, {}) if os.path.isfile(self.state_path) else {}
        s.setdefault("proof", self.proof_path)
        s.setdefault("solved", [])
        s.setdefault("requested", {})    # key -> {"t", "fen", "kind", "done_t"}
        s.setdefault("split", [])
        s.setdefault("conflict", {})
        s.setdefault("sent", 0)
        s.setdefault("rounds", 0)
        s.setdefault("finished", False)
        s.setdefault("light_ok", [])     # positions whose short defences may now be queued one by one
        self.solved, self.split = set(s["solved"]), set(s["split"])
        self.light_ok = set(s["light_ok"])  # (the list is what's saved; this answers "is it in there" quickly)
        self.rows = {}           # key -> (row, round it was read): AtomicDB's answers, reused until stale
        self.refused = set()     # keys AtomicDB refused as invalid: left out (see _refused)
        self.resend = set()      # keys queued to be asked for again (see _schedule's again)
        self.offline = False     # previews: no lookups beyond the starting position
        self.capped = False      # a preview stopped looking things up at PREVIEW_LOOKUPS
        self.lookups = 0
        self.dirty = set()       # keys to ask about again next round (something below them changed)
        self.canon = {}          # key -> the one node that stands for a position (the PGN repeats transpositions)
        self.kids = {}           # key -> [(uci, node)]: a position's proof moves, each to its one node
        self.parents = {}        # key -> keys of the positions whose proof moves lead to it
        self.seen = {}           # key -> this round's result for a position already visited
        return s

    def save(self):
        s = self.state
        s["solved"], s["split"] = sorted(self.solved), sorted(self.split)
        s["reach"], s["mode"] = self.reach, self.mode
        s["updated"] = time.time()
        save_json(self.state_path, s)

    def emit(self, **kw):
        kw["proof"] = self.proof_path
        self.q.put(("share", kw))

    def log(self, text):
        self.emit(log=text)

    def stop(self):
        self.stop_event.set()
        self.poke.set()

    # ---- main loop
    def run(self):
        try:
            self.tree = open_proof(self.pgn_path, self.proof_path)
            self.att = self.tree.attacker
            self.win = "WHITE_WIN" if self.att else "BLACK_WIN"
            self.loss = "BLACK_WIN" if self.att else "WHITE_WIN"
            self.emit(phase="planning")
            if self.mode == "shorten":  # (no plan: it follows the proof only where AtomicDB's mate is longer)
                self.tops, self.planned, self.total, self.levels = [], set(), 1, 0
                for k in ("asked_again", "stuck", "idle", "below_ok"):  # each start is a fresh try
                    self.state.pop(k, None)
                self.state["finished"] = False
            else:
                self._plan()
            self._rescore(self.total)  # nothing known solved yet: a first claim, until a round shows more
            if self.dry_run:
                # A preview doesn't go through every position of a big proof one lookup at a time (that
                # could take hours). Top-down looks up what its first round would - the starting position,
                # and below it only positions AtomicDB has already searched - up to PREVIEW_LOOKUPS; the
                # bottom-up figures are worked out from the proof itself.
                self.emit(phase="checking")
                self.rows[pos_key(self.tree.root.fen)] = (self.client.query(self.tree.root.fen), self.state["rounds"] + 1)
                if self.mode == "bottom":
                    self.offline = True
            retry = 0
            while not self.stop_event.is_set():
                try:
                    self._round()
                except AtomicDBError as e:
                    if self.dry_run or not adb_transient(e):
                        raise
                    # AtomicDB is down or overloaded for now: wait and carry on, for as long as it takes
                    # (1, 2, 4, 8 minutes, then every 15)
                    self.save()
                    wait = 60 * min(15, 2 ** retry)
                    retry += 1
                    self.emit(phase="retrying", error=str(e), next_round=time.time() + wait)
                    self.stop_event.wait(wait)
                    continue
                if retry:
                    self.log(f"AtomicDB answers again: carrying on (after {retry} tr{'ies' if retry != 1 else 'y'}).")
                    retry = 0
                self.save()
                self.emit(progress=self._progress())
                if self.state["finished"]:
                    self.emit(phase="done")
                    return
                if self.dry_run:
                    self.emit(phase="previewed")
                    return
                self.emit(phase="waiting", next_round=time.time() + self.poll)
                self._wait_round()
            self.emit(phase="stopped")
        except AtomicDBAuthError as e:
            self.save()
            self.emit(phase="error", error=f"AtomicDB refused the sign-in ({e}). Sign in again and resume.")
        except Exception as e:  # noqa
            self.save()
            self.emit(phase="error", error=str(e))
        finally:
            try:
                self.tree.close()
            except Exception:
                pass
            self._release()

    # what a share holds while it runs: the proof, its map of positions, AtomicDB's answers, its state
    HEAVY = ("tree", "canon", "kids", "parents", "rows", "state", "solved", "split", "pending", "seen",
             "tops", "top_keys", "light_ok", "known_deep", "samples", "to_send", "to_send_keys", "refused",
             "resend", "lookups", "planned")

    def _release(self):
        """Let go of what the share held once it has ended (finished, stopped, failed or previewed):
        the window keeps the ended job (for its list and for resuming), and with it, for every share
        run since the app started, hundreds of MB each - some 4 GB after a night of shares. Its state
        is saved on disk; resuming starts a new job that reads it back."""
        for name in self.HEAVY:
            if name in self.__dict__:
                setattr(self, name, None)
        import gc
        gc.collect()  # (positions point back at their parents: cycles, freed only by a collection)

    def _kids(self, node):
        """A position's proof moves, [(uci, child)], each child the one node kept for its position.

        provari's PGN writes a proof out as a tree, repeating everything below a position each time
        a line transposes into it: a big proof's tree can hold many times its positions. The share
        works on the positions themselves, each read once."""
        k = pos_key(node.fen)
        got = self.kids.get(k)
        if got is None:
            b = chess.variant.AtomicBoard(node.fen)
            for c in node.children:
                if c._fen is None:  # one board for all the moves, rather than one per move
                    mv = b.parse_san(c.san)
                    b.push(mv)
                    c._move, c._fen = mv, b.fen()
                    b.pop()
            node.value  # worked out from the children before they are swapped for the kept nodes
            got, kept = [], []
            for c in node.children:
                ck = pos_key(c._fen)
                one = self.canon.setdefault(ck, c)
                self.parents.setdefault(ck, set()).add(k)
                got.append((c.move.uci(), one))
                kept.append(one)
            node._children = kept  # the repeated copies (and everything they would read) are let go
            self.kids[k] = got
        return got

    def _finished_parts(self):
        """A partial proof's finished parts: the highest positions below which every line is
        proven (provari marks them 'mate in N'), each a proof AtomicDB can re-solve on its own,
        though the starting position isn't proven yet. Lines a verdict from outside ends (which
        AtomicDB has already) and lines left open are not shared."""
        root = self.tree.root
        tops, seen, stack = [], {pos_key(root.fen)}, [root]
        while stack:
            n = stack.pop()
            c = (n.comment or "").strip()
            if c == "open" or proof_note(c) == "outside":
                continue  # (an 'open, at least N' position has open lines below it: look further down)
            if n is not root and c.startswith("mate in"):
                # Short ones aren't worth a request each: the workers settle them in passing, when
                # they search the positions above (as AtomicDB is asked to elsewhere).
                if n.value > self.LIGHT:
                    tops.append(n)
                continue
            for _, c in self._kids(n):
                ck = pos_key(c.fen)
                if ck not in seen:
                    seen.add(ck)
                    stack.append(c)
        tops.sort(key=lambda n: -n.value)  # the longest first: those matter most
        return tops

    def _visit_all(self):
        """Visit the share's starting positions: a proof's start, or a partial proof's finished
        parts. 'solved' once every one is."""
        results = [self._visit(t, None) for t in self.tops]
        if all(r == "solved" for r in results):
            return "solved"
        for r in ("conflict", "waiting"):
            if r in results:
                return r
        return "open"

    def _plan(self):
        """Count the positions the share needs: every proof position down to the ones of mate in
        <= reach (whose own subtrees AtomicDB's workers search by themselves)."""
        root = self.tree.root
        self.canon[pos_key(root.fen)] = root
        self.tops = self._finished_parts() if self.tree.partial else [root]
        self.top_keys = {pos_key(t.fen) for t in self.tops}
        self.planned, stack = {pos_key(t.fen) for t in self.tops}, list(self.tops)
        while stack:
            n = stack.pop()
            if n.value > self.reach:
                for _, c in self._kids(n):
                    ck = pos_key(c.fen)
                    if ck not in self.planned:
                        self.planned.add(ck)
                        stack.append(c)
        # the longest chain of positions, start to end
        depth = {}

        def longest(n):
            k = pos_key(n.fen)
            d = depth.get(k)
            if d is None:
                depth[k] = 1  # (a proof has no cycles; this only guards against a bad file)
                d = 1 + max((longest(c) for _, c in self._kids(n)), default=0) if n.value > self.reach else 1
                depth[k] = d
            return d
        old = sys.getrecursionlimit()
        sys.setrecursionlimit(max(old, 20000))
        try:
            self.levels = max((longest(t) for t in self.tops), default=0)
        finally:
            sys.setrecursionlimit(old)
        self.total = len(self.planned)
        self.emit(plan=self.total, length=self.tree.length,
                  parts=len(self.tops) if self.tree.partial else None)

    def memory_mb(self):
        """About the memory this share holds while it runs, in MB: its proof's index (where each
        position, or each variation of a PGN, starts in the file: read whole), and the positions
        it keeps track of (some 3 KB each)."""
        idx = getattr(self.tree, "index_bytes", None)
        if idx is None:
            try:
                idx = os.path.getsize(self.pgn_path + ".idx")
            except OSError:
                idx = 0
        return idx / 2 ** 20 + len(self.canon) * 3 / 1024

    def _rescore(self, left):
        """The share's claim on AtomicDB's attention when shares compete for it (API calls, and
        room in the queue): the memory finishing it would free, per position it still needs.
        A share that is nearly done, or holds a lot of memory, goes first, so shares finish -
        and let their memory go - one after another rather than all crawling together."""
        self.score = self.memory_mb() / (left + 1)
        self.state["score"] = round(self.score, 3)

    def _progress(self):
        if self.mode == "shorten":
            return self._progress_shorten()
        # positions still needed: the planned ones reachable from the start without passing a solved one
        left, stack, seen = 0, list(self.tops), {pos_key(t.fen) for t in self.tops}
        while stack:
            n = stack.pop()
            k = pos_key(n.fen)
            if k in self.solved:
                continue
            left += 1
            if n.value > self.reach or k in self.split:
                for _, c in self._kids(n):
                    ck = pos_key(c.fen)
                    if ck in self.planned and ck not in seen:
                        seen.add(ck)
                        stack.append(c)
        done = self.total - left
        self._rescore(left)
        req = self.state["requested"]
        now = time.time()
        self.samples = [(t, d) for t, d in self.samples if now - t < 3 * 3600] + [(now, done)]
        eta = None
        t0, d0 = self.samples[0]
        if now - t0 >= 600 and done > d0:  # the pace over the last few hours, once there is some
            eta = (self.total - done) / ((done - d0) / (now - t0))
        return {"done": done, "total": self.total, "sent": self.state["sent"],
                "waiting": sum(1 for k in self.pending if k in req),
                "eta": eta, "mode": self.mode,
                "deferred": self.deferred, "conflicts": len(self.state["conflict"]),
                "root": self.root_status, "queries": self.client.calls,
                "asked": sum(1 for r in req.values() if not r.get("done_t"))}

    def _round(self):
        if self.mode == "shorten":
            return self._round_shorten()
        self.state["rounds"] += 1
        self.emit(phase="checking")
        self.pending = {} if self.dry_run or not self.client.username else self.client.my_queue()
        now = time.time()
        for k, r in self.state["requested"].items():  # requests no longer in the queue have been analysed
            if not r.get("done_t") and k not in self.pending and now - r["t"] > self.min_age:
                r["done_t"] = now
                self.dirty.add(k)
        self.dirty_next, self.to_send, self.deferred, self.splits_now = set(), [], 0, 0
        self.deferred_parents, self.absent, self.to_send_keys = set(), set(), set()
        self.known_deep = 0
        self.seen = {}
        self.root_status = self._visit_all()
        if self.known_deep and not self.dry_run:
            self.log(f"Skipped {self.known_deep} position{'s' if self.known_deep != 1 else ''} AtomicDB has already "
                     f"searched at {self.NODES_PER_REQUEST // 1_000_000}M or more without solving; "
                     "going straight to the moves below.")
        self.dirty = self.dirty_next
        if self.splits_now:
            self.log(f"AtomicDB couldn't solve {self.splits_now} position{'s' if self.splits_now != 1 else ''} "
                     "on its own yet; sending the proof's next positions below "
                     f"{'them' if self.splits_now != 1 else 'it'}.")
        if self.root_status == "solved":
            self.state["finished"] = True
            if self.tree.partial:
                self.log(f"AtomicDB has re-solved all {len(self.tops):,} finished parts of the partial proof. "
                         "The share is complete.")
            else:
                self.log("AtomicDB has re-solved the starting position. The share is complete.")
            return
        mine = sum(1 for k in self.pending if k in self.state["requested"])
        cap = getattr(self.client, "queue_cap", 10000) or 10000
        room = min(self.max_waiting - mine, cap - len(self.pending))  # this share's own, and the account's cap
        self.to_send.sort(key=lambda x: x[2])  # shortest wins first: they unblock their branches soonest
        if self.dry_run:
            self.emit(preview=self._estimate())
            return
        self.room = room
        pace = REQUEST_PACE
        sent, paced = self._send()
        more = len(self.to_send)
        if sent or (paced and more and self.state["rounds"] % 10 == 1):
            if paced:
                why = f" ({more} more wait their turn: {pace.describe()}"
                if pace.searching():
                    why += "; a search working with AtomicDB goes first"
                why += ")."
            elif more:
                why = (f" ({more} more wait their turn: at most {self.max_waiting} of this share's requests "
                       "wait in AtomicDB's queue at once - 'Most waiting at once' under Options).")
            else:
                why = "."
            if sent:
                self.log(f"Queued {sent} position{'s' if sent != 1 else ''}{why}")
            else:
                self.log(f"Waiting for AtomicDB's workers to catch up before sending more{why}")

    # ---- making AtomicDB's mate shorter (mode "shorten")
    #
    # For a position AtomicDB has solved already, with a longer mate than a proof Provari found (Make
    # shorter for AtomicDB). A normal share is done once AtomicDB has solved the position, whatever
    # its mate count; this one is done once AtomicDB's count is no longer than the proof's. AtomicDB's
    # count is its own (a negamax over its analyses), so the share can't set it: it has AtomicDB
    # analyse the proof's line where AtomicDB's count is longer, from the top down while AtomicDB
    # finds as short a win itself, and from the bottom up where it doesn't, asking a position again
    # once everything below it is as short as the proof, so the shorter mate backs up. When nothing
    # more changes, it says how far AtomicDB came.

    SHORT_TRIES = 2   # times a position is asked for again once all below it is as short as the proof
    SHORT_IDLE = 3    # rounds with nothing waiting and nothing to send before it reports where it stands

    def _short_row(self, node):
        """AtomicDB's row for a position, looked up once a round (counts change as analyses back up)."""
        k, rnd = pos_key(node.fen), self.state["rounds"]
        cached = self.rows.get(k)
        if cached is None or cached[1] != rnd:
            self.lookups += 1
            cached = (self.client.query(node.fen), rnd)
            self.rows[k] = cached
        return cached[0]

    def _adb_count(self, fen, row):
        """AtomicDB's mate count for the attacker here (the attacker's moves to come, as provari counts
        them), or None: not won for the attacker, or no count."""
        if row is None:
            return None
        k = pos_key(fen)
        for vk, _, winner, count in adb_findings(fen, row, None)[0]:
            if vk == k:
                return count if winner == ("white" if self.att else "black") else None
        return None

    def _ask(self, node, k, value):
        """Ask AtomicDB to analyse a position: once, then again (up to SHORT_TRIES) when it's still
        longer than the proof though everything the proof plays below it is as short."""
        req = self.state["requested"].get(k)
        if req is None:
            self._schedule(node, "shorten", value=value)
            return
        if not req.get("done_t") or k in self.pending or time.time() - req["done_t"] < self.grace:
            return  # waiting for it, or for its result to back up
        tries = self.state.setdefault("asked_again", {})
        if tries.get(k, 0) >= self.SHORT_TRIES:
            self.state.setdefault("stuck", {})[k] = node.fen
            return
        tries[k] = tries.get(k, 0) + 1
        self._schedule(node, "shorten", value=value, again=True)

    def _short_visit(self, n):
        """The proof's attacker-to-move position n: "good" once AtomicDB's mate count here is no longer
        than the proof's, else "bad" - with what would help queued."""
        k = pos_key(n.fen)
        if k in self.solved:
            return "good"
        if k in self.seen:
            return self.seen[k]
        self.seen[k] = "bad"  # (until shown otherwise: a line back here is no help)
        v = n.value
        a = self._adb_count(n.fen, self._short_row(n))
        if a is not None and a <= v:
            self.solved.add(k)
            self.seen[k] = "good"
            return "good"
        self.bad_now += 1
        kids = self._kids(n)
        if not kids:  # where the proof ends: a tablebase win, or AtomicDB's own verdict
            if proof_note(n.comment) == "outside":
                self.solved.add(k)  # (its count is AtomicDB's own: nothing to make shorter here)
                self.seen[k] = "good"
                return "good"
            self._ask(n, k, v)
            return "bad"
        _, d = kids[0]
        dk = pos_key(d.fen)
        if chess.variant.AtomicBoard(d.fen).is_game_over():  # the proof's move wins at once
            self._ask(n, k, v)
            return "bad"
        da = self._adb_count(d.fen, self._short_row(d))
        if da is not None and da <= d.value:
            self._ask(n, k, v)  # after the proof's move it's as short: this position has to take it up
            return "bad"
        req = self.state["requested"].get(dk)
        if req is None:
            self._ask(d, dk, d.value)  # first, AtomicDB may find as short a win there itself
            return "bad"
        if not req.get("done_t") or dk in self.pending:
            return "bad"  # waiting for it
        # analysed, and still longer than the proof: follow the proof's defences down
        results = [self._short_visit(y) for _, y in self._kids(d)]
        if all(r == "good" for r in results):
            # Everything below is as short as the proof (AtomicDB's row there may not list every
            # reply, so its own count can't show it). Have AtomicDB look again there - if it last
            # looked before all of this was so - and then here, so the shorter mate backs up.
            since = self.state.setdefault("below_ok", {}).setdefault(dk, time.time())
            req, mine = self.state["requested"].get(dk), self.state["requested"].get(k)
            if req["t"] < since:
                self._ask(d, dk, d.value)
            elif self._answered(dk) and (mine is None or mine["t"] < req["done_t"]):
                self._ask(n, k, v)
        else:
            self.state.setdefault("below_ok", {}).pop(dk, None)
        return "bad"

    def _answered(self, k):
        """Whether a request for this position has been analysed, with time for it to back up."""
        req = self.state["requested"].get(k)
        return bool(req and req.get("done_t") and k not in self.pending
                    and time.time() - req["done_t"] >= self.grace)

    def _round_shorten(self):
        self.state["rounds"] += 1
        self.emit(phase="checking")
        self.pending = self.client.my_queue() if self.client.username else {}
        now = time.time()
        for k, r in self.state["requested"].items():
            if not r.get("done_t") and k not in self.pending and now - r["t"] > self.min_age:
                r["done_t"] = now
        self.dirty_next, self.to_send, self.deferred, self.splits_now = set(), [], 0, 0
        self.deferred_parents, self.absent, self.to_send_keys = set(), set(), set()
        self.known_deep, self.seen, self.bad_now = 0, {}, 0
        root = self.tree.root
        self.root_status = self._short_visit(root)
        rk = pos_key(root.fen)
        a = self._adb_count(root.fen, (self.rows.get(rk) or (None,))[0])
        ours = root.value
        before = self.state.get("adb_mate")
        self.state["adb_mate"], self.state["proof_mate"] = a, ours
        if a != before and before is not None:
            self.log(f"AtomicDB's mate here: {before} -> {a if a is not None else 'none'} "
                     f"(Provari's proof: mate in {ours}).")
        if self.root_status == "good":
            self.state["finished"] = True
            self.log(f"Done: AtomicDB now shows mate in {a} here, as short as Provari's proof (mate in {ours}).")
            return
        waiting = sum(1 for r in self.state["requested"].values() if not r.get("done_t"))
        if not self.to_send and not waiting:
            self.state["idle"] = self.state.get("idle", 0) + 1
            if self.state["idle"] >= self.SHORT_IDLE:
                self.state["finished"] = True
                stuck = self.state.get("stuck") or {}
                where = (f" It hasn't taken up the shorter line at {len(stuck)} position"
                         f"{'s' if len(stuck) != 1 else ''}, though everything Provari plays below "
                         f"{'them' if len(stuck) != 1 else 'it'} is as short - for example {next(iter(stuck.values()))}."
                         if stuck else "")
                self.log(f"Stopped making it shorter: AtomicDB still shows mate in "
                         f"{a if a is not None else '(no count)'} here; Provari's proof is mate in {ours}.{where}")
                return
        else:
            self.state["idle"] = 0
        if self.dry_run:
            return
        mine = sum(1 for k in self.pending if k in self.state["requested"])
        cap = getattr(self.client, "queue_cap", 10000) or 10000
        self.room = min(self.max_waiting - mine, cap - len(self.pending))
        self.to_send.sort(key=lambda x: x[2])
        sent, _ = self._send()
        if sent:
            self.log(f"Queued {sent} position{'s' if sent != 1 else ''} where AtomicDB's mate is still "
                     f"longer than the proof's (AtomicDB: {a if a is not None else 'no count'}, proof: {ours}).")

    def _progress_shorten(self):
        good, bad = len(self.solved), getattr(self, "bad_now", 0)
        self._rescore(bad)
        req = self.state["requested"]
        return {"done": good, "total": max(1, good + bad), "sent": self.state["sent"],
                "waiting": sum(1 for k in self.pending if k in req), "eta": None, "mode": self.mode,
                "deferred": 0, "conflicts": 0, "root": self.root_status, "queries": self.client.calls,
                "asked": sum(1 for r in req.values() if not r.get("done_t")),
                "adb_mate": self.state.get("adb_mate"), "proof_mate": self.state.get("proof_mate")}

    def _send(self):
        """Send what's ready (self.to_send, best first), while this share has room and the pace allows.
        Returns (sent, whether the pace held some back). What's sent leaves self.to_send."""
        sent, paced = 0, False
        pace = REQUEST_PACE
        while self.to_send and self.room > 0 and not self.stop_event.is_set():
            key, fen, value, kind = self.to_send[0]
            if (key in self.state["requested"] and key not in self.resend) or key in self.pending \
                    or key in self.solved:
                self.to_send.pop(0)
                continue
            if pace is not None and not pace.take(key, value, priority=pace.level("share"),
                                                  who=id(self), score=self.score):
                paced = True  # the workers are busy enough: the rest wait
                break
            self.to_send.pop(0)
            try:
                self.client.request(fen)
            except AtomicDBError as e:
                if not self._refused(key, fen, e):
                    raise
                continue
            if key in self.resend:
                self.resend.discard(key)
                self.state.setdefault("resent", {})[key] = time.time()
                self.state.setdefault("backing", {})[key] = 0
            self.state["requested"][key] = {"t": time.time(), "fen": fen, "kind": kind, "value": value}
            self.state["sent"] += 1
            self.pending[key] = {"fen": fen}
            self.room -= 1
            sent += 1
        return sent, paced

    TOP_UP = 2.0     # seconds between checks, between rounds, for room to send more
    LOW_ROUND = 5.0  # with the queue low and nothing ready, the next round comes this soon

    def _wait_round(self):
        """Wait for the next round, sending what's ready whenever the pace has room meanwhile; and if
        the queue runs low with nothing ready, start the next round sooner (LOW_ROUND), to find more:
        requests that have finished open up the positions below them."""
        until = time.time() + self.poll
        last_round = time.time()
        while not self.stop_event.is_set() and time.time() < until:
            if self.poke.wait(self.TOP_UP):
                self.poke.clear()
                return
            pace = REQUEST_PACE
            if self.to_send and self.room > 0:
                try:
                    sent, _ = self._send()
                except AtomicDBError:
                    sent = 0
                if sent:
                    self.save()
                    self.log(f"Topped up: queued {sent} more position{'s' if sent != 1 else ''}.")
            elif pace is not None and not self.to_send and pace.low() and time.time() - last_round >= self.LOW_ROUND:
                return  # running low: look for more now

    def _query(self, node, pk=None):
        """AtomicDB's row for a position: asked again only when something below it changed, when a
        request for it finished, or every 30 rounds (others may have solved it meanwhile).  Below a
        position AtomicDB doesn't have at all, nothing is looked up: it won't have those either."""
        k, rnd = pos_key(node.fen), self.state["rounds"]
        if self.dry_run and not self.offline and self.lookups >= self.PREVIEW_LOOKUPS:
            self.offline, self.capped = True, True
            self.capped_at = len(self.to_send)  # what the first round would send, as far as the preview looked
        if self.offline:  # a preview: only what was already looked up, no new lookups
            return (self.rows.get(k) or (None,))[0]
        # (pk: the position this one was reached from this round. A node's own .parent is only the
        # first line the PGN reached it by, which may be another position: see _kids)
        if pk is not None and pk in self.absent and k not in self.dirty:
            self.absent.add(k)
            return None
        cached = self.rows.get(k)
        if cached is None or k in self.dirty or rnd - cached[1] >= 30:
            self.lookups += 1
            cached = (self.client.query(node.fen), rnd)
            self.rows[k] = cached
        if cached[0] is None:
            self.absent.add(k)
        return cached[0]

    def _refused(self, k, fen, e):
        """Whether AtomicDB refused this one position (it calls the FEN invalid), rather than failing as
        a whole: the share then leaves it out and carries on, instead of stopping, and says which."""
        if isinstance(e, AtomicDBAuthError) or adb_transient(e) or "fen" not in str(e).lower():
            return False
        if k not in self.refused:
            self.refused.add(k)
            self.log(f"AtomicDB refused a position ({e}); leaving it out: {fen}")
        return True

    def _schedule(self, node, kind, fen=None, value=None, again=False):
        """Add a position to this round's requests - never one already asked for (unless `again`),
        waiting, or listed."""
        fen = fen or node.fen
        k = pos_key(fen)
        if (k in self.state["requested"] and not again) or k in self.pending or k in self.to_send_keys \
                or k in self.solved:
            return
        if again:
            self.resend.add(k)
        if k in self.refused:
            return
        board = k.split()[0]
        if "K" not in board or "k" not in board:
            return  # the line is over (a king has exploded): nothing for AtomicDB to search
        self.to_send_keys.add(k)
        self.to_send.append((k, fen, node.value if value is None else value, kind))

    def _visit(self, node, parent_row, uci=None, pk=None):
        """A position's state this round ("solved", "waiting", "conflict" or "open"), scheduling the
        requests it needs. Each position is visited once a round, however many lines reach it."""
        k = pos_key(node.fen)
        if k in self.seen:
            return self.seen[k]
        self.seen[k] = "open"  # (a proof has no cycles; this only guards against a bad file)
        result = self._visit_once(node, parent_row, uci, k, pk)
        self.seen[k] = result
        return result

    def _visit_once(self, node, parent_row, uci, k, pk):
        if k in self.solved:
            return "solved"
        board = k.split()[0]
        if "K" not in board or "k" not in board:
            # a king has exploded: the line is over. AtomicDB takes no position without both kings
            # ("invalid fen"), so it is never asked; the attacker's capture won it.
            if ("K" in board) == bool(self.att):
                self.solved.add(k)
                return "solved"
            return "open"
        if k in self.state["conflict"]:
            return "conflict"
        if k in self.pending:
            return "waiting"
        if k in self.refused:
            return "open"
        try:
            row = self._query(node, pk)
        except AtomicDBError as e:
            if not self._refused(k, node.fen, e):
                raise
            return "open"
        status = (row or {}).get("status") or "UNKNOWN"
        if status == self.win:
            self.solved.add(k)
            self.dirty_next.update(self.parents.get(k, ()))
            return "solved"
        if status not in ("UNKNOWN", self.win):
            self.state["conflict"][k] = status
            self.log(f"AtomicDB disagrees with the proof here: {status} at {node.fen}")
            return "conflict"
        req = self.state["requested"].get(k)
        limit = self.reach if self.mode == "bottom" else 10 ** 6
        if node.value <= limit and k not in self.split and req is None \
                and self._searched(row, parent_row, uci) >= self.NODES_PER_REQUEST:
            # AtomicDB has already searched this position at least as hard as a request would (someone
            # asked for it before, maybe long ago) and it's still open: asking again would only repeat
            # that search, so go straight to the proof's moves below it.
            self.split.add(k)
            self._light_ok(k)
            self.known_deep += 1
        if node.value <= limit and k not in self.split:
            if req is None:
                if self._held_back(node, k):
                    self.deferred += 1  # a short defence: its parent's analysis will likely cover it
                    self.deferred_parents.add(pk)
                    return "open"
                self._schedule(node, "position")
                return "open"
            if time.time() - req.get("done_t", time.time()) < self.grace:
                return "open"  # just analysed: give AtomicDB a moment to back the result up
            self.split.add(k)  # analysed and still open: never ask again, try its moves instead
            self._light_ok(k)  # it has been analysed: short defences may follow
            self.splits_now += 1
        # look below: the row's move list says which of the proof's moves are already solved
        moves = {m.get("uci"): m for m in (row or {}).get("moves") or []}
        if k in self.split and row and node.value <= self.reach:
            # AtomicDB analysed this position and still left some defences open. The ones the proof
            # leaves out (they lose at once) have to be solved too before it can close the position,
            # so near the end of the proof queue them now rather than after everything below is solved.
            self._queue_missing(node, row, moves)
        results, kids = [], self._kids(node)
        for cu, c in kids:
            m = moves.get(cu)
            if m and m.get("status") == self.win:
                ck = pos_key(c.fen)
                if ck not in self.solved:
                    self.solved.add(ck)
                    self.dirty_next.add(k)
                results.append("solved")
            else:
                results.append(self._visit(c, row, cu, k))
        heavy = [r for (_, c), r in zip(kids, results) if c.value > self.LIGHT]
        light_open = any(r != "solved" for (_, c), r in zip(kids, results) if c.value <= self.LIGHT)
        if light_open and heavy and all(r == "solved" for r in heavy) and k not in self.light_ok:
            # the long defences are solved: ask AtomicDB about this position itself, which covers the short ones
            if req is None:
                self._schedule(node, "parent")
            elif req.get("done_t") and time.time() - req["done_t"] > self.grace:
                self._light_ok(k)  # it didn't: queue the short ones that are still open
                self.dirty_next.add(k)
        if results and all(r == "solved" for r in results):
            self.dirty_next.add(k)
            # everything below is solved; AtomicDB normally backs the position up by itself
            if k in self.split and (req is None or (req.get("done_t") and time.time() - req["done_t"] > self.grace)):
                # analysed already (by this share or long ago by someone else): what's left are the
                # defences the proof leaves out, not a repeat of the same search
                before = len(self.to_send)
                self._queue_missing(node, row, moves)
                if len(self.to_send) == before and not any(
                        r.get("kind") == "missing" and not r.get("done_t") for r in self.state["requested"].values()):
                    # nothing left to queue below and AtomicDB still hasn't closed it: after a few
                    # rounds, ask for the position once more as a last resort (that makes it look again)
                    wait = self.state.setdefault("backing", {})
                    wait[k] = wait.get(k, 0) + 1
                    resent = self.state.setdefault("resent", {})
                    if wait[k] >= 4 and req is None:
                        self._schedule(node, "backing")
                    elif wait[k] >= 4 and req.get("done_t") and time.time() - resent.get(k, 0) > 6 * 3600:
                        # requested before (when what's below wasn't solved yet), so the request
                        # above won't repeat it: ask once more now that it is - and again only if
                        # it is still open hours later
                        self._schedule(node, "backing", again=True)
            elif req is None:
                wait = self.state.setdefault("backing", {})
                wait[k] = wait.get(k, 0) + 1
                if wait[k] >= 2:
                    self._schedule(node, "backing")
        return "open"

    def _estimate(self):
        """What sharing would take, for both ways of going about it (shown before you start)."""
        secs = self.NODES_PER_REQUEST / self.NPS
        bottom_now = len(self.to_send) if self.mode == "bottom" else None
        top_now = len(self.to_send) if self.mode == "top" else (0 if self.root_status == "solved" else 1)
        if self.capped and self.mode == "top":
            top_now = max(1, self.capped_at)
        deep = self.known_deep
        upper = self.offline
        # bottom-up: the highest positions within reach, one parent request per position whose short
        # defences are held back, and the short defences themselves only if that doesn't cover them
        if self.mode != "bottom":
            saved, was_offline = self.mode, self.offline
            self.mode, self.offline = "bottom", True
            self.dirty_next, self.to_send, self.deferred, self.splits_now = set(), [], 0, 0
            self.deferred_parents, self.to_send_keys = set(), set()
            self.seen = {}
            self._visit_all()
            bottom_now = len(self.to_send)
            self.mode, self.offline = saved, was_offline
            upper = True
        lo = bottom_now + len(self.deferred_parents)
        hi = lo + self.deferred
        return {"root": self.root_status, "levels": self.levels, "total": self.total,
                "bottom": {"now": bottom_now, "low": lo, "high": hi,
                           "worker_hours": (lo * secs / 3600, hi * secs / 3600)},
                "top": {"now": top_now, "high": self.total + self.deferred, "levels": self.levels,
                        "worker_hours": (max(1, top_now) * secs / 3600, (self.total + self.deferred) * secs / 3600),
                        "known_deep": deep, "capped": self.capped},
                "seconds_per_request": secs, "upper": upper}

    @staticmethod
    def _searched(row, parent_row, uci):
        """How many nodes AtomicDB has already spent searching this position, by anyone."""
        n = 0
        a = (row or {}).get("analysis") or {}
        for v in (a.get("budget_nodes"), a.get("nodes")):
            n = max(n, v or 0)
        if (row or {}).get("visits"):
            n = max(n, row.get("nodes") or 0)
        if parent_row and uci:
            for m in parent_row.get("moves") or []:
                if m.get("uci") == uci:
                    n = max(n, m.get("searched_nodes") or 0)
                    break
        return n

    def _held_back(self, node, k):
        """A short defence waits until its parent has been analysed (that often settles it). A
        position lines transpose into has several parents: it waits only while none of them has."""
        parents = self.parents.get(k)
        if not parents or k in self.top_keys or node.value > self.LIGHT or node.turn_before == self.att:
            return False
        return not any(p in self.light_ok for p in parents)

    def _light_ok(self, k):
        if k not in self.light_ok:
            self.light_ok.add(k)
            self.state["light_ok"].append(k)

    def _queue_missing(self, node, row, moves):
        """Last resort for a position whose proof moves are all solved: the defences the proof
        leaves out (they lose at once) may be all AtomicDB still lacks."""
        b = chess.variant.AtomicBoard(node.fen)
        if b.turn == self.att:
            return
        proof_moves = {u for u, _ in self._kids(node)}
        for mv in b.legal_moves:
            if mv.uci() in proof_moves:
                continue
            m = moves.get(mv.uci())
            if m and m.get("status") == self.win:
                continue
            b.push(mv)
            fen = b.fen()
            b.pop()
            self._schedule(node, "missing", fen=fen, value=1)



# -------------------------------------------------------------------------- app

def windows_prefers_dark():
    if not IS_WIN:
        return True
    try:
        import winreg
        key = winreg.OpenKey(winreg.HKEY_CURRENT_USER,
                             r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize")
        return winreg.QueryValueEx(key, "AppsUseLightTheme")[0] == 0
    except Exception:
        return True


def outcome_text(b):
    """Plain-words description of a finished game, or None."""
    if not b.is_game_over():
        return None
    o = b.outcome()
    if o is None:
        return "Game over"
    if o.winner is None:
        if b.is_stalemate():
            return "Stalemate - a draw"
        if b.is_insufficient_material():
            return "Neither side can win - a draw"
        return "Draw"
    w = "White" if o.winner else "Black"
    loser = "Black" if o.winner else "White"
    if b.is_variant_loss() or b.is_variant_win():
        return f"{w} wins - {loser}'s king exploded"
    if b.is_checkmate():
        return f"{w} wins by checkmate"
    return f"{w} wins"


class FillJob(threading.Thread):
    """Fill in mate counts: get AtomicDB to show a mate count ("M12") where it shows only "win".

    AtomicDB closes a line as won when it reaches a position with few enough pieces for its
    tablebases (PIECES), and those know who wins but not how many moves it takes, so the counts
    stop there. This job:
      1. follows AtomicDB's count-less wins from the position down to those tablebase positions
         (on the attacker's turn its count-less winning moves; on the defender's, every reply) - and
         to any other count-less win it doesn't show the way on from (it closes some positions of
         more pieces by tablebase too, listing no moves; and a won position's reply may have no
         entry): those endings are proved locally all the same (see _endings),
      2. has provari prove each of them locally, without tablebases (so all the way to the king
         exploding): first any mate (FIRST seconds, looking for shorter as it goes), then capped
         searches (CAP seconds each), halving the gap between the shortest mate found and the
         longest ruled out, for best play both ways - a search told how long a mate to look for finds
         it far sooner than one that isn't, and takes about as long whatever the cap (one ending:
         no mate in 10 s, then 123, 24, 14 by 60 s; capped at 20, 16, 14, 13, 12: 30-67 s each).
         Several endings are proved at once (WORKERS),
      3. works out every line's mate count from there up, and keeps, wherever the attacker has
         several count-less wins, only the fastest,
      4. asks AtomicDB to analyse every position of the trees that gives - the attacker's move and
         every defence, down to the end, including defences after which the attacker wins at once
         - closest to mate first, skipping those AtomicDB already has a count for, after the
         user has confirmed how many,
      5. and once they are analysed, looks up the position again to see whether its count shows."""

    PIECES = 5           # AtomicDB closes positions of this many pieces or fewer by tablebase
    EXPLORE_MAX = 20000  # positions of AtomicDB's to look at, at most
    FIRST = 30           # provari's time for an ending's first mate (shortening as it goes)
    CAP = 90             # and for each capped search after it (see _prove)
    SECONDS = FIRST      # (for messages)
    WORKERS = max(1, min(4, (os.cpu_count() or 2) // 4))  # endings proved at once
    POLL = 10            # seconds between looks at the queue while requests are out

    def __init__(self, out_q, client, exe, fen, memory_mb=512, max_waiting=1000, pace=None):
        super().__init__(daemon=True)
        self.out_q, self.client, self.exe, self.fen = out_q, client, exe, fen
        self.memory_mb, self.max_waiting, self.pace = memory_mb, max_waiting, pace
        self.stop_ev, self.answered = threading.Event(), threading.Event()
        self.answer = False
        self.rows, self.nodes, self.tb = {}, {}, []
        self.att = None
        self.refused = 0    # requests AtomicDB refused
        self.procs = set()  # provari searches running (killed on Stop)

    # -- talking to the window
    def emit(self, **kw):
        self.out_q.put(kw)

    def log(self, text, tag=None):
        self.emit(log=text, tag=tag)

    def stop(self):
        self.stop_ev.set()
        self.answered.set()
        for proc in list(self.procs):
            try:
                proc.kill()
            except Exception:
                pass

    @property
    def stopped(self):
        return self.stop_ev.is_set()

    # -- AtomicDB
    def _row(self, fen):
        k = pos_key(fen)
        if k not in self.rows:
            self.rows[k] = self.client.query(fen)
        return self.rows[k]

    def _status(self, fen, row):
        """(won for the attacker, AtomicDB's mate count or None) for a position."""
        if row is None:
            return False, None
        k = pos_key(fen)
        side = "white" if self.att else "black"
        for vk, _, winner, count in adb_findings(fen, row, None)[0]:
            if vk == k:
                return winner == side, (count if winner == side else None)
        return False, None

    # -- 1. AtomicDB's count-less lines, down to the tablebase positions
    def _explore(self, root_fen):
        stack = [root_fen]
        while stack and not self.stopped:
            fen = stack.pop()
            k = pos_key(fen)
            if k in self.nodes:
                continue
            if len(self.nodes) >= self.EXPLORE_MAX:
                raise RuntimeError(f"more than {self.EXPLORE_MAX:,} of AtomicDB's positions under it: too big to fill in")
            b = chess.variant.AtomicBoard(fen)
            node = {"fen": fen, "attacker": b.turn == self.att, "kids": [], "count": None, "tb": False,
                    "end": None, "unknown": False}
            self.nodes[k] = node
            if b.is_game_over():
                o = b.outcome()
                node["end"] = 0 if (o and o.winner == self.att) else None
                node["unknown"] = node["end"] is None
                continue
            row = self._row(fen)
            won, count = self._status(fen, row)
            if count is not None:
                node["count"] = count
                continue
            if not won:
                node["unknown"] = True  # AtomicDB doesn't show it won: no count can come from here
                continue
            if len(b.piece_map()) <= self.PIECES:
                node["tb"] = True
                self.tb.append(k)
                continue
            if node["attacker"]:
                ucis = [m["uci"] for m in (row or {}).get("moves") or []
                        if ADB_WIN.get(m.get("status")) == ("white" if self.att else "black") and m.get("mate") is None]
            else:
                ucis = [m.uci() for m in b.legal_moves]
            for u in ucis:
                b.push(chess.Move.from_uci(u))
                node["kids"].append((u, pos_key(b.fen())))
                stack.append(b.fen())
                b.pop()
            if len(self.nodes) % 200 == 0:
                self.emit(phase=f"Exploring AtomicDB's lines: {len(self.nodes):,} positions, "
                                f"{len(self.tb):,} endings so far")

    def _endings(self, root):
        """Count-less wins AtomicDB doesn't show the way on from become endings to prove locally:
        on the attacker's turn, no count-less winning move to follow (or none leading anywhere); on
        the defender's, a reply it doesn't show won. Then only the endings still reached count."""
        changed = True
        while changed:
            changed = False
            for k, n in self.nodes.items():
                if n["tb"] or n["count"] is not None or n["end"] is not None or n["unknown"]:
                    continue
                kids = [self.nodes.get(c) for _, c in n["kids"]]
                if n["attacker"]:
                    blocked = not kids or all(c is None or c["unknown"] for c in kids)
                else:
                    blocked = any(c is None or c["unknown"] for c in kids)
                if blocked:
                    n["tb"], n["kids"] = True, []
                    changed = True
        reached, stack = set(), [root]
        while stack:
            k = stack.pop()
            if k in reached or k not in self.nodes:
                continue
            reached.add(k)
            stack.extend(c for _, c in self.nodes[k]["kids"])
        self.tb = [k for k, n in self.nodes.items() if n["tb"] and k in reached]

    # -- 2. an ending, proved to mate by provari
    def _search(self, fen, pvr, seconds, most=None, shorten=False):
        """One provari search for the attacker's win: its JSON result, or {} (stopped, or failed)."""
        args = [self.exe, "prove", fen, "--attacker", "white" if self.att else "black",
                "--seconds", str(seconds), "--memory", str(self.memory_mb), "--proofs", pvr, "--json"]
        if most:
            args += ["--most", str(most)]
        if shorten:
            args.append("--shorten")
        kw = {"creationflags": 0x08000000} if IS_WIN else {}
        if self.stopped:
            return {}
        proc = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, cwd=APP_DIR, **kw)
        self.procs.add(proc)
        try:
            out, _ = proc.communicate()
        finally:
            self.procs.discard(proc)
        if self.stopped or proc.returncode != 0:
            return {}
        try:
            return json.loads((out.strip().splitlines() or ["{}"])[-1])
        except ValueError:
            return {}

    def _prove(self, fen):
        """(mate in N, [(fen, mate count), ...] every position of its tree) or (None, [])."""
        import tempfile
        import shutil
        tmp = tempfile.mkdtemp(prefix="provari-fill-")
        best, best_pvr = None, None
        try:
            pvr = os.path.join(tmp, "first.pvr")
            res = self._search(fen, pvr, self.FIRST, shorten=True)
            if res.get("found") and os.path.isfile(pvr):
                best, best_pvr = res.get("mate"), pvr
            # the shortest mate lies in [low, best]: halve that gap - a cap that finds a mate brings
            # best down to it; one that doesn't (none, or none in time) rules the cap out
            low = 1
            while best and low < best and not self.stopped:
                cap = (low + best - 1) // 2 if best - low > 1 else low
                pvr = os.path.join(tmp, f"in{cap}.pvr")
                res = self._search(fen, pvr, self.CAP, most=cap)
                if res.get("found") and os.path.isfile(pvr):
                    best, best_pvr = res.get("mate"), pvr
                else:
                    low = cap + 1
            if best is None or self.stopped:
                return None, []
            return best, self._tree(best_pvr, os.path.join(tmp, "p.graph"))
        except (OSError, ValueError) as e:
            self.log(f"provari couldn't prove {fen}: {e}", "err")
            return None, []
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def _tree(self, pvr, graph):
        """Every position of a proof's tree, with its mate count - and the defences it leaves out
        (lost at once), which AtomicDB needs a count for too - but not the ends themselves."""
        kw = {"creationflags": 0x08000000} if IS_WIN else {}
        subprocess.run([self.exe, "line", pvr, "--graph", graph], capture_output=True, cwd=APP_DIR, **kw)
        tree = GraphProof(graph, pvr)
        try:
            found = []
            for i in range(len(tree.starts)):
                pos, _, moves = tree.row(i)
                b = chess.variant.AtomicBoard(pos)
                if b.is_game_over():
                    continue  # the end itself (a king gone): nothing for AtomicDB to analyse
                found.append((pos, tree.value_of(i)))
                if b.turn != self.att:
                    listed = {m[1] for m in moves}
                    for mv in b.legal_moves:  # the defences the proof leaves out: lost at once
                        if mv.uci() not in listed:
                            b.push(mv)
                            if not b.is_game_over():
                                found.append((b.fen(), 1))
                            b.pop()
            return found
        finally:
            tree.close()

    # -- 3. every line's count, and the fastest win wherever there's a choice
    def _counts(self):
        """Every position's mate count with best play, as a function of its key (None: none comes
        out). Worked out bottom-up, again and again until nothing changes, rather than by recursion:
        AtomicDB's lines come back round to positions they have passed (kings walking to and fro),
        and a count worked out while a line was still open came out None for good (a position whose
        every move then had a count was reported stuck). From the ends, counts only ever come down:
        the attacker's position is 1 + its fastest counted move (kept as n["best"]), the defender's
        the longest of its replies once all have one - so a line round in a circle never counts."""
        val, open_ = {}, []
        for k, n in self.nodes.items():
            if n["unknown"]:
                continue
            if n["end"] is not None:
                val[k] = n["end"]
            elif n["count"] is not None:
                val[k] = n["count"]
            elif n["tb"]:
                if n.get("mate") is not None:
                    val[k] = n["mate"]
            else:
                open_.append(k)
        open_.reverse()  # explored from the top down: the deepest first
        changed = True
        while changed and not self.stopped:
            changed = False
            for k in open_:
                n = self.nodes[k]
                if n["attacker"]:
                    vals = [(val[c], u, c) for u, c in n["kids"] if val.get(c) is not None]
                    if not vals:
                        continue
                    best = min(vals)
                    v = best[0] + 1
                else:
                    vals = [val.get(c) for _, c in n["kids"]]
                    if not vals or any(x is None for x in vals):
                        continue
                    best, v = None, max(vals)
                if val.get(k) is None or v < val[k]:
                    val[k] = v
                    if best:
                        n["best"] = best[2]
                    changed = True
        return val.get

    def _stuck(self, k, dtm):
        """(FEN, why) where a line without a count first gets stuck, going down from k."""
        seen = set()
        while k not in seen:
            seen.add(k)
            n = self.nodes.get(k)
            if n is None:
                return "?", "it wasn't reached"
            if n["unknown"] and n["end"] is None and not n["tb"] and n["count"] is None:
                b = chess.variant.AtomicBoard(n["fen"])
                if b.is_game_over():
                    return n["fen"], "the game ends there, but not in the attacker's favour"
                status = (self.rows.get(k) or {}).get("status") or "not in AtomicDB"
                return n["fen"], (f"AtomicDB doesn't show it won (its status: {status}), so no count can come "
                                  "up through it; Prove it, or share a proof of it, first")
            if n["tb"]:
                return n["fen"], f"provari found no mate there within {self.FIRST} s"
            bad = [c for _, c in n["kids"] if dtm(c) is None]
            if not bad:
                return n["fen"], "it has no move AtomicDB shows winning without a count"
            k = bad[0]
        return self.nodes[k]["fen"], ("AtomicDB's count-less wins from there only lead round in a circle back to it; "
                                      "Prove it, or share a proof of it, first")

    def _wanted(self, root):
        """The positions to ask for: (fen, mate count), along the fastest wins and every defence."""
        want, seen = {}, set()
        stack = [root]
        while stack:
            k = stack.pop()
            if k in seen:
                continue
            seen.add(k)
            n = self.nodes[k]
            if n["count"] is not None or n["end"] is not None:
                continue
            if n["tb"]:
                for fen, v in n.get("tree") or []:
                    want.setdefault(pos_key(fen), (fen, v))
                continue
            want.setdefault(k, (n["fen"], n.get("dtm")))
            if n["attacker"]:
                if n.get("best"):
                    stack.append(n["best"])
            else:
                stack.extend(c for _, c in n["kids"])
        return want

    # -- 4. asking AtomicDB, a wave at a time
    TRIES = 2  # times a position is asked for, if AtomicDB still shows no count after analysing it

    def _ply(self, fen, v):
        """Plies to mate with best play. What a position's count rests on is always fewer plies from
        mate: the attacker's fastest move, or every reply of the defender."""
        if v is None:
            return 10 ** 6
        return 2 * v - 1 if (fen.split()[1] == "w") == self.att else 2 * v

    def _send(self, todo):
        """Asks AtomicDB for `todo` [(count, key, fen)] in waves, the positions nearest mate first, each
        wave only once the one before has its counts. AtomicDB works a position's count out when it
        analyses it, from what the positions below have then, and doesn't look at it again: requests
        sent together are analysed in parallel, in any order, so a position analysed before the ones
        below it had their counts kept no count for good (and the root with it). Each wave is looked
        up once analysed; a position still without a count is asked for again (TRIES). Returns how
        many requests were sent."""
        waves = {}
        for v, k, fen in todo:
            waves.setdefault(self._ply(fen, v), []).append((v, k, fen))
        total, sent, done, stuck = len(todo), 0, 0, []
        for wi, ply in enumerate(sorted(waves), 1):
            wave = waves[ply]
            for attempt in range(self.TRIES):
                n, gone = self._send_wave(wave, done, total, wi, len(waves))
                sent += n
                if self.stopped:
                    return sent
                left = []
                for i, (v, k, fen) in enumerate(wave):
                    if self.stopped:
                        return sent
                    if k in gone:
                        continue
                    if i % 50 == 0:
                        self.emit(phase=f"Wave {wi:,} of {len(waves):,}: checking AtomicDB's counts "
                                        f"({i:,} of {len(wave):,})")
                    try:
                        row = self.rows[k] = self.client.query(fen)
                    except AtomicDBError as e:
                        if not adb_transient(e):
                            raise
                        left.append((v, k, fen))
                        continue
                    if self._status(fen, row)[1] is None:
                        left.append((v, k, fen))
                if not left:
                    break
                if attempt + 1 < self.TRIES:
                    self.log(f"Wave {wi} ({ply} plies from mate): AtomicDB shows no count yet for "
                             f"{len(left):,} of {len(wave):,} positions - asking again.")
                wave = left
            else:
                stuck.extend(left)
                self.log(f"Wave {wi} ({ply} plies from mate): AtomicDB still shows no count for {len(left):,} "
                         f"position{'s' if len(left) != 1 else ''} after {self.TRIES} requests, e.g. "
                         f"{left[0][2]} - the positions above them may not get counts either.", "warn")
            done += len(waves[ply])
        if stuck:
            self.log(f"{len(stuck):,} positions never got a count from AtomicDB.", "warn")
        return sent

    def _send_wave(self, wave, done, total, wi, waves):
        """Asks for every position of one wave, at most max_waiting at a time, and waits until AtomicDB
        has analysed them all. Returns (requests sent, keys AtomicDB refused)."""
        todo, sent, waiting, gone = list(wave), 0, set(), set()
        while (todo or waiting) and not self.stopped:
            try:
                pending = self.client.my_queue()
            except AtomicDBError as e:
                if not adb_transient(e):
                    raise
                pending = None
            if pending is not None:
                waiting = {k for k in waiting if k in pending}
                room = self.max_waiting - len(waiting)
                while todo and room > 0 and not self.stopped:
                    v, k, fen = todo[0]
                    if self.pace is not None and not self.pace.take(k, v, priority=self.pace.level("share"),
                                                                   who=id(self), score=1.0):
                        break
                    try:
                        self.client.request(fen)
                    except AtomicDBError as e:
                        if adb_transient(e):
                            break
                        self.refused += 1
                        if self.refused <= 3:
                            self.log(f"AtomicDB refused {fen}: {e}", "warn")
                        gone.add(k)
                        todo.pop(0)
                        continue
                    todo.pop(0)
                    sent += 1
                    room -= 1
                    waiting.add(k)
            got = len(wave) - len(todo) - len(waiting)
            self.emit(phase=f"Wave {wi:,} of {waves:,}: {got:,} of {len(wave):,} analysed, {len(waiting):,} "
                            "waiting in AtomicDB's queue", bar=(done + got, total))
            if todo or waiting:
                self.stop_ev.wait(self.POLL)
        return sent, gone

    def run(self):
        try:
            self._run()
        except AtomicDBAuthError as e:
            self.log(f"AtomicDB sign-in failed: {e}", "err")
            self.emit(done="Sign-in failed")
        except Exception as e:
            self.log(f"Fill in mate counts stopped: {e}", "err")
            self.emit(done=f"Stopped: {e}")

    def _run(self):
        root_fen = self.fen
        rk = pos_key(root_fen)
        row = self.client.query(root_fen)
        status = (row or {}).get("status")
        winner = ADB_WIN.get(status)
        if winner not in ("white", "black"):
            self.emit(done="AtomicDB doesn't show this position won", warn=True)
            return
        self.att = winner == "white"
        side = "White" if self.att else "Black"
        won, count = self._status(root_fen, row)
        if count is not None:
            self.log(f"AtomicDB already shows mate in {count} here.", "good")
            self.emit(done=f"AtomicDB already shows mate in {count}", ok=True)
            return
        self.emit(step=1, phase="Exploring AtomicDB's lines...")
        self._explore(root_fen)
        if self.stopped:
            return self.emit(done="Stopped")
        self._endings(rk)
        unknown = sum(1 for n in self.nodes.values() if n["unknown"])
        self.log(f"AtomicDB: {len(self.nodes):,} position{'s' if len(self.nodes) != 1 else ''} from here without a count, ending in "
                 f"{len(self.tb):,} position{'s' if len(self.tb) != 1 else ''} to prove to mate here"
                 + (f" ({unknown:,} not shown won, which no count can come from)" if unknown else "") + ".")
        from concurrent.futures import ThreadPoolExecutor
        self.emit(step=2, phase=f"Proving {len(self.tb):,} ending{'s' if len(self.tb) != 1 else ''} to mate...",
                  bar=(0, len(self.tb)))
        done = 0
        with ThreadPoolExecutor(max_workers=self.WORKERS) as pool:
            futures = {pool.submit(self._prove, self.nodes[k]["fen"]): k for k in self.tb}
            from concurrent.futures import as_completed
            for f in as_completed(futures):
                n = self.nodes[futures[f]]
                mate, tree = f.result()
                n["mate"], n["tree"] = mate, tree
                done += 1
                if mate is None and not self.stopped:
                    n["unknown"] = True
                    self.log(f"provari found no mate in {self.FIRST} s for {n['fen']}", "warn")
                self.emit(phase=f"Proving the endings to mate: {done:,} of {len(self.tb):,} done",
                          bar=(done, len(self.tb)))
        if self.stopped:
            return self.emit(done="Stopped")
        self.emit(step=3, phase="Working out every line's mate count...")
        dtm = self._counts()
        for k, n in self.nodes.items():
            n["dtm"] = dtm(k)
        total = dtm(rk)
        if total is None:
            where, why = self._stuck(rk, dtm)
            self.emit(done="Stuck: no mate count can be worked out here", warn=True)
            self.log(f"No mate count can be worked out here: a line under it gets stuck at {where} - {why}. "
                     "Nothing was sent.", "err")
            return
        want = self._wanted(rk)
        self.emit(phase=f"Checking which of {len(want):,} positions AtomicDB has a count for...")
        todo = []
        for i, (k, (fen, v)) in enumerate(want.items(), 1):
            if self.stopped:
                return self.emit(done="Stopped")
            if i % 100 == 0:
                self.emit(phase=f"Checking which positions AtomicDB has a count for: {i:,} of {len(want):,}",
                          bar=(i, len(want)))
            _, c = self._status(fen, self._row(fen))
            if c is None or (v is not None and c > v):
                todo.append((v if v is not None else 99, k, fen))
        todo.sort()
        self.log(f"{side} mates in {total} here with best play, as provari works it out. To get AtomicDB to "
                 f"show it: {len(todo):,} positions to ask for (of {len(want):,} in the lines; the rest have "
                 "their counts already).", "good")
        if not todo:
            self.emit(done=f"Nothing to ask for (mate in {total})", ok=True)
            return
        self.emit(confirm={"todo": len(todo), "total": total, "endings": len(self.tb), "side": side})
        self.answered.wait()
        if self.stopped or not self.answer:
            return self.emit(done="Not sent")
        self.emit(step=4, phase=f"Asking AtomicDB for {len(todo):,} positions...", bar=(0, len(todo)))
        sent = self._send(todo)
        if self.stopped:
            return self.emit(done=f"Stopped after {sent:,} requests")
        self.emit(step=5, phase="All analysed: looking the position up again...")
        for _ in range(6):  # (its counts back up as the analyses come in)
            self.stop_ev.wait(20)
            _, c = self._status(root_fen, self.client.query(root_fen))
            if c is not None:
                self.log(f"Done: AtomicDB now shows mate in {c} here (provari: mate in {total}).", "good")
                return self.emit(done=f"Done: AtomicDB shows mate in {c}", ok=True)
        self.log(f"All {len(todo):,} positions are analysed ({sent:,} requests), but AtomicDB still shows no "
                 f"count here yet (provari works out mate in {total}). Look again later; if it still shows none, "
                 "run Fill in mate counts again: it asks only for what's still missing.", "warn")
        self.emit(done="Sent - no count shown yet")


class App:
    FIRST_LABELS = ("Proving current position", "Sharing completed proofs")

    def __init__(self, root):
        global UI_FONT
        self.root = root
        self.runner = Runner()
        self.aux = Runner()          # reading proofs, alongside a search
        self.aux_out, self.aux_err = [], []
        self.sys = SysInfo()
        self.settings = load_json(SETTINGS_FILE, {})
        self.history = load_json(HISTORY_FILE, [])
        if not isinstance(self.history, list):
            self.history = []
        self.current_proof = None
        self.current_run = None
        self.run_started = 0.0
        self.run_budget = 10.0
        self.run_elapsed = 0.0
        self.out_lines, self.err_lines = [], []
        self._fen_lock = False
        self.halfmove, self.fullmove = "0", "1"
        self.rec = None
        self.banner_kind = "info"
        self.chain = None          # state of a "keep looking for shorter wins" search
        self.campaign = None       # a "solve in pieces" campaign under way (PiecesCampaign)
        self.campaign_q = queue.Queue()
        try:  # the moves and variations from last time (deleted only by you)
            self.game = GameModel.from_json(load_json(GAME_FILE, {})) if os.path.isfile(GAME_FILE) \
                else GameModel(START_FEN)
        except Exception:
            self.game = GameModel(START_FEN)
        self.proof_tree, self.pnode, self._proof_cache, self._proof_note = None, None, {}, ""
        self._proof_loading = None
        self.mode = "play"

        if IS_WIN and "Segoe UI Variable Text" in tkfont.families(root):
            UI_FONT = "Segoe UI Variable Text"
        root.title(APP_NAME)
        self._set_icon()
        self.has_sv = self._load_theme()

        s = self.settings
        if s.get("layout_version", 0) < 4:  # first run of the solvedchess-style version: switch to its look
            s.pop("board_theme", None)
            s.pop("theme", None)
        theme = s.get("theme") or "dark"
        self.v_theme = tk.StringVar(value=theme)
        bt = s.get("board_theme", "Solved")
        self.v_board_theme = tk.StringVar(value=bt if bt in BOARD_THEMES else "Solved")
        saved_exe = s.get("exe") or ""
        self.v_exe = tk.StringVar(value=saved_exe if os.path.isfile(saved_exe) else find_provari())
        self.v_seconds = tk.StringVar(value=str(s.get("seconds", 30)))
        self.v_threads = tk.StringVar(value=str(s.get("threads", max(1, self.sys.physical - 1))))
        self.v_memory = tk.StringVar(value=str(s.get("memory", "")))
        self.v_auto = tk.BooleanVar(value=bool(s.get("auto", True)))
        self.v_attacker = tk.StringVar(value=s.get("attacker", "Side to move"))
        self.v_most = tk.StringVar(value=str(s.get("most", "")))
        self.v_shorten = tk.BooleanVar(value=bool(s.get("shorten", False)))
        self.v_unlimited = tk.BooleanVar(value=bool(s.get("unlimited", False)))
        self.last_status = ""
        self.v_use_tb = tk.BooleanVar(value=bool(s.get("use_tb", True)))
        saved_tb = [d for d in (s.get("tb") or "").split(TB_SEP) if d]
        # folders moved or renamed since last time: look for the tablebases again
        self.v_tb = tk.StringVar(value=TB_SEP.join(saved_tb) if saved_tb and all(os.path.isdir(d) for d in saved_tb)
                                 else find_tablebases())
        self.v_side = tk.StringVar(value="w")
        self.v_castle = {k: tk.BooleanVar(value=True) for k in "KQkq"}
        self.v_ep = tk.StringVar(value="-")
        self.v_fen = tk.StringVar()
        self.v_input = tk.StringVar()
        self.v_status = tk.StringVar(value="Ready")
        self.v_elapsed = tk.StringVar(value="")
        self.v_moves = tk.StringVar()
        self.v_proof_label = tk.StringVar(value="No proof loaded yet - solve a position, or open a .pvr file.")
        self.v_cpu_txt = tk.StringVar(value="")
        self.v_ram_txt = tk.StringVar(value="")
        self.v_rec_txt = tk.StringVar(value="")
        self.v_summary = tk.StringVar(value="")
        self.v_game_status = tk.StringVar(value="")
        self.v_settings_open = tk.BooleanVar(value=bool(s.get("settings_open", True)))
        # AtomicDB sharing
        self.v_adb_account, self.v_share_title = tk.StringVar(), tk.StringVar()
        self.v_share_counts, self.v_share_phase = tk.StringVar(), tk.StringVar()
        self.v_adb_reach = tk.StringVar(value=str(s.get("adb_reach", 12)))
        self.v_adb_max = tk.StringVar(value=str(s.get("adb_max", 100)))
        self.v_adb_poll = tk.StringVar(value=str(s.get("adb_poll", 60)))
        self.v_adb_mode = tk.StringVar(value=s.get("adb_mode", "top"))
        # searching with AtomicDB: off unless turned on; partial proofs on
        self.v_adb_ceiling = tk.BooleanVar(value=bool(s.get("adb_ceiling", False)))
        self.v_adb_solve = tk.BooleanVar(value=bool(s.get("adb_solve", False)))
        self.v_adb_partner = tk.BooleanVar(value=bool(s.get("adb_partner", False)))
        # Make shorter for AtomicDB: hidden for now (SHOW_MAKE_SHORTER), and always off while it is
        self.v_adb_shorter = tk.BooleanVar(value=SHOW_MAKE_SHORTER and bool(s.get("adb_shorter", False)))
        self.v_adb_pace = tk.BooleanVar(value=bool(s.get("adb_pace", True)))
        self.v_pieces = tk.BooleanVar(value=bool(s.get("pieces", False)))
        self.v_piece_minutes = tk.StringVar(value=str(s.get("piece_minutes", 20)))
        global REQUEST_PACE
        REQUEST_PACE = RequestPace(self._adb_client)
        REQUEST_PACE.enabled = self.v_adb_pace.get()
        self.v_adb_pace.trace_add("write", lambda *_: setattr(REQUEST_PACE, "enabled", bool(self.v_adb_pace.get())))
        self.v_adb_first = tk.StringVar(value=self.FIRST_LABELS[s.get("adb_first") == "shares"])
        REQUEST_PACE.search_first = s.get("adb_first") != "shares"
        self.v_adb_first.trace_add("write", lambda *_: setattr(
            REQUEST_PACE, "search_first", self.v_adb_first.get() != self.FIRST_LABELS[1]))
        self.v_adb_partner_max = tk.StringVar(value=str(s.get("adb_partner_max", 1000)))
        self.partner = None
        # lookups before a search starts (more follow during it); 2000 was the old default
        lk = str(s.get("adb_lookups", 300))
        self.v_adb_lookups = tk.StringVar(value="300" if lk == "2000" else lk)
        self.live = None
        # partial proofs when a search ends without a win: ask at Stop (the default), always, or never
        pm = s.get("partial_mode") or ("never" if s.get("partial") is False else "ask")
        self.v_partial = tk.StringVar(value={"ask": "Ask when I stop", "always": "Always save",
                                             "never": "Never save"}.get(pm, "Ask when I stop"))
        self.prep_q, self.prep = queue.Queue(), None
        self.share_q, self.shares = queue.Queue(), {}
        self._sharepgn_wait, self._sharepgn_for = [], None
        self.share_proof = s.get("share_proof") if s.get("share_proof") and os.path.isfile(s["share_proof"]) else None
        self.share_list = [p for p in (s.get("share_list") or []) if isinstance(p, str) and os.path.isfile(p)]
        if self.share_proof and self.share_proof not in self.share_list:
            self.share_list.append(self.share_proof)
        saved = cred_load()
        self.adb_user, self.adb_pass = (saved if saved and saved[0] else (None, None))
        self.adb_remembered = bool(saved and saved[0])

        self._build()
        self._adb_refresh_account()
        if self.share_proof:
            self._share_select(self.share_proof)
        else:
            self._share_show_saved()
        self._share_mode_changed()
        self.root.after(1500, self._share_offer_resume)
        self.root.after(5000, self._trim_pgn_cache)
        self.apply_theme()
        self.refresh_position()
        if s.get("proof") and os.path.isfile(s["proof"]):
            self.set_proof(s["proof"])
        self._apply_auto_state()
        self._apply_unlimited_state()
        if self.v_adb_partner.get():
            self._adb_partner_changed()
        self._toggle_settings(self.v_settings_open.get() and not self.compact)
        for v in (self.v_seconds, self.v_threads, self.v_memory, self.v_use_tb, self.v_shorten, self.v_unlimited,
                  self.v_adb_ceiling, self.v_adb_solve, self.v_adb_partner):
            v.trace_add("write", lambda *a: self._update_summary())
        self.v_seconds.trace_add("write", lambda *a: self.update_recommendation())
        root.update_idletasks()
        req_w, req_h = root.winfo_reqwidth(), root.winfo_reqheight()
        m = re.fullmatch(r"(\d+)x(\d+)([+-]-?\d+[+-]-?\d+)?", s.get("geometry") or "")
        if m:  # restore the last window, but never smaller than the layout needs
            w, h = max(int(m.group(1)), req_w), max(int(m.group(2)), req_h)
            root.geometry(f"{w}x{h}{m.group(3) or ''}")
        if (req_h > root.winfo_screenheight() - 80 * self.scale or req_w > root.winfo_screenwidth()) and IS_WIN:
            root.state("zoomed")
        for key, fn in (("<Left>", lambda: self.nav("back")), ("<Right>", lambda: self.nav("fwd")),
                        ("<Home>", lambda: self.nav("start")), ("<End>", lambda: self.nav("end")),
                        ("<Up>", lambda: self.nav("up")), ("<Down>", lambda: self.nav("down")),
                        ("f", self.flip)):
            root.bind_all(key, lambda e, fn=fn: self._key(e, fn))
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        root.after(100, self._poll)
        root.after(300, self._startup_checks)
        root.after(1000, self._sys_tick)

    def _key(self, e, fn):
        w = e.widget
        if isinstance(w, (tk.Entry, ttk.Entry, ttk.Spinbox, ttk.Combobox, tk.Spinbox)):
            return None
        if isinstance(w, tk.Text) and str(w.cget("state")) == "normal":
            return None
        fn()
        return "break"

    # ---- look
    def _set_icon(self):
        ico = os.path.join(APP_DIR, "provari.ico")
        png = os.path.join(APP_DIR, "provari.png")
        try:
            self._icon_img = tk.PhotoImage(file=png)
            if IS_WIN and os.path.exists(ico):
                self.root.iconbitmap(default=ico)
            else:
                self.root.iconphoto(True, self._icon_img)
        except Exception:
            self._icon_img = None

    def _load_theme(self):
        try:
            self.root.tk.call("source", THEME_FILE)
            return True
        except Exception:
            return False

    def apply_theme(self):
        mode = self.v_theme.get() if self.v_theme.get() in PALETTES else "dark"
        st = ttk.Style()
        if self.has_sv:
            st.theme_use(f"sun-valley-{mode}")
        elif "vista" in st.theme_names():
            st.theme_use("vista")
        p = self.pal = PALETTES[mode]
        Tooltip.palette = p
        st.configure(".", background=p["bg"]) if self.has_sv else None
        st.configure("Brand.TLabel", font=(UI_FONT, 15, "bold"), foreground=p["fg"])
        st.configure("BrandAccent.TLabel", font=(UI_FONT, 15, "bold"), foreground=p["accent"])
        st.configure("Sub.TLabel", foreground=p["muted"], font=(UI_FONT, 10))
        st.configure("Hint.TLabel", foreground=p["muted"], font=(UI_FONT, 9))
        st.configure("Section.TLabel", font=(UI_FONT, 11, "bold"))
        st.configure("Stat.TLabel", foreground=p["muted"], font=(UI_FONT, 9))
        st.configure("Summary.TLabel", foreground=p["muted"], font=(UI_FONT, 10))
        st.configure("Rec.TLabel", font=(UI_FONT, 10, "bold"))
        st.configure("StepTodo.TLabel", foreground=p["muted"], font=(UI_FONT, 10))
        st.configure("StepNow.TLabel", foreground=p["accent"], font=(UI_FONT, 10, "bold"))
        st.configure("StepDone.TLabel", foreground=p["good"], font=(UI_FONT, 10))
        st.configure("Pill.TLabel", background=p["soft_bg"], foreground=p["soft_fg"],
                     font=(UI_FONT, 10, "bold"), padding=(10, 4))
        st.configure("Big.Accent.TButton", font=(UI_FONT, 11, "bold"), padding=(18, 6))
        st.configure("Big.TButton", font=(UI_FONT, 11), padding=(12, 6))
        st.configure("Nav.TButton", font=(PIECE_FONT, 13), padding=(6, 3))
        st.configure("Icon.TButton", font=(PIECE_FONT, 13), padding=(8, 4))
        st.configure("Icon.Toggle.TButton", font=(UI_FONT, 10), padding=(10, 5))
        st.configure("Gear.Toggle.TButton", font=(PIECE_FONT, 14), padding=(8, 2))
        st.configure("Tool.Toggle.TButton", font=(PIECE_FONT, 16), padding=(6, 2))
        st.configure("Piece.Toggle.TButton", padding=(3, 3))
        st.configure("Treeview", rowheight=int(26 * self.root.winfo_fpixels("1i") / 96))
        bg = st.lookup(".", "background") or p["bg"]
        self.root.configure(bg=bg)
        for t in [self.log, self.explore_txt] + ([self.fill_log] if getattr(self, "fill_log", None) else []):
            t.configure(bg=p["text_bg"], fg=p["text_fg"], insertbackground=p["text_fg"],
                        selectbackground=p["sel"], selectforeground=p["text_fg"] if mode == "light" else "#fff")
            t.tag_configure("cmd", foreground=p["cmd"])
            t.tag_configure("err", foreground=p["err"])
            t.tag_configure("good", foreground=p["good"], font=(MONO_FONT, 10, "bold"))
            t.tag_configure("head", foreground=p["head"], font=(MONO_FONT, 10, "bold"))
        self.pill.configure(bg=p["soft_bg"], fg=p["soft_fg"])
        self.proof_pill.configure(bg=p["soft_bg"], fg=p["soft_fg"])
        for tx in (self.proof_path_txt, self.proof_opts_txt):
            tx.configure(bg=p["text_bg"], fg=p["fg"], selectbackground=p["sel"])
            tx.tag_configure("num", foreground=p["muted"])
            tx.tag_configure("cur", background=p["soft_bg"], foreground=p["soft_fg"])
            tx.tag_configure("hint", foreground=p["muted"], font=(UI_FONT, 10))
            tx.tag_configure("val", foreground=p["muted"], font=(UI_FONT, 10))
            tx.tag_configure("head", foreground=p["muted"], font=(UI_FONT, 10, "bold"))
            tx.tag_configure("best", foreground=p["good"], font=(UI_FONT, 11, "bold"))
            tx.tag_configure("good", foreground=p["good"], font=(UI_FONT, 11, "bold"))
            tx.tag_configure("warn", foreground=p["head"], font=(UI_FONT, 10))
            tx.tag_configure("opt", font=(UI_FONT, 11, "bold"))
        mt = self.moves_txt
        mt.configure(bg=p["text_bg"], fg=p["fg"], selectbackground=p["sel"])
        mt.tag_configure("num", foreground=p["muted"])
        mt.tag_configure("mv", foreground=p["fg"])
        mt.tag_configure("cur", background=p["soft_bg"], foreground=p["soft_fg"])
        mt.tag_configure("hint", foreground=p["muted"], font=(UI_FONT, 10))
        mt.tag_configure("var", foreground=p["muted"], font=(UI_FONT, 10))
        mt.tag_raise("cur")
        self.board.set_colors(self.v_board_theme.get(), bg)
        self._palette_images(mode)
        self.theme_btn.configure(text="☀  Light" if mode == "dark" else "☾  Dark")
        self.set_banner(self.banner.cget("text"), self.banner_kind, self.banner_detail.cget("text"))
        self._render_moves()
        self._title_bar(mode == "dark")

    def _title_bar(self, dark):
        if not IS_WIN:
            return
        try:
            import ctypes
            self.root.update_idletasks()
            hwnd = ctypes.windll.user32.GetParent(self.root.winfo_id())
            val = ctypes.c_int(1 if dark else 0)
            for attr in (20, 19):  # DWMWA_USE_IMMERSIVE_DARK_MODE (Win11 / older Win10)
                if ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, attr, ctypes.byref(val), ctypes.sizeof(val)) == 0:
                    break
            w, h = self.root.winfo_width(), self.root.winfo_height()
            if w > 1 and self.root.state() == "normal":  # nudge Windows to repaint the title bar
                self.root.geometry(f"{w + 1}x{h}")
                self.root.geometry(f"{w}x{h}")
        except Exception:
            pass

    def _palette_images(self, mode):
        """In dark mode, show palette pieces on light tiles so the black ones stay visible."""
        imgs = getattr(self, "pal_imgs", None)
        if not imgs:
            return
        if mode == "dark" and self.pal_tiles is None:
            self.pal_tiles = {}
            for p, img in imgs.items():
                w, h = img.width(), img.height()
                tile = tk.PhotoImage(width=w, height=h)
                tile.put("#e9d3c1", to=(0, 0, w, h))
                tile.tk.call(tile, "copy", img)  # alpha-blends the piece over the tile
                self.pal_tiles[p] = tile
        use = self.pal_tiles if mode == "dark" else imgs
        for p, b in self.pal_buttons.items():
            b.configure(image=use[p])

    def toggle_theme(self):
        self.v_theme.set("light" if self.v_theme.get() == "dark" else "dark")
        self.apply_theme()
        self.save_settings()

    # ---- layout
    def _text_box(self, parent, height, font=None):
        frame = ttk.Frame(parent)
        frame.rowconfigure(0, weight=1)
        frame.columnconfigure(0, weight=1)
        txt = tk.Text(frame, height=height, wrap="word", font=font or (MONO_FONT, 10), relief="flat",
                      borderwidth=0, padx=10, pady=8, highlightthickness=0)
        txt.grid(row=0, column=0, sticky="nsew")
        sb = ttk.Scrollbar(frame, orient="vertical", command=txt.yview)
        sb.grid(row=0, column=1, sticky="ns")
        txt.configure(yscrollcommand=sb.set, state="disabled")
        return frame, txt

    def _build(self):
        root = self.root
        dpi = root.winfo_fpixels("1i")
        scale = self.scale = dpi / 96
        # Fit the window on the screen, including laptops with 125-150 % display scaling.
        avail = root.winfo_screenheight() / scale - 85          # minus taskbar and title bar
        self.compact = compact = avail < 820
        header_h = 40 if compact else 52
        sq_logical = max(40, min(76, (avail - header_h - 30 - 75) / 8))
        sq = int(sq_logical * scale)
        gap = 8 if compact else 12
        text_lines = 3 if compact else 5
        self.pieces = PieceImages()
        pal_imgs = self.pieces.get(int(min(30, max(22, sq_logical * 0.5)) * scale))

        outer = ttk.Frame(root, padding=(12, 8, 12, 10) if compact else (20, 12, 20, 16))
        outer.pack(fill="both", expand=True)
        outer.columnconfigure(1, weight=1)
        outer.rowconfigure(1, weight=1)

        # ---------------- header: brand + theme switch
        head = ttk.Frame(outer)
        head.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, gap))
        head.columnconfigure(3, weight=1)
        ttk.Label(head, text="provari", style="Brand.TLabel").grid(row=0, column=0, sticky="w")
        ttk.Label(head, text="solver", style="BrandAccent.TLabel").grid(row=0, column=1, sticky="w")
        if not compact:
            ttk.Label(head, text="   Atomic chess  ·  forced wins, found and proven",
                      style="Sub.TLabel").grid(row=0, column=2, sticky="w", pady=(4, 0))
        self.theme_btn = ttk.Button(head, text="", command=self.toggle_theme, width=9)
        self.theme_btn.grid(row=0, column=4, sticky="e")

        # ---------------- left: board, navigation, editor tools
        left = ttk.Frame(outer)
        left.grid(row=1, column=0, sticky="n", padx=(0, gap + 6))
        self.board = BoardView(left, sq, self.pieces, self.user_move, self.board_changed)
        self.board.grid(row=0, column=0, sticky="w")

        nav = ttk.Frame(left)
        nav.grid(row=1, column=0, sticky="ew", pady=(gap, 0))
        self.nav_buttons = []
        for k, (glyph, fn, tip) in enumerate((("⏮", lambda: self.nav("start"), "Start (Home)"),
                                              ("◀", lambda: self.nav("back"), "Back one move (←)"),
                                              ("▶", lambda: self.nav("fwd"), "Forward one move (→)"),
                                              ("⏭", lambda: self.nav("end"), "End of this line (End)\n"
                                               "↑ ↓ switch between variations"))):
            nav.columnconfigure(k, weight=1, uniform="nav")
            b = ttk.Button(nav, text=glyph, style="Nav.TButton", command=fn)
            b.grid(row=0, column=k, sticky="ew", padx=(0, 4))
            Tooltip(b, tip)
            self.nav_buttons.append(b)
        tools = ttk.Frame(nav)
        tools.grid(row=0, column=4, sticky="e", padx=(8, 0))
        for glyph, fn, tip in (("⇅", self.flip, "Flip the board (F)"),
                               ("⎘", self.copy_fen, "Copy this position's FEN"),
                               ("⎗", self.paste_input, "Paste a FEN or moves from the clipboard")):
            b = ttk.Button(tools, text=glyph, style="Icon.TButton", command=fn, width=2)
            b.pack(side="left", padx=(0, 4))
            Tooltip(b, tip)
        self.v_edit = tk.BooleanVar(value=False)
        self.edit_btn = ttk.Checkbutton(tools, text="✎  Edit board", variable=self.v_edit,
                                        style="Icon.Toggle.TButton", command=self._edit_toggled)
        self.edit_btn.pack(side="left")
        Tooltip(self.edit_btn, "Board editor: put any piece on any square, ignoring the rules.\n"
                               "Press Done to play on from the position you set up.")

        # ---------------- right column
        right = ttk.Frame(outer)
        right.grid(row=1, column=1, sticky="nsew")
        right.columnconfigure(0, weight=1)
        right.rowconfigure(5, weight=1)

        # editor panel (only in edit mode; it takes the move list's place)
        ed = self.edit_panel = ttk.Frame(right, style="Card.TFrame", padding=10 if compact else 12)
        pal = ttk.Frame(ed)
        pal.grid(row=0, column=0, sticky="w")
        tool_specs = [("move", "✥", "Move pieces: drag them, or click a piece then a square"),
                      ("erase", "✖", "Erase: click squares to clear them (right-click works too)")]
        for col, (value, glyph, tip) in enumerate(tool_specs):
            b = ttk.Radiobutton(pal, text=glyph, value=value, variable=self.board.tool, style="Tool.Toggle.TButton",
                                command=self._tool_changed, width=2)
            b.grid(row=0, column=col, rowspan=2, sticky="ns", padx=(0, 4))
            Tooltip(b, tip)
        ttk.Separator(pal, orient="vertical").grid(row=0, column=2, rowspan=2, sticky="ns", padx=8)
        self.pal_buttons, self.pal_tiles = {}, None
        self.pal_imgs = pal_imgs
        for row, color in enumerate(("w", "b")):
            for k, letter in enumerate("kqrbnp"):
                piece = letter.upper() if color == "w" else letter
                kw = {"image": pal_imgs[piece]} if pal_imgs else {"text": FILLED[letter], "width": 2}
                b = ttk.Radiobutton(pal, value=piece, variable=self.board.tool, style="Piece.Toggle.TButton",
                                    command=self._tool_changed, **kw)
                b.grid(row=row, column=3 + k, padx=1, pady=1)
                if pal_imgs:
                    self.pal_buttons[piece] = b
                Tooltip(b, f"Place a {'White' if color == 'w' else 'Black'} {PIECE_NAMES[letter].lower()} "
                           "(click a square; click again to remove)")

        pos = ttk.Frame(ed)
        pos.grid(row=0, column=1, sticky="nw", padx=(18, 0))
        ttk.Label(pos, text="To move", style="Stat.TLabel").grid(row=0, column=0, sticky="w")
        seg = ttk.Frame(pos)
        seg.grid(row=1, column=0, sticky="w", pady=(2, 0))
        for value, label in (("w", "White"), ("b", "Black")):
            ttk.Radiobutton(seg, text=label, value=value, variable=self.v_side, style="Toggle.TButton",
                            command=self.board_changed, width=6).pack(side="left", padx=(0, 2))
        cf = ttk.Frame(pos)
        for k, label, tip in (("K", "W O-O", "White may castle kingside"), ("Q", "W O-O-O", "White may castle queenside"),
                              ("k", "B O-O", "Black may castle kingside"), ("q", "B O-O-O", "Black may castle queenside")):
            b = ttk.Checkbutton(cf, text=label, variable=self.v_castle[k], style="Toggle.TButton",
                                command=self.board_changed)
            b.pack(side="left", padx=(0, 2))
            Tooltip(b, tip)
        ttk.Label(pos, text="Castling rights", style="Stat.TLabel").grid(row=2, column=0, columnspan=2, sticky="w", pady=(6, 0))
        cf.grid(row=3, column=0, columnspan=2, sticky="w", pady=(2, 0))
        ttk.Label(pos, text="En passant", style="Stat.TLabel").grid(row=0, column=1, sticky="w", padx=(14, 0))
        ep = ttk.Entry(pos, textvariable=self.v_ep, width=4)
        ep.grid(row=1, column=1, sticky="w", padx=(14, 0), pady=(2, 0))
        ep.bind("<KeyRelease>", lambda e: self.board_changed())
        Tooltip(ep, "The square a pawn can capture en passant on (like e3), or - for none.")
        ed.columnconfigure(1, weight=1)
        bf = ttk.Frame(ed)
        bf.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(gap, 0))
        for i, (label, cmd, style) in enumerate((("Start position", lambda: self._edit_load(START_FEN), "TButton"),
                                                 ("Clear board", self.clear_board, "TButton"),
                                                 ("Cancel", self.cancel_edit, "TButton"),
                                                 ("✔  Done", self.done_edit, "Accent.TButton"))):
            bf.columnconfigure(i, weight=1, uniform="b")
            ttk.Button(bf, text=label, command=cmd, style=style).grid(row=0, column=i, sticky="ew",
                                                                       padx=(0 if i == 0 else 4, 0))

        # input bar: FEN or moves
        bar = ttk.Frame(right)
        bar.grid(row=0, column=0, sticky="ew")
        bar.columnconfigure(0, weight=1)
        self.input_entry = ttk.Entry(bar, textvariable=self.v_input, font=(MONO_FONT, 10))
        self.input_entry.grid(row=0, column=0, sticky="ew")
        self.input_entry.bind("<Return>", lambda e: self.load_input())
        Tooltip(self.input_entry, "Paste a FEN, or a list of moves (like 1. Nf3 f6 2. Ng5), then press Enter.\n"
                                  "The box shows the FEN of the position on the board.")
        ttk.Button(bar, text="Go", command=self.load_input).grid(row=0, column=1, padx=(6, 0))
        ttk.Button(bar, text="Copy", command=self.copy_fen).grid(row=0, column=2, padx=(4, 0))

        # tool card: prove + settings
        card = ttk.Frame(right, style="Card.TFrame", padding=10 if compact else 12)
        card.grid(row=1, column=0, sticky="ew", pady=(gap, 0))
        card.columnconfigure(0, weight=1)
        tb = ttk.Frame(card)
        tb.grid(row=0, column=0, sticky="ew")
        tb.columnconfigure(1, weight=1)
        self.pill = tk.Label(tb, text="Prove", font=(UI_FONT, 10, "bold"), padx=12, pady=4)
        self.pill.grid(row=0, column=0, sticky="w")
        ttk.Label(tb, textvariable=self.v_summary, style="Summary.TLabel").grid(row=0, column=1, sticky="w", padx=10)
        self.btn_solve = ttk.Button(tb, text="▶  Prove", style="Big.Accent.TButton", command=self.solve)
        self.btn_solve.grid(row=0, column=2, sticky="e")
        Tooltip(self.btn_solve, "Search the position on the board for a forced win, and prove it.")
        self.btn_stop = ttk.Button(tb, text="■", style="Big.TButton", command=self.stop, state="disabled", width=3)
        self.btn_stop.grid(row=0, column=3, sticky="e", padx=(6, 0))
        Tooltip(self.btn_stop, "Stop the search")
        self.gear = ttk.Checkbutton(tb, text="⚙", style="Gear.Toggle.TButton", variable=self.v_settings_open,
                                    command=lambda: self._toggle_settings(self.v_settings_open.get()))
        self.gear.grid(row=0, column=4, sticky="e", padx=(6, 0))
        Tooltip(self.gear, "Show or hide the search settings")

        sp = self.settings_panel = ttk.Frame(card)
        sp.columnconfigure(5, weight=1)
        ttk.Separator(sp).grid(row=0, column=0, columnspan=6, sticky="ew", pady=(10, 4))
        self.sp_time = self._field(sp, 1, 0, "Time (s)", self.v_seconds, 6, 10,
                                   "How long to search. Hard positions can need minutes.")
        ttk.Label(sp, text="Win for").grid(row=1, column=2, sticky="w", pady=(8, 0))
        att = ttk.Combobox(sp, textvariable=self.v_attacker, values=["Side to move", "White", "Black"],
                           state="readonly", width=12)
        att.grid(row=1, column=3, sticky="w", padx=(6, 18), pady=(8, 0))
        self._field(sp, 1, 4, "Max moves", self.v_most, 5, 1,
                    "Only accept wins in at most this many moves. Leave blank for any length.", last=True)
        self.sp_threads = self._field(sp, 2, 0, "Threads", self.v_threads, 6, 1, "CPU threads to search with.")
        self.sp_memory = self._field(sp, 2, 2, "Memory (MB)", self.v_memory, 8, 256,
                                     "Memory for the search. If it fills up, the search stops.")
        auto = ttk.Checkbutton(sp, text="Use recommended", variable=self.v_auto, style="Switch.TCheckbutton",
                               command=self._apply_auto_state)
        auto.grid(row=2, column=4, columnspan=2, sticky="w", pady=(8, 0))
        Tooltip(auto, "Keep Threads and Memory at the values recommended for this PC (below).\n"
                      "Turn off to type your own.")
        opts = ttk.Frame(sp)
        opts.grid(row=3, column=0, columnspan=6, sticky="ew", pady=(10, 0))
        opts.columnconfigure(3, weight=1)
        nl = ttk.Checkbutton(opts, text="No time limit", variable=self.v_unlimited, style="Switch.TCheckbutton",
                             command=self._apply_unlimited_state)
        nl.grid(row=0, column=0, sticky="w", padx=(0, 16))
        Tooltip(nl, "Keep searching until provari finds a win, proves there is none, or fills its memory - "
                    "or until you press Stop.\nThe PC is kept awake while it runs.\n\nStopping by hand ends the "
                    "search without a proof, except for wins already found.")
        sh = ttk.Checkbutton(opts, text="Keep looking for shorter wins", variable=self.v_shorten,
                             style="Switch.TCheckbutton")
        sh.grid(row=0, column=1, sticky="w", padx=(0, 16))
        self.sw_shorten = sh
        Tooltip(sh, "After finding a win, keep searching for a shorter one.\n\n"
                    "With a time limit, provari does this within the time and saves the shortest win at the end.\n"
                    "With no time limit, every shorter win is saved as soon as it is found, and the search goes on "
                    "until no shorter win exists (proven) or you press Stop.")
        tbs = ttk.Checkbutton(opts, text="Tablebases", variable=self.v_use_tb, style="Switch.TCheckbutton")
        tbs.grid(row=0, column=2, sticky="w")
        Tooltip(tbs, lambda: "Endgame tables (.atbw files) - they make endings much faster.\n" + (self.v_tb.get() or ""))
        ceil = ttk.Checkbutton(opts, text="Use AtomicDB to determine ceiling", variable=self.v_adb_ceiling,
                               style="Switch.TCheckbutton")
        ceil.grid(row=1, column=0, columnspan=2, sticky="w", pady=(8, 0))
        self.sw_adb_ceiling = ceil
        Tooltip(ceil, "Before searching, ask AtomicDB whether it already knows a win from this position.\n"
                      "If it does, provari only looks for wins at least that short (Max moves), which is\n"
                      "usually much faster. Max moves you set yourself still applies if it's lower.")
        solve = ttk.Checkbutton(opts, text="Solve using AtomicDB", variable=self.v_adb_solve,
                                style="Switch.TCheckbutton")
        self.sw_adb_solve = solve
        partner = ttk.Checkbutton(opts, text="Work with AtomicDB", variable=self.v_adb_partner,
                                  style="Switch.TCheckbutton", command=self._adb_partner_changed)
        partner.grid(row=1, column=3, sticky="w", pady=(8, 0))
        Tooltip(partner, "For positions a bit too hard for provari alone: provari searches with AtomicDB as a "
                         "partner.\nEverything 'Solve using AtomicDB' does, and besides, the positions on the line "
                         "provari is working on, and the\nreplies AtomicDB never looked into there, go to "
                         "AtomicDB's workers; whatever they solve reaches\nprovari at once. When provari finds the win, it "
                         "is shared with AtomicDB (top-down), so that\nAtomicDB re-solves the position itself.\n\n"
                         "Best with no time limit. Needs your AtomicDB account (AtomicDB tab) and the provari\n"
                         "that comes with this app. At most 1,000 requests wait at a time (AtomicDB tab, Options).")
        solve.grid(row=1, column=2, sticky="w", pady=(8, 0), padx=(0, 16))
        shorter = ttk.Checkbutton(opts, text="Make shorter for AtomicDB", variable=self.v_adb_shorter,
                                  style="Switch.TCheckbutton")
        if SHOW_MAKE_SHORTER:
            shorter.grid(row=3, column=0, columnspan=2, sticky="w", pady=(8, 0))
        Tooltip(shorter, "For a position AtomicDB has already solved, to find it a shorter mate.\n"
                         "Prove then asks AtomicDB for its mate count here and searches only for wins at least one\n"
                         "move shorter, with AtomicDB as a partner (Work with AtomicDB: its solved positions help).\n"
                         "Each shorter win is saved, and the search goes on for shorter still until you press Stop\n"
                         "(or provari proves none exists).\n\n"
                         "Then the shortest proof is shared so that AtomicDB takes up its shorter mate: wherever\n"
                         "AtomicDB's own count is longer along the proof's line, those positions go to its workers,\n"
                         "until AtomicDB shows the proof's mate (or stops coming closer - the AtomicDB tab says how\n"
                         "far it came). No time limit; Solve in pieces is not used. Needs your AtomicDB account.")
        pieces = ttk.Checkbutton(opts, text="Solve in pieces", variable=self.v_pieces,
                                 style="Switch.TCheckbutton")
        pieces.grid(row=2, column=0, sticky="w", pady=(8, 0))
        pm = ttk.Frame(opts)
        pm.grid(row=2, column=1, columnspan=3, sticky="w", pady=(8, 0), padx=(18, 0))
        ttk.Label(pm, text="Search each piece for up to").pack(side="left")
        pms = ttk.Spinbox(pm, textvariable=self.v_piece_minutes, from_=1, to=600, width=5)
        pms.pack(side="left", padx=(6, 4))
        ttk.Label(pm, text="minutes before splitting it").pack(side="left")
        tip = ("For positions too big for one search on this PC. provari searches the position for a while;\n"
               "if it doesn't win, its partial proof shows the move it was working on and the replies it had\n"
               "already proven. The replies left become pieces, each searched on its own with all the memory\n"
               "(and split again if it's still too big). A piece won is shared with AtomicDB at once and\n"
               "handed to the searches above it, so once all of a position's pieces are won, its own search\n"
               "only needs the top of the tree. If provari proves a piece can't be won, the move above it\n"
               "is dropped and another is searched.\n\n"
               "The starting position is split after the minutes set (or when its memory fills); pieces\n"
               "below it search for up to 4x as long, in one go, unless their memory fills first.\n\n"
               "Best together with Work with AtomicDB. Stop pauses it; Solve on the same position carries on.\n"
               "Needs the provari that comes with this app.")
        Tooltip(pieces, tip)
        Tooltip(pms, tip)
        Tooltip(solve, lambda: "provari takes the positions AtomicDB already declares won as true, and stops "
                               "searching\nwherever a line reaches one, so lines AtomicDB has solved cost nothing.\n"
                               f"It looks up {self.v_adb_lookups.get()} positions near this one first (set on the "
                               "AtomicDB tab), then keeps\nlooking up the positions on the line the search is "
                               "working on, while it runs.\n\nThe proof then rests on AtomicDB's verdicts - made "
                               "to help AtomicDB close positions:\nshare it with AtomicDB afterwards. Needs the "
                               "provari that comes with this app.")

        ttk.Separator(sp).grid(row=4, column=0, columnspan=6, sticky="ew", pady=(10, 8))
        pc = ttk.Frame(sp)
        pc.grid(row=5, column=0, columnspan=6, sticky="ew")
        pc.columnconfigure(1, weight=1)
        pc.columnconfigure(4, weight=1)
        ttk.Label(pc, text="This PC", style="Section.TLabel").grid(row=0, column=0, sticky="w")
        cores_txt = f"{self.sys.cpu_name}  ·  {self.sys.physical} cores / {self.sys.logical} threads"
        total, _ = self.sys.memory()
        if total:
            cores_txt += f"  ·  {total / 1024:.0f} GB RAM"
        ttk.Label(pc, text=cores_txt, style="Stat.TLabel").grid(row=0, column=1, columnspan=5, sticky="w", padx=(10, 0))
        ttk.Label(pc, text="CPU", style="Stat.TLabel").grid(row=1, column=0, sticky="w", pady=(6, 0))
        self.cpu_bar = ttk.Progressbar(pc, maximum=100)
        self.cpu_bar.grid(row=1, column=1, sticky="ew", padx=(10, 8), pady=(6, 0))
        ttk.Label(pc, textvariable=self.v_cpu_txt, style="Stat.TLabel", width=10).grid(row=1, column=2, sticky="w", pady=(6, 0))
        ttk.Label(pc, text="RAM", style="Stat.TLabel").grid(row=1, column=3, sticky="w", padx=(8, 0), pady=(6, 0))
        self.ram_bar = ttk.Progressbar(pc, maximum=100)
        self.ram_bar.grid(row=1, column=4, sticky="ew", padx=(10, 8), pady=(6, 0))
        ttk.Label(pc, textvariable=self.v_ram_txt, style="Stat.TLabel", width=14).grid(row=1, column=5, sticky="w", pady=(6, 0))
        recf = ttk.Frame(pc)
        recf.grid(row=2, column=0, columnspan=6, sticky="ew", pady=(8, 0))
        recf.columnconfigure(1, weight=1)
        ttk.Label(recf, text="Recommended", style="Stat.TLabel").grid(row=0, column=0, sticky="w")
        rec_lbl = ttk.Label(recf, textvariable=self.v_rec_txt, style="Rec.TLabel")
        rec_lbl.grid(row=0, column=1, sticky="w", padx=(10, 0))
        why = ttk.Label(recf, text="ⓘ Why?", style="Stat.TLabel", cursor="question_arrow")
        why.grid(row=0, column=2, sticky="e", padx=(0, 8))
        Tooltip(why, lambda: self.rec[2] if self.rec else "")
        Tooltip(rec_lbl, lambda: self.rec[2] if self.rec else "")
        self.btn_apply = ttk.Button(recf, text="Apply", command=self.apply_recommendation)
        self.btn_apply.grid(row=0, column=3, sticky="e")

        # progress + result banner
        act = ttk.Frame(right)
        act.grid(row=2, column=0, sticky="ew", pady=(gap, 0))
        act.columnconfigure(1, weight=1)
        ttk.Label(act, textvariable=self.v_elapsed, style="Stat.TLabel", width=12).grid(row=0, column=0, sticky="w")
        self.progress = ttk.Progressbar(act, mode="determinate", maximum=1000)
        self.progress.grid(row=0, column=1, sticky="ew")
        self.status_lbl = ttk.Label(act, textvariable=self.v_status, style="Stat.TLabel", font=(MONO_FONT, 9))
        self.status_lbl.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(2, 0))

        self.banner_box = tk.Frame(right, highlightthickness=0, bd=0)
        self.banner_box.grid(row=3, column=0, sticky="ew", pady=(gap - 4, 0))
        self.banner_box.columnconfigure(1, weight=1)
        self.banner_stripe = tk.Frame(self.banner_box, width=4)
        self.banner_stripe.grid(row=0, column=0, rowspan=2, sticky="ns")
        self.banner = tk.Label(self.banner_box, text="Play moves on the board, then press Prove.",
                               font=(UI_FONT, 12, "bold"), anchor="w", padx=14, pady=8, justify="left")
        self.banner.grid(row=0, column=1, sticky="ew")
        self.banner_detail = tk.Label(self.banner_box, text="", font=(MONO_FONT, 10), anchor="w", padx=14,
                                      justify="left")
        self.banner_explore = ttk.Button(self.banner_box, text="♞  Explore on board", style="Accent.TButton",
                                         command=self.explore_on_board)
        Tooltip(self.banner_explore, "Step through the proof on the board: every defence and the winning reply.")
        self.banner_box.bind("<Configure>", lambda e: (self.banner.configure(wraplength=max(200, e.width - 40)),
                                                       self.banner_detail.configure(wraplength=max(200, e.width - 40))))

        # move history
        mv = self.moves_panel = ttk.Frame(right, style="Card.TFrame", padding=(10, 8))
        mv.grid(row=4, column=0, sticky="ew", pady=(gap, 0))
        mv.columnconfigure(1, weight=1)
        ttk.Label(mv, text="Moves     ", style="Section.TLabel").grid(row=0, column=0, sticky="w")
        ttk.Label(mv, textvariable=self.v_game_status, style="Stat.TLabel").grid(row=0, column=1, sticky="e", padx=8)
        ng = ttk.Button(mv, text="⟲  New game", command=self.new_game_clicked)
        ng.grid(row=0, column=2, sticky="e")
        Tooltip(ng, "Start over from the starting position (deletes all moves and variations).")
        box, self.moves_txt = self._text_box(mv, 2 if compact else 3, font=(UI_FONT, 11))
        box.grid(row=1, column=0, columnspan=3, sticky="ew", pady=(4, 0))
        self.moves_txt.configure(cursor="arrow", padx=4, pady=4, spacing1=2, spacing3=2)
        self.moves_txt.tag_bind("mv", "<Button-1>", self._moves_click)
        self.moves_txt.tag_bind("mv", "<Button-3>", self._moves_menu)
        self.moves_txt.tag_bind("mv", "<Enter>", lambda e: self.moves_txt.configure(cursor="hand2"))
        self.moves_txt.tag_bind("mv", "<Leave>", lambda e: self.moves_txt.configure(cursor="arrow"))
        info = ttk.Label(mv, text="  \u24D8", style="Stat.TLabel", cursor="question_arrow")
        info.grid(row=0, column=0, sticky="e")
        Tooltip(info, "Click a move to go there. Right-click a move to delete it or make it the main line.\n"
                    "Playing a different move from an earlier position adds a variation (in brackets).")

        # proof explorer (replaces the move list while exploring a proof)
        self.v_proof_title = tk.StringVar()
        pp = self.proof_panel = ttk.Frame(right, style="Card.TFrame", padding=(10, 8))
        pp.columnconfigure(1, weight=1)
        self.proof_pill = tk.Label(pp, text="Proof explorer", font=(UI_FONT, 10, "bold"), padx=10, pady=2)
        self.proof_pill.grid(row=0, column=0, sticky="w")
        ttk.Label(pp, textvariable=self.v_proof_title, style="Stat.TLabel").grid(row=0, column=1, sticky="w", padx=8)
        addb = ttk.Button(pp, text="+ Add line to my moves", command=self.proof_to_game)
        addb.grid(row=0, column=2, sticky="e")
        shb = ttk.Button(pp, text="\u21EA  Share with AtomicDB", command=self.share_current_proof)
        shb.grid(row=0, column=4, sticky="e", padx=(6, 0))
        Tooltip(addb, "Copy the moves from the start of the proof to here into your move list.")
        ttk.Button(pp, text="✕  Close", command=self.close_proof).grid(row=0, column=5, sticky="e", padx=(6, 0))
        box, self.proof_path_txt = self._text_box(pp, 2, font=(UI_FONT, 11))
        box.grid(row=1, column=0, columnspan=6, sticky="ew", pady=(6, 0))
        self.proof_path_txt.configure(cursor="arrow", padx=4, pady=2, spacing1=2, spacing3=2)
        self.proof_path_txt.tag_bind("mv", "<Button-1>",
                                     lambda e: self._proof_click(e, self.proof_path_txt, "_ptag_nodes"))
        box, self.proof_opts_txt = self._text_box(pp, 4 if compact else 6, font=(UI_FONT, 11))
        box.grid(row=2, column=0, columnspan=6, sticky="ew", pady=(6, 0))
        self.proof_opts_txt.configure(cursor="arrow", padx=4, pady=2, spacing1=3, spacing3=3)
        for tg in ("opt", "val"):
            self.proof_opts_txt.tag_bind(tg, "<Button-1>",
                                         lambda e: self._proof_click(e, self.proof_opts_txt, "_otag_nodes"))
            self.proof_opts_txt.tag_bind(tg, "<Enter>", lambda e: self.proof_opts_txt.configure(cursor="hand2"))
            self.proof_opts_txt.tag_bind(tg, "<Leave>", lambda e: self.proof_opts_txt.configure(cursor="arrow"))

        nb = ttk.Notebook(right)
        nb.grid(row=5, column=0, sticky="nsew", pady=(gap, 0))
        self.nb = nb

        # Output tab
        tab_out = ttk.Frame(nb, padding=8)
        nb.add(tab_out, text="  Output  ")
        tab_out.rowconfigure(0, weight=1)
        tab_out.columnconfigure(0, weight=1)
        box, self.log = self._text_box(tab_out, text_lines)
        box.grid(row=0, column=0, sticky="nsew")
        lb = ttk.Frame(tab_out)
        lb.grid(row=1, column=0, sticky="ew", pady=(8, 0))
        ttk.Button(lb, text="Clear", command=self.clear_log).pack(side="left")
        ttk.Button(lb, text="Copy all", command=self.copy_log).pack(side="left", padx=4)
        ttk.Button(lb, text="Open Proofs folder", command=self.open_proofs).pack(side="right")

        # Proof tab
        tab_pf = ttk.Frame(nb, padding=8)
        nb.add(tab_pf, text="  Proof  ")
        tab_pf.columnconfigure(0, weight=1)
        tab_pf.rowconfigure(3, weight=1)
        if not compact:
            ttk.Label(tab_pf, textvariable=self.v_proof_label, style="Hint.TLabel").grid(row=0, column=0, sticky="w")
        pb = ttk.Frame(tab_pf)
        pb.grid(row=1, column=0, sticky="ew", pady=(0 if compact else 8, 0))
        ttk.Button(pb, text="Open proof file...", command=self.open_proof).pack(side="left")
        self.btn_check = ttk.Button(pb, text="✔  Verify proof", command=self.check_proof)
        self.btn_check.pack(side="left", padx=6)
        Tooltip(self.btn_check, "Runs provari's independent checker on the proof.")
        self.btn_board = ttk.Button(pb, text="♞  Explore on board", style="Accent.TButton",
                                    command=self.explore_on_board)
        self.btn_board.pack(side="left", padx=(0, 6))
        b = ttk.Button(pb, text="\u21EA  Share with AtomicDB", command=self.share_current_proof)
        b.pack(side="left", padx=(0, 6))
        Tooltip(b, "Help AtomicDB re-solve this proof's position: it is told which lines to look at, a few at a time.")
        self.btn_pgn = ttk.Button(pb, text="Export PGN...", command=self.export_pgn)
        self.btn_pgn.pack(side="left")
        mvf = ttk.Frame(tab_pf)
        mvf.grid(row=2, column=0, sticky="ew", pady=(gap - 4, gap - 6))
        mvf.columnconfigure(1, weight=1)
        ttk.Label(mvf, text="After moves").grid(row=0, column=0, sticky="w")
        me = ttk.Entry(mvf, textvariable=self.v_moves, font=(MONO_FONT, 10))
        me.grid(row=0, column=1, sticky="ew", padx=6)
        me.bind("<Return>", lambda e: self.explore())
        ttk.Button(mvf, text="Show", command=self.explore).grid(row=0, column=2)
        ttk.Button(mvf, text="← Back", command=self.explore_back).grid(row=0, column=3, padx=4)
        ttk.Button(mvf, text="Root", command=self.explore_root).grid(row=0, column=4)
        box, self.explore_txt = self._text_box(tab_pf, 3)
        box.grid(row=3, column=0, sticky="nsew")
        self.explore_txt.configure(cursor="hand2")
        self.explore_txt.bind("<Double-Button-1>", self._explore_dclick)
        if compact:
            Tooltip(pb, lambda: self.v_proof_label.get())
            Tooltip(self.explore_txt, "Double-click any move to follow it.")
        else:
            ttk.Label(tab_pf, text="Tip: double-click any move in the text to follow it.", style="Hint.TLabel").grid(
                row=4, column=0, sticky="w", pady=(6, 0))

        # Runs tab (history of searches)
        tab_h = ttk.Frame(nb, padding=8)
        nb.add(tab_h, text="  Runs  ")
        tab_h.rowconfigure(0, weight=1)
        tab_h.columnconfigure(0, weight=1)
        self.hist = ttk.Treeview(tab_h, columns=("when", "result", "fen"), show="headings", height=3 if compact else 4)
        for col, w, label in (("when", 140, "When"), ("result", 260, "Result"), ("fen", 360, "Position")):
            self.hist.heading(col, text=label, anchor="w")
            self.hist.column(col, width=w, stretch=(col == "fen"))
        self.hist.grid(row=0, column=0, sticky="nsew")
        hs = ttk.Scrollbar(tab_h, orient="vertical", command=self.hist.yview)
        hs.grid(row=0, column=1, sticky="ns")
        self.hist.configure(yscrollcommand=hs.set)
        self.hist.bind("<Double-1>", self._hist_open)
        hb = ttk.Frame(tab_h)
        hb.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(8, 0))
        ttk.Label(hb, text="Double-click a row to load its position (and proof).", style="Hint.TLabel").pack(side="left")
        ttk.Button(hb, text="Clear list", command=self.clear_history).pack(side="right")
        self._refresh_history()

        # Queue tab: positions solved one after another, unattended
        tab_q = ttk.Frame(nb, padding=8)
        nb.add(tab_q, text="  Queue  ")
        tab_q.rowconfigure(1, weight=1)
        tab_q.columnconfigure(0, weight=1)
        ttk.Label(tab_q, text="Positions solved one after another with the settings on the left (Solve in pieces, "
                              "Work with AtomicDB...), each win shared with AtomicDB. Leave it running overnight.",
                  style="Hint.TLabel", wraplength=700, justify="left").grid(row=0, column=0, columnspan=2,
                                                                           sticky="w", pady=(0, 6))
        self.qtree = ttk.Treeview(tab_q, columns=("n", "status", "finished", "fen"), show="headings", height=4)
        for col, w, label in (("n", 36, "#"), ("status", 260, "Status"), ("finished", 90, "Finished"),
                              ("fen", 380, "Position")):
            self.qtree.heading(col, text=label, anchor="w")
            self.qtree.column(col, width=w, stretch=(col == "fen"))
        self.qtree.grid(row=1, column=0, sticky="nsew")
        qs = ttk.Scrollbar(tab_q, orient="vertical", command=self.qtree.yview)
        qs.grid(row=1, column=1, sticky="ns")
        self.qtree.configure(yscrollcommand=qs.set)
        self.qtree.bind("<Double-1>", self.queue_open)
        qb = ttk.Frame(tab_q)
        qb.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(8, 0))
        ttk.Button(qb, text="Add this position", command=self.queue_add_current).pack(side="left")
        ttk.Button(qb, text="Add FENs...", command=self.queue_add_many).pack(side="left", padx=(6, 0))
        ttk.Button(qb, text="Remove", command=self.queue_remove).pack(side="left", padx=(6, 0))
        ttk.Button(qb, text="Clear finished", command=self.queue_clear_done).pack(side="left", padx=(6, 0))
        sb = ttk.Button(qb, text="Show on board", command=self.queue_open)
        sb.pack(side="left", padx=(6, 0))
        Tooltip(sb, "Load the selected position on the board, with its proof if it has one.\n"
                    "(Double-clicking a row does the same.)")
        self.btn_queue = ttk.Button(qb, text="Start queue", style="Accent.TButton", command=self.queue_toggle)
        self.btn_queue.pack(side="right")
        self.queue = load_json(QUEUE_FILE, [])
        for item in self.queue:
            if item.get("status") == "running":
                item["status"] = "waiting"  # the app was closed during it: it starts again
        self.queue_running = False
        self._refresh_queue()

        # Settings tab
        tab_s = ttk.Frame(nb, padding=10)
        nb.add(tab_s, text="  Settings  ")
        tab_s.columnconfigure(0, weight=1)
        exe_row = ttk.Frame(tab_s)
        exe_row.grid(row=0, column=0, sticky="ew")
        ttk.Label(exe_row, text="provari program").pack(side="left")
        ttk.Button(exe_row, text="Auto-detect", command=self.autodetect).pack(side="right", padx=(4, 0))
        ttk.Button(exe_row, text="Browse...", command=self.browse_exe).pack(side="right")
        ttk.Entry(exe_row, textvariable=self.v_exe).pack(side="left", fill="x", expand=True, padx=8)
        tb_row = ttk.Frame(tab_s)
        tb_row.grid(row=1, column=0, sticky="ew", pady=(8, 0))
        ttk.Label(tb_row, text="Tablebases").pack(side="left")
        ttk.Button(tb_row, text="Browse...", command=self.browse_tb).pack(side="right")
        ttk.Entry(tb_row, textvariable=self.v_tb).pack(side="left", fill="x", expand=True, padx=8)
        look = ttk.Frame(tab_s)
        look.grid(row=2, column=0, sticky="w", pady=(10, 0))
        ttk.Label(look, text="Board colours").pack(side="left")
        bt = ttk.Combobox(look, textvariable=self.v_board_theme, values=list(BOARD_THEMES), state="readonly", width=9)
        bt.pack(side="left", padx=8)
        bt.bind("<<ComboboxSelected>>", lambda e: (self.apply_theme(), self.save_settings()))
        ttk.Button(look, text="Show provari version", command=self.show_version).pack(side="left", padx=(16, 0))
        ppl = ttk.Label(look, text="Partial proofs")
        ppl.pack(side="left", padx=(16, 0))
        pp = ttk.Combobox(look, textvariable=self.v_partial, state="readonly", width=15,
                          values=["Ask when I stop", "Always save", "Never save"])
        pp.pack(side="left", padx=8)
        pp.bind("<<ComboboxSelected>>", lambda e: self.save_settings())
        tip = ("When a search ends without a win, it can save what it had proven so far as a partial proof\n"
               "(…-partial.pvr), with the lines it hadn't proven left open, to explore on the board.\n\n"
               "Ask when I stop: Stop asks whether to save one; a search whose time or memory runs out saves "
               "one.\nAlways save / Never save: no question.\n\nNeeds the provari that comes with this app.")
        Tooltip(ppl, tip)
        Tooltip(pp, tip)
        ttk.Label(tab_s, text=f"Proofs are saved in {PROOFS_DIR}", style="Hint.TLabel").grid(
            row=3, column=0, sticky="w", pady=(10, 0))
        help_txt = (
            "Play moves on the board (only legal Atomic moves), step through them with ← →,\n"
            "or switch on Edit board to set up any position. Press Prove to search the position on the board.\n"
            "Wins are saved automatically; the Proof tab verifies them, walks every defence and exports PGN.\n"
            "'No win found' means time ran out; 'has no win' means provari proved there is no forced win.\n"
            "Keys: ← → moves, Home / End first and last, F flips the board.")
        help_lbl = ttk.Label(tab_s, text="ⓘ  How to use", style="Hint.TLabel", cursor="question_arrow")
        help_lbl.grid(row=4, column=0, sticky="w", pady=(8, 0))
        Tooltip(help_lbl, help_txt)

        # AtomicDB tab: share proofs so AtomicDB's workers re-solve them
        tab_a = self.tab_adb = ttk.Frame(nb, padding=10)
        nb.add(tab_a, text="  AtomicDB  ")
        tab_a.columnconfigure(0, weight=1)
        tab_a.rowconfigure(2, weight=1)
        # compact: the buttons sit at the top of the tab, so they stay visible however short the tab gets;
        # the account and the share options fold away under Options, and the log shrinks first
        sh = ttk.Frame(tab_a)
        sh.grid(row=0, column=0, sticky="ew")
        sh.columnconfigure(1, weight=1)
        ttk.Label(sh, text="Sharing", style="Section.TLabel").grid(row=0, column=0, sticky="w")
        self.cb_share = ttk.Combobox(sh, state="readonly", font=(UI_FONT, 10), width=38)
        self.cb_share.grid(row=0, column=1, sticky="ew", padx=10)
        self.cb_share.bind("<<ComboboxSelected>>", self._share_picked)
        Tooltip(self.cb_share, "Every proof you've shared or previewed. Several can be shared at once:\n"
                               "pick one here to see how it's going, pause it or withdraw its requests.")
        bt = ttk.Frame(sh)
        bt.grid(row=0, column=2, sticky="e")
        self.btn_share_preview = ttk.Button(bt, text="Preview", command=lambda: self.share_start(preview=True))
        self.btn_share_preview.pack(side="left")
        Tooltip(self.btn_share_preview, "Look the proof up in AtomicDB and show what sharing would queue.\n"
                                        "Only reads from AtomicDB: nothing is queued.")
        self.btn_share_start = ttk.Button(bt, text="▶  Start sharing", style="Accent.TButton",
                                          command=lambda: self.share_start(preview=False))
        self.btn_share_start.pack(side="left", padx=6)
        self.btn_share_pause = ttk.Button(bt, text="⏸  Pause", command=self.share_pause)
        self.btn_share_pause.pack(side="left")
        self.btn_share_withdraw = ttk.Button(bt, text="Withdraw", command=self.share_withdraw)
        self.btn_share_withdraw.pack(side="left", padx=6)
        Tooltip(self.btn_share_withdraw, "Cancel this share's requests that AtomicDB hasn't started yet.")
        self.v_adb_opts = tk.BooleanVar(value=False)
        ob = ttk.Checkbutton(bt, text="⚙  Options", variable=self.v_adb_opts, style="Toggle.TButton",
                             command=self._share_opts_toggled)
        ob.pack(side="left")
        Tooltip(ob, "Your AtomicDB account, which proof to share, top-down or bottom-up,\n"
                    "and how much to queue at once.")
        self.share_bar = ttk.Progressbar(sh, maximum=1, value=0)
        self.share_bar.grid(row=1, column=0, columnspan=3, sticky="ew", pady=(6, 2))
        ttk.Label(sh, textvariable=self.v_share_counts, style="Stat.TLabel").grid(row=2, column=0, columnspan=3, sticky="w")
        ttk.Label(sh, textvariable=self.v_share_phase, style="Stat.TLabel", font=(MONO_FONT, 9)).grid(
            row=3, column=0, columnspan=3, sticky="w")

        opts = self.share_opts = ttk.Frame(tab_a)
        opts.columnconfigure(0, weight=1)
        acc = ttk.Frame(opts)
        acc.grid(row=0, column=0, sticky="ew", pady=(8, 0))
        acc.columnconfigure(1, weight=1)
        ttk.Label(acc, text="Account").grid(row=0, column=0, sticky="w")
        acc_lbl = ttk.Label(acc, textvariable=self.v_adb_account, style="Stat.TLabel")
        acc_lbl.grid(row=0, column=1, sticky="w", padx=8)
        Tooltip(acc_lbl, "Sign in to AtomicDB so the requests you send count for your account.")
        self.btn_signin = ttk.Button(acc, text="Sign in...", command=self.adb_sign_in_dialog)
        self.btn_signin.grid(row=0, column=2, sticky="e")
        ttk.Button(acc, text="Use the current proof", command=self.share_use_current).grid(
            row=0, column=3, sticky="e", padx=(6, 0))
        md = ttk.Frame(opts)
        md.grid(row=1, column=0, sticky="ew", pady=(6, 0))
        ttk.Label(md, text="How to share").pack(side="left", padx=(0, 8))
        for value, label, tip in (
                ("top", "Top-down (lighter on AtomicDB)",
                 "Queue the starting position first; go deeper only where AtomicDB can't solve a position.\n"
                 "Slower - it waits for each answer - but whenever AtomicDB finds a shorter win than the\n"
                 "proof, everything below it is skipped. Usually the most efficient use of AtomicDB's workers."),
                ("bottom", "Bottom-up (faster)",
                 "Queue the highest positions of every line within the mate distance below, all at once, and\n"
                 "work upwards. Faster, but it pays for every line of the proof. Good for small proofs.")):
            rb = ttk.Radiobutton(md, text=label, value=value, variable=self.v_adb_mode,
                                 command=self._share_mode_changed)
            rb.pack(side="left", padx=(0, 12))
            Tooltip(rb, tip)
        st = ttk.Frame(opts)
        st.grid(row=2, column=0, sticky="ew", pady=(6, 0))
        for i, (label, var, lo, hi, tip) in enumerate((
                ("Bottom-up starts at mate in", self.v_adb_reach, 2, 30,
                 "AtomicDB's workers usually find wins up to about mate in 10-20 on their own.\n"
                 "Higher sends fewer, harder requests; lower sends more, easier ones."),
                ("Most waiting at once", self.v_adb_max, 1, 10000,
                 "How many of this share's requests may wait in AtomicDB's queue at the same time.\n"
                 "AtomicDB's queue is shared by everyone, so a modest number leaves room for others;\n"
                 "your account allows up to 10,000 in all. A running share uses the number it started with."),
                ("Check every (s)", self.v_adb_poll, 15, 3600,
                 "How often to look at your queue and at positions whose requests finished."),
                ("Solve using AtomicDB: look up first", self.v_adb_lookups, 10, 100000,
                 "With 'Solve using AtomicDB' on (Prove settings), how many AtomicDB positions to look up\n"
                 "near the position before the search starts: about 15 a second. Each lookup also\n"
                 "tells provari about every move AtomicDB has solved from there. During the search,\n"
                 "more lookups follow by themselves, along the line provari is working on."))):
            lab = ttk.Label(st, text=label)
            lab.grid(row=0, column=2 * i, sticky="w", padx=(0 if i == 0 else 14, 4))
            sp = ttk.Spinbox(st, textvariable=var, from_=lo, to=hi, width=6)
            sp.grid(row=0, column=2 * i + 1, sticky="w")
            Tooltip(lab, tip)
            Tooltip(sp, tip)
            if i == 0:
                self.sp_adb_reach = sp
        wk = ttk.Frame(opts)
        wk.grid(row=3, column=0, sticky="w", pady=(6, 0))
        tip = ("With 'Work with AtomicDB' on (Prove settings): the most of its requests that may wait in\n"
               "AtomicDB's queue at once. Your account allows up to 10,000 in all.")
        lab = ttk.Label(wk, text="Work with AtomicDB: most waiting at once")
        lab.pack(side="left", padx=(0, 4))
        sp = ttk.Spinbox(wk, textvariable=self.v_adb_partner_max, from_=1, to=10000, width=6)
        sp.pack(side="left")
        Tooltip(lab, tip)
        Tooltip(sp, tip)
        cb = ttk.Checkbutton(wk, text="Pace requests to the workers' speed", variable=self.v_adb_pace)
        cb.pack(side="left", padx=(14, 0))
        Tooltip(cb, "Send requests only as fast as AtomicDB's workers clear them for you, keeping about\n"
                    f"{RequestPace.TARGET / 60:.0f} minutes of work in your queue, so what you send is searched soon\n"
                    "rather than after hours. The speed is measured in nodes: easy positions take the\n"
                    "workers moments, hard ones the whole 128M, and the pace allows for both.\n"
                    "Shares and Work with AtomicDB each send their most useful positions first.\n"
                    "Off: requests go as fast as 'Most waiting at once' allows.")
        pr = ttk.Frame(opts)
        pr.grid(row=4, column=0, sticky="w", pady=(6, 0))
        lab = ttk.Label(pr, text="Prioritize requests for")
        lab.pack(side="left", padx=(0, 4))
        cbx = ttk.Combobox(pr, textvariable=self.v_adb_first, values=list(self.FIRST_LABELS),
                           state="readonly", width=26)
        cbx.pack(side="left")
        tip = ("When the search running now (Work with AtomicDB) and shares both have requests and AtomicDB\n"
               "has room for only some, which goes first - for room in your queue, and for lookups.\n"
               "Proving current position: the search's requests first (the default); shares send what's left.\n"
               "Sharing completed proofs: shares first, so proofs already found reach AtomicDB sooner;\n"
               "the search gets what's left, and may wait longer for AtomicDB's help.")
        Tooltip(lab, tip)
        Tooltip(cbx, tip)
        box, self.share_log = self._text_box(tab_a, 3)
        box.grid(row=2, column=0, sticky="nsew", pady=(8, 0))
        self._build_fill_tab(self.nb)

    FILL_STEPS = ("Explore", "Prove endings", "Count", "Ask AtomicDB", "Check")

    def _build_fill_tab(self, nb):
        """Mate counts tab: Fill in mate counts (FillJob) for the board position."""
        self.fill_job = None
        self.fill_q = queue.Queue()
        tab = self.tab_fill = ttk.Frame(nb, padding=10)
        nb.add(tab, text="  Mate counts  ")
        tab.columnconfigure(0, weight=1)
        tab.rowconfigure(4, weight=1)
        top = ttk.Frame(tab)
        top.grid(row=0, column=0, sticky="ew")
        top.columnconfigure(1, weight=1)
        ttk.Label(top, text="Fill in mate counts", style="Section.TLabel").grid(row=0, column=0, sticky="w")
        self.v_fill_pos = tk.StringVar(value="")
        pos = ttk.Label(top, textvariable=self.v_fill_pos, style="Stat.TLabel", font=(MONO_FONT, 9))
        pos.grid(row=0, column=1, sticky="w", padx=10)
        Tooltip(pos, "The position it works on: the one on the board (while it runs, the one it started with).")
        about = ttk.Label(top, text="ⓘ  What it does", style="Hint.TLabel", cursor="question_arrow")
        about.grid(row=0, column=2, sticky="e", padx=(0, 10))
        Tooltip(about,
                "For the position on the board, where AtomicDB shows \"win\" but no mate count.\n\n"
                "AtomicDB closes a line as won when it reaches a tablebase position, and tablebases don't say\n"
                "how long the mate takes. This:\n"
                "  1. follows AtomicDB's count-less wins down to those endings,\n"
                "  2. has provari prove each ending to mate - the fastest it can find, best play both ways,\n"
                "  3. works out every line's count, keeping only the fastest win wherever there's a choice,\n"
                "  4. asks AtomicDB to analyse every position of those lines, closest to mate first -\n"
                "     after telling you how many requests that takes and asking you,\n"
                "  5. and looks the position up again to see the count.\n\n"
                "Needs your AtomicDB sign-in (AtomicDB tab, Options).")
        self.btn_fill = ttk.Button(top, text="▶  Fill in mate counts", style="Accent.TButton", command=self.fill_toggle)
        self.btn_fill.grid(row=0, column=3, sticky="e")
        Tooltip(self.btn_fill, "Start on the position on the board. Nothing is sent before you say so.")
        steps = ttk.Frame(tab)
        steps.grid(row=1, column=0, sticky="w", pady=(6, 0))
        self.fill_step_lbls = []
        for i, name in enumerate(self.FILL_STEPS):
            lb = ttk.Label(steps, text=f"○ {i + 1}  {name}", style="StepTodo.TLabel")
            lb.pack(side="left", padx=(0, 18))
            self.fill_step_lbls.append(lb)
        self.fill_bar = ttk.Progressbar(tab, maximum=1, value=0)
        self.fill_bar.grid(row=2, column=0, sticky="ew", pady=(6, 2))
        st = ttk.Frame(tab)
        st.grid(row=3, column=0, sticky="ew")
        st.columnconfigure(0, weight=1)
        self.v_fill = tk.StringVar(value="Not running.")
        ttk.Label(st, textvariable=self.v_fill, style="Stat.TLabel").grid(row=0, column=0, sticky="w")
        ttk.Button(st, text="Copy log", command=self._fill_copy).grid(row=0, column=1, sticky="e", padx=(0, 4))
        ttk.Button(st, text="Clear", command=self._fill_clear).grid(row=0, column=2, sticky="e")
        box, self.fill_log = self._text_box(tab, 3)
        box.grid(row=4, column=0, sticky="nsew", pady=(6, 0))
        self._fill_steps(None)
        self._fill_pos_tick()

    def _fill_steps(self, now, done_all=False):
        """Marks the stages: those before `now` (1-5) done, `now` under way, the rest to come."""
        for i, lb in enumerate(self.fill_step_lbls, 1):
            name = self.FILL_STEPS[i - 1]
            if done_all or (now is not None and i < now):
                lb.configure(text=f"✓ {i}  {name}", style="StepDone.TLabel")
            elif now == i:
                lb.configure(text=f"▸ {i}  {name}", style="StepNow.TLabel")
            else:
                lb.configure(text=f"○ {i}  {name}", style="StepTodo.TLabel")

    def _fill_pos_tick(self):
        job = self.fill_job
        try:
            fen = job.fen if (job is not None and job.is_alive()) else self.current_fen()
            if self.v_fill_pos.get() != fen:
                self.v_fill_pos.set(fen)
        except Exception:
            pass
        self.root.after(700, self._fill_pos_tick)

    def _fill_write(self, text, tag=None):
        t = self.fill_log
        t.configure(state="normal")
        t.insert("end", text + "\n", (tag,) if tag else ())
        t.see("end")
        t.configure(state="disabled")

    def _fill_clear(self):
        self.fill_log.configure(state="normal")
        self.fill_log.delete("1.0", "end")
        self.fill_log.configure(state="disabled")

    def _fill_copy(self):
        self.root.clipboard_clear()
        self.root.clipboard_append(self.fill_log.get("1.0", "end").strip())
        self.set_status("Mate counts log copied to the clipboard.")

    def _share_opts_toggled(self):
        if self.v_adb_opts.get():
            self.share_opts.grid(row=1, column=0, sticky="ew")
        else:
            self.share_opts.grid_remove()

    def _field(self, parent, row, col, label, var, width, step, tip, last=False):
        pady = (8, 0)
        lab = ttk.Label(parent, text=label)
        lab.grid(row=row, column=col, sticky="w", pady=pady)
        ent = ttk.Spinbox(parent, textvariable=var, width=width, from_=0, to=1000000, increment=step)
        ent.grid(row=row, column=col + 1, sticky="w", padx=(6, 0 if last else 18), pady=pady)
        Tooltip(lab, tip)
        Tooltip(ent, tip)
        return ent

    def _toggle_settings(self, show):
        self.v_settings_open.set(bool(show))
        if show:
            self.settings_panel.grid(row=1, column=0, sticky="ew")
        else:
            self.settings_panel.grid_forget()
        self._update_summary()

    def _partial_mode(self):
        return {"Always save": "always", "Never save": "never"}.get(self.v_partial.get(), "ask")

    def _adb_partner_changed(self):
        """Work with AtomicDB does everything the other two AtomicDB switches do: they show on, and
        stay on, while it is."""
        pairs = ((self.v_adb_solve, self.sw_adb_solve), (self.v_adb_ceiling, self.sw_adb_ceiling))
        if self.v_adb_partner.get():
            self._before_partner = [v.get() for v, _ in pairs]
            for v, sw in pairs:
                v.set(True)
                sw.state(["disabled"])
        else:
            before = getattr(self, "_before_partner", [v.get() for v, _ in pairs])
            for (v, sw), was in zip(pairs, before):
                sw.state(["!disabled"])
                v.set(was)

    def _update_summary(self):
        t = "no time limit" if self.v_unlimited.get() else f"{self.v_seconds.get()} s"
        th = self.v_threads.get()
        parts = [t, f"{th} thread{'' if th == '1' else 's'}"]
        try:
            parts.append(_gb(float(self.v_memory.get())))
        except ValueError:
            pass
        if self.v_shorten.get():
            parts.append("shortest win")
        if self.v_use_tb.get() and self.v_tb.get():
            parts.append("tablebases")
        if self.v_adb_ceiling.get():
            parts.append("AtomicDB ceiling")
        if self.v_adb_partner.get():
            parts.append("working with AtomicDB")
        elif self.v_adb_solve.get():
            parts.append("solving using AtomicDB")
        self.v_summary.set("  ·  ".join(parts))

    def _tool_changed(self):
        self.board.selected = None
        self.board.redraw()

    # ---- the game on the board
    def refresh_position(self):
        """Show the game's current position on the board, in the FEN box and in the move list."""
        if self.mode == "proof":
            return self._proof_refresh()
        node = self.game.current
        b = self.game.board()
        self.board.allowed = None
        self.board.show_position(b, node.move)
        if self.mode == "play":
            self.v_input.set(b.fen())
            self.v_fen.set(b.fen())
        over = outcome_text(b)
        if over:
            self.v_game_status.set(over)
        else:
            self.v_game_status.set(("White" if b.turn else "Black") + " to move"
                                   + ("  ·  check" if b.is_check() else ""))
        for k, btn in enumerate(self.nav_buttons):
            ok = (node.parent is not None) if k < 2 else bool(node.children)
            btn.state(["!disabled"] if ok and self.mode == "play" else ["disabled"])
        self._render_moves()
        self._save_game_soon()

    # move list, with variations in brackets
    def _render_moves(self):
        t = getattr(self, "moves_txt", None)
        if t is None:
            return
        t.configure(state="normal")
        t.delete("1.0", "end")
        self._tag_nodes = {}
        if self.game.empty:
            t.insert("end", "Play a move on the board - or paste moves or a FEN above.", ("hint",))
        else:
            self._emit_line(t, self.game.root, 0, True)
            try:
                t.see("cur.first")
            except tk.TclError:
                pass
        t.configure(state="disabled")

    def _emit_line(self, t, node, depth, need_number):
        while node.children:
            main = node.children[0]
            self._emit_move(t, main, depth, need_number)
            need_number = False
            for v in node.children[1:]:
                vt = ("var",) if depth + 1 > 0 else ()
                t.insert("end", "( ", vt)
                self._emit_move(t, v, depth + 1, True)
                self._emit_line(t, v, depth + 1, False)
                t.insert("end", ") ", vt)
                need_number = True
            node = main

    def _emit_move(self, t, node, depth, need_number):
        vt = ("var",) if depth > 0 else ()
        if node.turn_before:
            t.insert("end", f"{node.number}.", ("num",) + vt)
        elif need_number:
            t.insert("end", f"{node.number}...", ("num",) + vt)
        tag = f"n{id(node)}"
        self._tag_nodes[tag] = node
        tags = ("mv", tag) + vt + (("cur",) if node is self.game.current else ())
        t.insert("end", f" {node.san} ", tags)
        t.insert("end", " ", vt)

    def _node_at(self, event):
        t = self.moves_txt
        for tag in t.tag_names(f"@{event.x},{event.y}"):
            if tag in getattr(self, "_tag_nodes", {}):
                return self._tag_nodes[tag]
        return None

    def _moves_click(self, event):
        node = self._node_at(event)
        if node is not None and self.mode == "play":
            self.game.current = node
            self.refresh_position()

    def _moves_menu(self, event):
        node = self._node_at(event)
        if node is None or self.mode != "play":
            return
        p = self.pal
        m = tk.Menu(self.root, tearoff=0, bg=p["panel"], fg=p["fg"], activebackground=p["soft_bg"],
                    activeforeground=p["soft_fg"], bd=0)
        is_var = node.parent is not None and node.parent.children[0] is not node
        m.add_command(label=f"Go to {node.san}", command=lambda: self._go_node(node))
        m.add_command(label="Make this the main line", command=lambda: self._promote(node),
                      state="normal" if self._in_variation(node) else "disabled")
        m.add_separator()
        m.add_command(label=f"Delete {node.san} and everything after it" + (" (this variation)" if is_var else ""),
                      command=lambda: self._delete_node(node))
        m.add_separator()
        m.add_command(label="Copy the moves up to here", command=lambda: self._copy_line(node))
        try:
            m.tk_popup(event.x_root, event.y_root)
        finally:
            m.grab_release()

    def _in_variation(self, node):
        while node.parent is not None:
            if node.parent.children[0] is not node:
                return True
            node = node.parent
        return False

    def _go_node(self, node):
        self.game.current = node
        self.refresh_position()

    def _promote(self, node):
        self.game.promote(node)
        self.refresh_position()

    def _delete_node(self, node):
        n = sum(1 for _ in self._walk(node))
        if n > 1 and not messagebox.askyesno(APP_NAME, f"Delete {node.san} and the {n - 1} move"
                                             f"{'s' if n > 2 else ''} after it?"):
            return
        self.game.delete(node)
        self.refresh_position()

    @staticmethod
    def _walk(node):
        stack = [node]
        while stack:
            n = stack.pop()
            yield n
            stack.extend(n.children)

    def _copy_line(self, node):
        parts = []
        for k, n in enumerate(node.path()):
            if n.turn_before:
                parts.append(f"{n.number}.")
            elif k == 0:
                parts.append(f"{n.number}...")
            parts.append(n.san)
        self.root.clipboard_clear()
        self.root.clipboard_append(" ".join(parts))
        self.set_status("Moves copied to the clipboard.")

    def new_game_clicked(self):
        if self.game.empty or messagebox.askyesno(
                APP_NAME, "Start over from the starting position?\n\nThis deletes every move and variation on the "
                          "board. (Proofs and the Runs list are kept.)"):
            self.new_game(START_FEN)

    def _confirm_replace(self):
        return self.game.empty or messagebox.askyesno(
            APP_NAME, "This starts a new game from a different position, which deletes the current moves and "
                      "variations.\n\nContinue?")

    def _save_game_soon(self):
        if getattr(self, "_save_job", None):
            self.root.after_cancel(self._save_job)
        self._save_job = self.root.after(800, self._save_game)

    def _save_game(self):
        self._save_job = None
        save_json(GAME_FILE, self.game.to_json())

    def user_move(self, move):
        if self.mode == "proof":
            return self._proof_move(move)
        self.game.play(move)
        self.refresh_position()

    def nav(self, where):
        if self.mode == "proof":
            return self._proof_nav(where)
        if self.mode != "play":
            return
        g = self.game
        {"back": g.back, "fwd": g.forward, "start": g.to_start, "end": g.to_end,
         "up": lambda: g.sibling(-1), "down": lambda: g.sibling(1)}[where]()
        self.refresh_position()

    def step(self, d):
        self.nav("fwd" if d > 0 else "back")

    def flip(self):
        self.board.flip()

    def new_game(self, fen):
        self.game.reset(fen)
        self.refresh_position()

    def current_fen(self):
        return self.v_fen.get().strip()

    def _find_node(self, fen):
        """A position in the game tree with this FEN (ignoring move counters), or None."""
        key = " ".join(fen.split()[:4])
        for n in self._walk(self.game.root):
            if " ".join(n.fen.split()[:4]) == key:
                return n
        return None

    # ---------------- proof explorer
    def explore_on_board(self):
        exe = self.exe()
        if not exe:
            return
        if not self.current_proof or not os.path.isfile(self.current_proof):
            if not self.open_proof():
                return
        path = self.current_proof
        cached = self._proof_cache.get(path)
        if cached and cached[0] == os.path.getmtime(path):
            return self._enter_proof(cached[1])
        if getattr(self, "_proof_loading", None):
            self._aux_status("Still opening the last proof - one moment.")
            return
        os.makedirs(CACHE_DIR, exist_ok=True)
        pgn, flag = self._proof_export(path)
        self.pending_pgnload = (path, pgn)
        if os.path.isfile(pgn) and os.path.getsize(pgn) > 0 and os.path.getmtime(pgn) >= os.path.getmtime(path):
            return self._index_proof(path, pgn)  # exported before: no need to run provari again
        self._forget_pgn(pgn)
        self._aux_status("Reading the proof...")
        self.write_log("")
        self.write_log(f"Opening {os.path.basename(path)} for exploring", "head")
        self._run_aux([exe, "line", path, flag, pgn] + self.tb_read_args(), "pgnload")

    def _search_client(self):
        """An AtomicDB client for the search running now (its lookups, and Work with AtomicDB's
        requests): its calls go before every share's, or, with shares prioritized, after them all."""
        client = self._adb_client()
        client.rank = lambda: AtomicDBClient.TOP if REQUEST_PACE is None or REQUEST_PACE.search_first else -1.0
        return client

    def _proof_export(self, proof):
        """Where a proof's export for exploring and sharing goes, and provari's option for it: its
        position graph, where provari writes one (each position once: some MB), else its PGN tree
        (which repeats transposed lines and can run to many GB)."""
        base = os.path.join(CACHE_DIR, os.path.basename(proof))
        if "graph" in provari_features(self.exe()):
            return base + ".graph", "--graph"
        return base + ".pgn", "--pgn"

    def _forget_pgn(self, pgn):
        """Close any open proof that reads this export (Windows can't overwrite an open file)."""
        for key, (_, tree) in list(self._proof_cache.items()):
            if getattr(tree, "_file", None) and tree._file.name == pgn:
                tree.close()
                del self._proof_cache[key]

    def _pgn_loaded(self, rc):
        path, pgn = self.pending_pgnload
        if rc != 0 or not os.path.isfile(pgn):
            self.set_banner("Could not read that proof.", "lose", (self.aux_err or self.aux_out or [""])[-1])
            self._aux_status("Ready")
            return
        self._index_proof(path, pgn)

    def _index_proof(self, path, pgn):
        size = os.path.getsize(pgn)
        self._proof_loading = path
        self._aux_status(f"Opening the proof ({size / 2**20:.0f} MB)...")
        if not self.runner.busy:  # the progress bar belongs to the search while one runs
            self.progress.configure(mode="determinate", value=0, maximum=1000)

        def progress(frac):
            self.runner.q.put(("proofprogress", path, frac))

        def work():
            try:
                tree = open_proof(pgn, path, progress if size > 20 * 2**20 else None)
                tree.length  # read the first position now, off the window's thread
                self.runner.q.put(("proof", path, tree))
            except Exception as e:  # noqa
                self.runner.q.put(("proof", path, e))
        threading.Thread(target=work, daemon=True).start()

    def _proof_ready(self, path, tree):
        self._proof_loading = None
        if not self.runner.busy:
            self.progress.configure(mode="determinate", value=0)
        if isinstance(tree, Exception):
            self.set_banner("Could not read that proof.", "lose", str(tree))
            self._aux_status("Ready")
            return
        self._proof_cache[path] = (os.path.getmtime(path), tree)
        while len(self._proof_cache) > 3:  # keep the last few open; close the oldest
            old = next(iter(self._proof_cache))
            if old == path:
                break
            self._proof_cache.pop(old)[1].close()
        self._trim_pgn_cache()
        self._enter_proof(tree)

    PGN_CACHE_FILES = 6                 # PGN exports kept for the explorer and for sharing ...
    PGN_CACHE_BYTES = 3 * 1024 ** 3     # ... and at most this much of them (with their indexes)

    def _trim_pgn_cache(self):
        """Exports of proofs (position graphs, or PGN trees with their .idx) are only a cache:
        provari writes them again from the .pvr whenever they're needed, and a big proof's PGN can
        run to many gigabytes. Kept: the ones a proof open in the explorer or a share that is
        running, waiting or paused (it will carry on) reads. Deleted: the ones of shares that have
        finished, and beyond the most recently used few (PGN_CACHE_FILES, PGN_CACHE_BYTES), the
        rest - among them the PGNs of proofs now read as graphs."""
        def export(proof):
            rec = self.shares.get(proof) or {}
            path = rec["args"][4] if rec.get("args") else self._proof_export(proof)[0]
            return os.path.normcase(path)
        keep, done = set(), set()
        for _, tree in self._proof_cache.values():
            if getattr(tree, "_file", None):
                keep.add(os.path.normcase(tree._file.name))
        for proof in set(self.share_list) | set(self.shares) | set(self._sharepgn_wait) | {self._sharepgn_for}:
            if not proof:
                continue
            if self._share_alive(proof) or proof in self._sharepgn_wait or proof == self._sharepgn_for:
                keep.add(export(proof))
            elif self._share_summary(proof).get("finished"):
                done.add(export(proof))
            else:
                keep.add(export(proof))  # paused or previewed: Start sharing reads it again
        try:
            files = sorted((os.path.join(CACHE_DIR, f) for f in os.listdir(CACHE_DIR)
                            if f.endswith(".pgn") or f.endswith(".graph")),
                           key=os.path.getmtime, reverse=True)
        except OSError:
            return
        def size(f):
            return sum(os.path.getsize(x) for x in (f, f + ".idx") if os.path.isfile(x))
        in_use = [f for f in files if os.path.normcase(f) in keep]
        kept_files, kept_bytes = len(in_use), sum(size(f) for f in in_use)  # these count towards the limits
        for f in files:
            key = os.path.normcase(f)
            if key in keep:
                continue
            size_f = size(f)
            if key not in done and kept_files < self.PGN_CACHE_FILES and kept_bytes + size_f <= self.PGN_CACHE_BYTES:
                kept_files, kept_bytes = kept_files + 1, kept_bytes + size_f
                continue
            for x in (f, f + ".idx"):
                try:
                    os.remove(x)
                except OSError:
                    pass  # still open somewhere: next time

    def _enter_proof(self, tree):
        if self.mode == "edit":
            self._leave_edit()
        self.proof_tree, self.pnode = tree, tree.root
        self.mode = "proof"
        self.moves_panel.grid_remove()
        self.proof_panel.grid(row=4, column=0, sticky="ew", pady=(8 if self.compact else 12, 0))
        self.edit_btn.state(["disabled"])
        self.banner_explore.grid_forget()
        who = "White" if tree.attacker else "Black"
        partial = "-partial" in os.path.basename(tree.path)
        self.v_proof_title.set((f"Partial proof for {who}" if partial else f"{who} wins in {tree.length}")
                               + f"  ·  {os.path.basename(tree.path)}")
        self.set_status("Exploring the proof: play the defender's moves on the board, or click them below.")
        self._proof_refresh()

    def close_proof(self):
        self.mode = "play"
        self.proof_panel.grid_remove()
        self.moves_panel.grid()
        self.edit_btn.state(["!disabled"])
        self.board.allowed = None
        self.set_status("Ready")
        self.refresh_position()
        self.set_banner(self.banner.cget("text"), self.banner_kind, self.banner_detail.cget("text"))

    def _proof_refresh(self):
        t, n = self.proof_tree, self.pnode
        b = chess.variant.AtomicBoard(n.fen)
        attacker_to_move = b.turn == t.attacker
        self.board.allowed = {c.move for c in n.children} if attacker_to_move else None
        self.board.show_position(b, n.move)
        self.v_input.set(b.fen())
        self.v_fen.set(b.fen())
        for k, btn in enumerate(self.nav_buttons):
            ok = (n.parent is not None) if k < 2 else bool(n.children)
            btn.state(["!disabled"] if ok else ["disabled"])
        self._render_proof_path()
        self._render_proof_options(b, attacker_to_move)

    def _render_proof_path(self):
        t = self.proof_path_txt
        t.configure(state="normal")
        t.delete("1.0", "end")
        self._ptag_nodes = {}
        path = self.pnode.path()
        if not path:
            t.insert("end", "Start of the proof.", ("hint",))
        for k, n in enumerate(path):
            if n.turn_before:
                t.insert("end", f"{n.number}.", ("num",))
            elif k == 0:
                t.insert("end", f"{n.number}...", ("num",))
            tag = f"p{k}"
            self._ptag_nodes[tag] = n
            t.insert("end", f" {n.san} ", ("mv", tag) + (("cur",) if n is self.pnode else ()))
            t.insert("end", " ")
        try:
            t.see("end")
        except tk.TclError:
            pass
        t.configure(state="disabled")

    def _render_proof_options(self, b, attacker_to_move):
        t, n, tree = self.proof_opts_txt, self.pnode, self.proof_tree
        att = "White" if tree.attacker else "Black"
        t.configure(state="normal")
        t.delete("1.0", "end")
        self._otag_nodes = {}

        def row(node, label, value_text, tags=()):
            tag = f"o{id(node)}"
            self._otag_nodes[tag] = node
            t.insert("end", f"  {label}", ("opt", tag) + tags)
            t.insert("end", f"   {value_text}\n", ("val", tag))

        over = outcome_text(b)

        def value_text(node, prefix=""):
            note = proof_note(node.comment)
            if note == "outside":
                m = re.search(r"mate in (\d+)", node.comment)
                if piece_proof_for(node.fen):
                    return f"{prefix}{att} wins" + (f" in {m.group(1)}" if m else "") + " (its own piece's proof)"
                return f"{prefix}AtomicDB win" + (f" in {m.group(1)}" if m else "")
            if getattr(node, "open", False):
                return f"{prefix}not proven yet" + (f" (at least {node.value} moves)" if node.value else "")
            return f"{prefix}{att} wins in {node.value}"

        if not n.children:
            note = proof_note(n.comment)
            if over:
                t.insert("end", f"✔  {over}.\n", ("good",))
            elif note == "outside" and piece_proof_for(n.fen):
                piece, mate = piece_proof_for(n.fen)
                name = re.split(r"[\\/]", piece)[-1]
                won = f" in {mate}" if mate else ""
                t.insert("end", f"✔  The proof ends here: Solve in pieces proved this position on its own - {att} "
                                f"wins{won} - in {name}. Open that proof "
                                "(Proof tab) to follow its lines.\n", ("good",))
            elif note == "outside":
                t.insert("end", "✔  The proof ends here: AtomicDB declares this position won for "
                                f"{att}, and provari took its word for it.\n", ("good",))
            elif note == "open":
                t.insert("end", "…  The partial proof leaves this position open: the search hadn't "
                                "proven it yet.\n", ("warn",))
            else:
                t.insert("end", "✔  The proof ends here: the tablebases show this position is won for "
                                f"{att}.\n", ("good",))
        elif attacker_to_move:
            if getattr(n, "open", False):
                t.insert("end", f"{att} to move  ·  the partial proof's move - not proven yet\n", ("head",))
            else:
                t.insert("end", f"{att} to move  ·  wins in {n.value}\n", ("head",))
            for c in n.children:
                rest = c.value
                if proof_note(c.comment) or getattr(c, "open", False):
                    row(c, f"▶  {c.san}", value_text(c, "the move  ·  "), ("best",))
                    continue
                row(c, f"▶  {c.san}", "the winning move" + (f"  ·  then wins in {rest}" if rest else ""),
                    ("best",))
        else:
            dfd = "Black" if tree.attacker else "White"
            if getattr(n, "open", False):
                t.insert("end", f"{dfd} to move  ·  some defences aren't proven to lose yet\n", ("head",))
            else:
                t.insert("end", f"{dfd} to move  ·  every defence loses (longest: {att} wins in {n.value})\n",
                         ("head",))
            for c in sorted(n.children, key=lambda c: -c.value):
                longest = c is n.children[0]
                row(c, c.san, value_text(c) + ("  ·  longest defence" if longest else ""))
            others = b.legal_moves.count() - len(n.children)
            if others > 0:
                t.insert("end", f"  + {others} other move{'s' if others != 1 else ''}: {att} wins at once\n", ("val",))
        if getattr(self, "_proof_note", ""):
            t.insert("end", "\n" + self._proof_note + "\n", ("warn",))
            self._proof_note = ""
        t.configure(state="disabled")

    def _proof_click(self, event, txt, mapping):
        for tag in txt.tag_names(f"@{event.x},{event.y}"):
            node = getattr(self, mapping, {}).get(tag)
            if node is not None:
                self.pnode = node
                self._proof_refresh()
                return

    def _proof_move(self, move):
        for c in self.pnode.children:
            if c.move == move:
                self.pnode = c
                return self._proof_refresh()
        b = chess.variant.AtomicBoard(self.pnode.fen)
        att = "White" if self.proof_tree.attacker else "Black"
        self._proof_note = (f"After {b.san(move)}, {att} wins at once, so the proof doesn't list it.")
        self._proof_refresh()

    def _proof_nav(self, where):
        n = self.pnode
        if where == "back" and n.parent is not None:
            n = n.parent
        elif where == "fwd" and n.children:
            n = n.children[0]
        elif where == "start":
            n = self.proof_tree.root
        elif where == "end":
            while n.children:
                n = n.children[0]
        elif where in ("up", "down") and n.parent is not None and len(n.parent.children) > 1:
            sib = n.parent.children
            n = sib[(sib.index(n) + (1 if where == "down" else -1)) % len(sib)]
        self.pnode = n
        self._proof_refresh()

    def proof_to_game(self):
        """Copy the proof line on the board into the move list (as a variation if needed)."""
        tree = self.proof_tree
        moves = [n.move for n in self.pnode.path()]
        start = self._find_node(tree.fen)
        if start is None:
            if not self._confirm_replace():
                return
            self.game.reset(tree.fen)
            start = self.game.root
        self.game.current = self.game.add_line(start, moves)
        self.close_proof()
        self.set_status(f"Added {len(moves)} move{'s' if len(moves) != 1 else ''} from the proof to your moves.")

    # ---- inputs: FEN or moves
    def load_input(self, text=None):
        text = (self.v_input.get() if text is None else text).strip()
        if not text:
            return
        if self.mode == "edit":
            return self._edit_load(text)
        if self.mode == "proof":
            self.close_proof()
        if "/" in text.split()[0]:
            try:
                chess.variant.AtomicBoard(text)
            except ValueError as e:
                messagebox.showerror(APP_NAME, f"That FEN could not be read.\n\n{e}")
                return
            node = self._find_node(text)
            if node is not None:  # already in the move tree: just go there
                self.game.current = node
                self.refresh_position()
            elif self._confirm_replace():
                self.new_game(text)
            return
        # a list of moves, played from the starting position
        b = chess.variant.AtomicBoard()
        moves = []
        text = re.sub(r"\{[^}]*\}|\([^)]*\)|\[[^\]]*\]", " ", text)  # PGN comments, variations, tags
        for tok in text.replace("\n", " ").split():
            tok = re.sub(r"^\d+\.+", "", tok).strip()
            if not tok or tok in ("1-0", "0-1", "1/2-1/2", "*") or re.fullmatch(r"\d+\.*", tok):
                continue
            try:
                m = b.parse_san(tok)
            except ValueError:
                try:
                    m = chess.Move.from_uci(tok)
                    if m not in b.legal_moves:
                        raise ValueError
                except ValueError:
                    messagebox.showerror(APP_NAME, f"'{tok}' is not a legal move here"
                                         + (f" (after {len(moves)} moves)." if moves else "."))
                    return
            moves.append(m)
            b.push(m)
        if " ".join(self.game.root_fen.split()[:4]) != " ".join(START_FEN.split()[:4]):
            if not self._confirm_replace():
                return
            self.game.reset(START_FEN)
        # added as a line from the start: an existing line is followed, anything new becomes a variation
        self.game.current = self.game.add_line(self.game.root, moves)
        self.refresh_position()

    def paste_input(self):
        try:
            text = self.root.clipboard_get().strip()
        except tk.TclError:
            return
        if text:
            self.v_input.set(" ".join(text.split()) if "/" not in text.split()[0] else text.splitlines()[0])
            self.load_input()

    def copy_fen(self):
        self.root.clipboard_clear()
        self.root.clipboard_append(self.current_fen())
        self.set_status("FEN copied to the clipboard.")

    # ---- board editor
    def _edit_toggled(self):
        if self.v_edit.get():
            self.enter_edit()
        else:
            self.done_edit()

    def enter_edit(self):
        self.mode = "edit"
        self.v_edit.set(True)
        self._edit_load(self.current_fen() or START_FEN)
        self.board.set_mode("edit")
        self.moves_panel.grid_remove()
        self.edit_panel.grid(row=4, column=0, sticky="ew", pady=(8 if self.compact else 12, 0))
        self.refresh_nav()

    def _edit_load(self, fen):
        try:
            board, side, castling, ep, half, full = parse_fen(fen)
        except ValueError as e:
            messagebox.showerror(APP_NAME, f"That FEN could not be read.\n\n{e}")
            return
        self._fen_lock = True
        self.board.set_board(board)
        self.v_side.set(side)
        for k in "KQkq":
            self.v_castle[k].set(k in castling)
        self.v_ep.set(ep)
        self.halfmove, self.fullmove = half, full
        self._fen_lock = False
        self.board_changed()

    def done_edit(self):
        fen = self.v_fen.get().strip()
        problem = self._position_problem(fen)
        if problem:
            messagebox.showwarning(APP_NAME, problem + "\n\nFix the position, or press Cancel to go back.")
            self.v_edit.set(True)
            return
        node = self._find_node(fen)
        if node is None and not self._confirm_replace():
            return
        self._leave_edit()
        if node is not None:
            self.game.current = node
            self.refresh_position()
        else:
            self.new_game(fen)

    def cancel_edit(self):
        self._leave_edit()
        self.refresh_position()

    def _leave_edit(self):
        self.mode = "play"
        self.v_edit.set(False)
        self.edit_panel.grid_forget()
        self.moves_panel.grid()
        self.board.set_mode("play")

    def refresh_nav(self):
        for b in self.nav_buttons:
            b.state(["disabled"] if self.mode == "edit" else ["!disabled"])

    def _position_problem(self, fen):
        """A plain-words reason the position can't be searched, or None."""
        try:
            b = chess.variant.AtomicBoard(fen)
        except ValueError as e:
            return f"That position could not be read: {e}"
        st = b.status()
        checks = [(chess.STATUS_NO_WHITE_KING, "White needs a king."),
                  (chess.STATUS_NO_BLACK_KING, "Black needs a king."),
                  (chess.STATUS_TOO_MANY_KINGS, "Each side can only have one king."),
                  (chess.STATUS_PAWNS_ON_BACKRANK, "Pawns can't stand on the first or last rank."),
                  (chess.STATUS_OPPOSITE_CHECK, "The side that is not to move is in check - that can't happen."),
                  (chess.STATUS_BAD_CASTLING_RIGHTS, "The castling rights don't match the kings and rooks."),
                  (chess.STATUS_INVALID_EP_SQUARE, "The en passant square isn't possible here.")]
        for flag, msg in checks:
            if st & flag:
                return msg
        return None

    # ---- this PC
    def _sys_tick(self):
        busy = self.sys.sample()
        now = getattr(self.sys, "cpu_now", busy)
        if now is not None:
            self.cpu_bar.configure(value=now * 100)
            self.v_cpu_txt.set(f"{now:.0%} busy")
        total, avail = self.sys.memory()
        if total and avail is not None:
            used = total - avail
            self.ram_bar.configure(value=used / total * 100)
            self.v_ram_txt.set(f"{used / 1024:.1f} / {total / 1024:.0f} GB")
        if not self.runner.busy:  # while our own search runs, the CPU is busy because of us
            self.update_recommendation()
        self.root.after(1500, self._sys_tick)

    def update_recommendation(self):
        if self.v_unlimited.get():
            seconds, when = None, "with no time limit"
        else:
            try:
                seconds = float(self.v_seconds.get())
                if seconds <= 0:
                    raise ValueError
            except ValueError:
                return
            when = f"for a {seconds:g} s search"
        self.rec = self.sys.recommend(seconds)
        t, m, _ = self.rec
        self.v_rec_txt.set(f"{t} thread{'s' if t != 1 else ''}  ·  {_gb(m)} memory  {when}")
        if self.v_auto.get() and not self.runner.busy:
            self.v_threads.set(str(t))
            self.v_memory.set(str(m))

    def apply_recommendation(self):
        self.update_recommendation()
        if self.rec:
            self.v_threads.set(str(self.rec[0]))
            self.v_memory.set(str(self.rec[1]))

    def _apply_unlimited_state(self):
        on = self.v_unlimited.get()
        if on and self.v_seconds.get() != "\u221E":
            self._saved_seconds = self.v_seconds.get()
            self.v_seconds.set("\u221E")  # infinity sign while there is no limit
        elif not on and self.v_seconds.get() == "\u221E":
            self.v_seconds.set(getattr(self, "_saved_seconds", "") or "30")
        self.sp_time.state(["disabled"] if on else ["!disabled"])
        self.update_recommendation()

    def _apply_auto_state(self):
        state = ["disabled"] if self.v_auto.get() else ["!disabled"]
        self.sp_threads.state(state)
        self.sp_memory.state(state)
        if self.v_auto.get():
            self.apply_recommendation()

    def board_changed(self):
        if self._fen_lock:
            return
        b = self.board.edit_board
        # Drop castling rights whose king or rook is no longer at home, so the FEN stays valid.
        need = {"K": (60, "K", 63, "R"), "Q": (60, "K", 56, "R"), "k": (4, "k", 7, "r"), "q": (4, "k", 0, "r")}
        for k, (ks, kp, rs, rp) in need.items():
            if self.v_castle[k].get() and not (b[ks] == kp and b[rs] == rp):
                self.v_castle[k].set(False)
        castling = "".join(k for k in "KQkq" if self.v_castle[k].get()) or "-"
        ep = self.v_ep.get().strip() or "-"
        if ep != "-" and not re.fullmatch(r"[a-h][36]", ep):
            ep = "-"
        fen = f"{board_to_placement(b)} {self.v_side.get()} {castling} {ep} {self.halfmove} {self.fullmove}"
        self.v_fen.set(fen)
        if self.mode == "edit":
            self.v_input.set(fen)

    def clear_board(self):
        self._edit_load("4k3/8/8/8/8/8/8/4K3 w - - 0 1")


    # ---- helpers
    def exe(self):
        path = self.v_exe.get().strip().strip('"')
        if not path or not os.path.isfile(path):
            path = find_provari()
            if path:
                self.v_exe.set(path)
        if not path or not os.path.isfile(path):
            messagebox.showerror(APP_NAME, "Could not find provari.exe.\n\nOpen the Settings tab and "
                                           "use Browse... to point at it.")
            self.nb.select(3)
            return None
        return path

    def tb_read_args(self):
        """Tablebases for reading a proof (line / PGN): proofs that end in tablebase wins need them,
        whether or not the search switch is on."""
        dirs = [d for d in self.v_tb.get().strip().split(TB_SEP) if d and os.path.isdir(d)]
        if not dirs:
            found = find_tablebases()
            dirs = [d for d in found.split(TB_SEP) if d]
        return ["--tablebases", TB_SEP.join(dirs)] if dirs else []

    def tb_args(self):
        tb = self.v_tb.get().strip()
        if self.v_use_tb.get() and tb:
            return ["--tablebases", tb]
        return []

    def _int(self, var, name, lo=None, allow_blank=False):
        txt = var.get().strip()
        if not txt and allow_blank:
            return None
        try:
            val = float(txt) if name == "Time" else int(txt)
        except ValueError:
            raise ValueError(f"{name} must be a number.")
        if lo is not None and val < lo:
            raise ValueError(f"{name} must be at least {lo}.")
        return val

    def write_log(self, text, tag=None):
        self.log.configure(state="normal")
        self.log.insert("end", text + "\n", (tag,) if tag else ())
        self.log.see("end")
        self.log.configure(state="disabled")

    def clear_log(self):
        self.log.configure(state="normal")
        self.log.delete("1.0", "end")
        self.log.configure(state="disabled")

    def copy_log(self):
        self.root.clipboard_clear()
        self.root.clipboard_append(self.log.get("1.0", "end").strip())
        self.set_status("Output copied to the clipboard.")

    def set_status(self, text):
        self.v_status.set(text)

    def set_banner(self, text, kind="info", detail=""):
        self.banner_kind = kind
        bg, fg, stripe = self.pal["banner"].get(kind, self.pal["banner"]["info"])
        self.banner_box.configure(bg=bg)
        self.banner_stripe.configure(bg=stripe)
        self.banner.configure(text=text, bg=bg, fg=fg)
        self.banner_detail.configure(text=detail, bg=bg, fg=fg)
        if detail:
            self.banner_detail.grid(row=1, column=1, sticky="ew", pady=(0, 10))
        else:
            self.banner_detail.grid_forget()
        if kind == "win" and self.current_proof and os.path.isfile(self.current_proof) and self.mode != "proof":
            self.banner_explore.grid(row=0, column=2, rowspan=2, sticky="e", padx=10)
        else:
            self.banner_explore.grid_forget()

    def _busy(self, busy):
        state = "disabled" if busy else "normal"
        for b in (self.btn_solve, self.btn_check, self.btn_apply):
            b.configure(state=state)
        self.btn_stop.configure(state="normal" if busy else "disabled")

    def _cmd_text(self, args):
        def q(a):
            return f'"{a}"' if (" " in a or ";" in a) else a
        return "> " + " ".join(q(os.path.basename(a) if i == 0 else a) for i, a in enumerate(args))

    def _run_aux(self, args, tag):
        """Run a quick read-only provari command (line, PGN export) - also while a search is running."""
        if self.aux.busy:
            self._aux_status("Still reading the last proof - one moment.")
            return False
        self.aux_out, self.aux_err = [], []
        self._aux_last = (list(args), tag)
        if tag != "line":
            self.write_log(self._cmd_text(args), "cmd")
        try:
            self.aux.start(args, tag)
        except OSError as e:
            messagebox.showerror(APP_NAME, f"Could not start provari:\n{e}")
            return False
        return True

    def _aux_status(self, text):
        """Status text for proof reading; while a search runs, its live status line has priority."""
        if not self.runner.busy:
            self.set_status(text)

    def _aux_finished(self, tag, rc):
        self.aux.proc = None
        out, err = "\n".join(self.aux_out), "\n".join(self.aux_err)
        args = self._aux_last[0] if getattr(self, "_aux_last", None) else []
        if rc != 0 and "--tablebases" in args and re.search(r"no option|unknown option", err + out, re.I):
            # this provari's line command takes no --tablebases: try again without it
            k = args.index("--tablebases")
            return self._run_aux(args[:k] + args[k + 2:], tag)
        if rc != 0 and re.search(r"needs the tablebases", err + out):
            need = re.search(r"needs the tablebases up to (\d+)", err + out)
            msg = ("This proof ends in tablebase wins, so reading it needs the Atomic tablebases"
                   + (f" (up to {need.group(1)} pieces)" if need else "") + ". Set their folder on the Settings tab.")
            if tag == "line":
                self._explore_set(msg + "\n", "err")
            else:
                self.set_banner("Could not read that proof.", "lose", msg)
            if tag == "pgnload" and not self.runner.busy:
                self.progress.stop()
            self._aux_status("Ready")
            return
        if tag == "line":
            if rc == 0 and out.strip():
                self._explore_set(out.rstrip() + "\n")
            else:
                self._explore_set((err or out or f"provari exited with code {rc}").rstrip() + "\n", "err")
        elif tag == "pgnload":
            self._pgn_loaded(rc)
            return
        elif tag == "sharepgn":
            self._sharepgn_done(rc, out, err)
            return
        elif tag == "pgn":
            if rc == 0 and os.path.isfile(getattr(self, "pending_pgn", "")):
                self.write_log(f"PGN written to {self.pending_pgn}", "good")
                if not self.runner.busy:
                    self.set_banner(f"PGN saved: {os.path.basename(self.pending_pgn)}", "win")
            else:
                self.write_log(f"PGN export failed (code {rc}).", "err")
        self._aux_status("Ready")

    def _run(self, args, tag, budget=None, stoppable=False):
        if self.runner.busy:
            messagebox.showinfo(APP_NAME, "provari is already running. Press Stop first.")
            return False
        self.out_lines, self.err_lines = [], []
        self.current_run = tag
        self.run_started = time.time()
        self.run_budget = budget
        self.last_status = ""
        if tag == "prove":
            self._awake("search", True)
        self.progress.configure(mode="determinate" if budget else "indeterminate", value=0)
        if not budget:
            self.progress.start(15)
        self.write_log(self._cmd_text(args), "cmd")
        try:
            self.runner.start(args, tag, stoppable=stoppable)
        except OSError as e:
            self.progress.stop()
            self.write_log(f"Could not start provari: {e}", "err")
            messagebox.showerror(APP_NAME, f"Could not start provari:\n{e}")
            return False
        self._busy(True)
        return True

    # ---- actions
    def solve(self):
        exe = self.exe()
        if not exe:
            return
        fen = self.current_fen()
        problem = self._position_problem(fen)
        if problem:
            messagebox.showwarning(APP_NAME, problem)
            return
        if self.v_auto.get():
            self.apply_recommendation()
        try:
            unlimited = self.v_unlimited.get()
            seconds = UNLIMITED_SECONDS if unlimited else self._int(self.v_seconds, "Time", 0.1)
            threads = self._int(self.v_threads, "Threads", 1)
            memory = self._int(self.v_memory, "Memory", 16, allow_blank=True)
            most = self._int(self.v_most, "Max moves", 1, allow_blank=True)
        except ValueError as e:
            messagebox.showwarning(APP_NAME, str(e))
            return
        shorter = bool(self.v_adb_shorter.get())  # Make shorter for AtomicDB: no time limit, shorter and shorter
        if shorter:
            unlimited, seconds = True, UNLIMITED_SECONDS
        if unlimited and not memory:
            # Without --memory provari sizes memory from the budget, which would be enormous.
            memory = self.sys.recommend(None)[1]
        att = self.v_attacker.get()
        board_turn = fen.split()[1] if len(fen.split()) > 1 else "w"
        who = {"Side to move": "White" if board_turn == "w" else "Black"}.get(att, att)
        self.job = {"exe": exe, "fen": fen, "seconds": seconds, "threads": threads, "memory": memory,
                    "attacker": att, "who": who, "unlimited": unlimited, "tb": self.tb_args(),
                    "shorten": self.v_shorten.get() or shorter, "max_moves": most, "shorter": shorter}
        # With no time limit, "shorter wins" chains searches: each win is saved, then the next search
        # looks only for wins at least one move shorter, until none exists or you press Stop.
        self.chain = {"best": None, "proof": None, "line": "", "start": time.time()} \
            if (unlimited and (self.v_shorten.get() or shorter)) else None
        self.save_settings()
        self.nb.select(0)
        self.write_log("")
        if self.v_pieces.get() and not shorter:
            return self._campaign_start(fen, most)
        self.write_log(f"Making a shorter mate for AtomicDB:  {fen}" if shorter else f"Proving  {fen}", "head")
        feats = provari_features(exe)
        if shorter and "--outside" not in feats:
            self.write_log("Make shorter for AtomicDB needs the provari that comes with Provari Solver (it takes "
                           "AtomicDB's verdicts); this one doesn't.", "err")
            self.set_banner("Make shorter for AtomicDB needs the provari that comes with this app.", "warn")
            self.chain = None
            return
        self.job["partial"] = self._partial_mode() != "never" and "--partial" in feats
        self.job["partner"] = (self.v_adb_partner.get() or shorter) and "--outside" in feats
        if self.v_adb_partner.get() and "--outside" not in feats:
            self.write_log("Work with AtomicDB needs the provari that comes with Provari Solver; this one "
                           "can't take AtomicDB's verdicts - searching without it.", "err")
        if self.job["partner"] and not (self.adb_user and self.adb_pass):
            self.write_log("Work with AtomicDB sends requests from your AtomicDB account: sign in on the "
                           "AtomicDB tab first.", "err")
            self.set_banner("Sign in to AtomicDB first: Work with AtomicDB sends requests from your account.",
                            "warn")
            self.chain = None
            self.adb_sign_in_dialog()
            return
        if self.v_adb_ceiling.get() or self.v_adb_solve.get() or self.job["partner"]:
            return self._atomicdb_first(most, feats)
        self._start_prove(most)

    def _start_prove(self, most):
        j = self.job
        seconds, unlimited, who, memory = j["seconds"], j["unlimited"], j["who"], j["memory"]
        if self._launch_prove(most):
            if j.get("campaign") and self.campaign is not None:
                self.set_banner(*self.campaign_banner)
            elif unlimited:
                self.set_banner(f"Searching for a forced win for {who}...  (no time limit)", "run",
                                "Runs until it finds a win, proves there is none, or fills its memory "
                                f"({_gb(memory)}). Press Stop to end it sooner.")
            else:
                self.set_banner(f"Searching for a forced win for {who}...  (up to {seconds:g} s)", "run")
            self.set_status("Starting...")

    def _atomicdb_first(self, most, feats):
        """Ask AtomicDB first (in the background): the ceiling, and the positions it declares won."""
        j = self.job
        solve = self.v_adb_solve.get() or j.get("partner")
        if solve and "--outside" not in feats:
            self.write_log("Solve using AtomicDB needs the provari that comes with Provari Solver (it knows "
                           "--outside); this one doesn't - searching without it.", "err")
            solve = False
        try:
            lookups = max(1, int(self.v_adb_lookups.get())) if solve else 0
        except ValueError:
            lookups = 300
        fen, att_white = j["fen"], j["who"] == "White"
        client = self._adb_client()
        cancel = threading.Event()
        self.prep = cancel
        q = self.prep_q

        def work():
            try:
                res = atomicdb_survey(client, fen, att_white, lookups, cancel.is_set,
                                      lambda n, k: q.put(("progress", n, k)))
                q.put(("done", res, most, solve))
            except Exception as e:
                q.put(("failed", str(e), most))
        self._busy(True)
        self.set_banner("Asking AtomicDB what it already knows about this position...", "run",
                        f"Up to {lookups:,} lookups first, about {max(1, round(lookups / 15))} s; more "
                        "follow during the search, where it is working." if solve else "")
        self.set_status("Asking AtomicDB...")
        threading.Thread(target=work, daemon=True).start()

    def _prep_event(self, m):
        kind = m[0]
        if kind == "progress":
            self.set_status(f"Asking AtomicDB...  {m[1]:,} positions looked up, {m[2]:,} declared won")
            return
        cancelled = self.prep is None or self.prep.is_set()
        self.prep = None
        self._busy(False)
        if cancelled:
            if self.campaign is not None:
                self.campaign = None
                self.write_log("Solve in pieces paused. Press Solve on the same position to carry on.", "warn")
            self._queue_done("", stopped=True)
            self.set_banner("Stopped before the search started.", "warn")
            self.set_status("Ready")
            self.chain = None
            return
        most = m[2] if kind == "done" else m[2]
        if kind == "failed":
            self.write_log(f"AtomicDB couldn't be asked ({m[1]}) - searching without it.", "err")
            return self._start_prove(most)
        res, solve = m[1], m[3]
        who = self.job["who"]
        if self.job.get("campaign") and self.campaign is not None:
            row = res["row"] or {}
            budget = self.campaign.most_for(self.job["campaign"])
            within = budget is None or (res["ceiling"] is not None and res["ceiling"] <= budget)
            if within and row.get("status") == ("WHITE_WIN" if who == "White" else "BLACK_WIN"):
                k = self.job["campaign"]
                mate = f" (mate in {res['ceiling']})" if res["ceiling"] else ""
                self.write_log(f"AtomicDB has already solved this piece{mate}.", "good")
                self.campaign.won(k, res["ceiling"], by="AtomicDB")
                return self._campaign_next()
        if solve:  # the search goes on looking things up where it works (LiveLookups)
            self.job["found"], self.job["looked"], self.job["live"] = res["found"], res["looked"], True
        row = res["row"]
        if row is None:
            self.write_log("AtomicDB doesn't have this position in its tree yet.", "cmd")
        else:
            st = row.get("status")
            self.write_log(f"AtomicDB: {st.replace('_', ' ').lower() if st else 'unknown'}"
                           + (f" (mate in {res['ceiling']})" if res["ceiling"] else ""), "cmd")
        if self.v_adb_ceiling.get() and not self.job.get("campaign"):  # (a piece's no-win must be a real one)
            c = res["ceiling"]
            if c:
                if most is None or c < most:
                    most = c
                self.write_log(f"AtomicDB knows a win in {c} for {who}: searching for wins in at most "
                               f"{most} moves.", "good")
            else:
                self.write_log("AtomicDB knows no win here yet, so there is no ceiling.", "cmd")
        if self.job.get("shorter"):
            c, st = res["ceiling"], (row or {}).get("status")
            if st != ("WHITE_WIN" if who == "White" else "BLACK_WIN") or not c:
                why = ("AtomicDB hasn't solved this position yet" if st not in ("WHITE_WIN", "BLACK_WIN")
                       else "AtomicDB declares it won for the other side" if c or st else "")
                if not why:
                    why = "AtomicDB gives no mate count for it"
                self.write_log(f"Make shorter for AtomicDB: {why} - there is no mate to beat. Use Prove "
                               "(with Work with AtomicDB) instead.", "err")
                self.set_banner(f"Nothing to make shorter: {why}.", "warn")
                self.set_status("Ready")
                self.chain = None
                self._queue_done("Nothing to make shorter", stopped=True)
                return
            if c <= 1:
                self.write_log("AtomicDB already shows mate in 1: it can't get shorter.", "good")
                self.set_banner("AtomicDB already shows mate in 1 - it can't get any shorter.", "win")
                self.set_status("Ready")
                self.chain = None
                self._queue_done("Already mate in 1", stopped=True)
                return
            most = c - 1 if most is None else min(most, c - 1)
            if self.chain is not None:
                self.chain["adb"] = c
            self.write_log(f"AtomicDB's fastest win here: mate in {c}. Searching for a win in {most} moves or "
                           "fewer, with AtomicDB's solved positions to help; each shorter win is saved, until "
                           "you press Stop.", "good")
        if solve:
            self.write_log(f"AtomicDB: looked up {res['lookups']:,} positions near this one; "
                           f"{len(res['found']):,} are declared won, and provari takes them as settled. "
                           "It keeps looking positions up during the search, along the line provari is "
                           "working on.", "good")
        self._start_prove(most)

    # ---- solve in pieces (PiecesCampaign) ----

    def _campaign_start(self, fen, most=None):
        exe = self.exe()
        feats = provari_features(exe)
        if "--outside" not in feats or "--partial" not in feats:
            self.write_log("Solve in pieces needs the provari that comes with Provari Solver (it knows --outside "
                           "and --partial); this one doesn't.", "err")
            self.set_banner("Solve in pieces needs the provari that comes with this app.", "warn")
            return
        try:
            minutes = max(0.1, float(self.v_piece_minutes.get()))
        except ValueError:
            messagebox.showwarning(APP_NAME, "Minutes a piece must be a number.")
            return
        who = self.job["who"]
        c = PiecesCampaign.load(fen, who)
        if c is not None and c.state.get("most") != most:
            # a different move limit: what was settled under the old one may not hold under this one
            self.write_log(f"Max moves changed ({c.state.get('most') or 'none'} -> {most or 'none'}): solving in "
                           "pieces starts again for this position.", "warn")
            c = None
        if c is not None:
            c.state["minutes"] = minutes
            n = c.counts()
            self.write_log(f"Solving in pieces, carrying on: {n.get('won', 0)} piece{'s' if n.get('won', 0) != 1 else ''} "
                           f"won, {n.get('todo', 0)} waiting, {n.get('split', 0)} split; "
                           f"{len(c.state['verdicts']):,} positions settled so far.", "head")
        else:
            c = PiecesCampaign(fen, who, minutes, most)
            c.save()
            self.write_log(f"Solving in pieces: {fen}  ({who} to win"
                           + (f" within {most} moves" if most else "") + f"; up to {minutes:g} min a piece)", "head")
        self.campaign = c
        self.campaign_base = {k: self.job[k] for k in ("exe", "threads", "memory", "tb")}
        self.chain = None
        self._campaign_next()

    def _campaign_next(self):
        c = self.campaign
        if c is None:
            return
        k = c.next_piece()
        if k is None:
            return self._campaign_end()
        p = c.pieces[k]
        c.state["searches"] += 1
        c.save()
        n = c.counts()
        line = c.line_to(k)
        closing = p["status"] == "split"
        what = ("the starting position" if k == c.state["root"] else f"after {line}")
        self.write_log("")
        self.write_log(f"Piece: {what}" + (" - closing it, its pieces are all won" if closing else
                                           f" (depth {p['depth']}" + (f", at least {p['bound']} moves" if p.get('bound') else "")
                                           + ")") + f"   [won {n.get('won', 0)}, waiting {n.get('todo', 0) + (0 if closing else -1)}]",
                       "head")
        most = c.most_for(k)
        if most is not None and most < 1:
            # no moves left for it under Max moves: it can't be won within the limit
            self.write_log("No moves left for this piece under Max moves: the move above it is dropped.", "warn")
            c.held(k)
            return self._campaign_next()
        j = dict(self.campaign_base)
        who = c.state["attacker"]
        j.update(fen=p["fen"], seconds=float(c.minutes_for(k) * 60), unlimited=False, shorten=False,
                 attacker=who, who=who, campaign=k, max_moves=c.state.get("most"))
        self.job = j
        feats = provari_features(j["exe"])
        j["partial"] = True
        j["partner"] = self.v_adb_partner.get() and "--outside" in feats
        if j["partner"] and not (self.adb_user and self.adb_pass):
            j["partner"] = False
        self.campaign_banner = (
            f"Solving in pieces - {what}" + (" (closing it)" if closing else ""), "run",
            f"This piece gets up to {c.minutes_for(k):g} min (less if its memory fills first). Pieces won: {n.get('won', 0)}, "
            f"waiting: {max(0, n.get('todo', 0) - (0 if closing else 1))}. Stop pauses; Solve carries on.")
        if self.v_adb_ceiling.get() or self.v_adb_solve.get() or j["partner"]:
            self._atomicdb_first(most, feats)
        else:
            self._start_prove(most)

    def _campaign_result(self, stopped, proof, mate, nowin, partial, rc, both, full=False):
        c = self.campaign
        k = (self.job or {}).get("campaign")
        if c is None or k is None or k not in c.pieces:
            return
        if stopped:
            c.save()
            self.campaign = None
            self.write_log("Solve in pieces paused. Press Solve on the same position to carry on.", "warn")
            self._queue_done("", stopped=True)
            self.set_banner("Solve in pieces paused - press Solve on the same position to carry on.", "warn")
            return
        if proof:
            c.won(k, mate, proof)
            self.write_log(f"Piece won: {c.line_to(k) or 'the starting position'} - {mate} moves.", "good")
            if not self.job.get("partner") and self.adb_user and self.adb_pass:
                self._partner_share(proof)  # to AtomicDB at once
            return self._campaign_next()
        if nowin:
            c.held(k)
            if k == c.state["root"]:
                return self._campaign_next()
            self.write_log("provari proved this piece can't be won: the move above it is dropped, and "
                           "the position above is searched for another.", "warn")
            return self._campaign_next()
        if partial and c.too_deep(k):
            c.abandon(k)
            self.write_log(f"This line has gone {c.MAX_DEPTH} pieces deep without a win: it's given up, and the "
                           "position above it is searched for another move.", "warn")
            return self._campaign_next()
        if partial and os.path.isfile(partial):
            exe, tb = self.campaign_base["exe"], self.campaign_base["tb"]
            self.set_status("Reading the partial proof to split it...")

            def work():
                try:
                    r = subprocess.run([exe, "line", partial, *tb], capture_output=True, text=True,
                                       timeout=1800, **({"creationflags": 0x08000000} if IS_WIN else {}))
                    lines = [x for x in r.stdout.splitlines() if x.startswith("{")]
                    shown = json.loads(lines[-1]) if lines else None
                    err = (r.stderr or r.stdout).strip()[-300:]
                except Exception as e:  # noqa
                    shown, err = None, str(e)
                self.campaign_q.put(lambda: self._campaign_split(k, partial, shown, err))
            threading.Thread(target=work, daemon=True).start()
            return
        why = "the search ended with nothing to split" if rc == 0 else "provari reported a problem"
        c.failed(k, why)
        self.write_log(f"This piece's search ended with nothing to go on ({why}).", "err")
        self._campaign_next()

    def _campaign_split(self, k, partial, shown, err):
        c = self.campaign
        if c is None:
            return
        if not shown or "defences" not in shown:
            c.failed(k, f"its partial proof couldn't be read: {err}")
            self.write_log(f"The partial proof couldn't be read ({err}).", "err")
            return self._campaign_next()
        defences = [(d[0], d[1]) for d in shown["defences"]]
        if "open_defences" in shown:
            open_sans = set(shown["open_defences"])
        else:  # an older provari: take every defence as open (those proven are quick to win again)
            open_sans = {d[0] for d in defences}
        made = c.split(k, shown.get("move"), defences, open_sans)
        proven = len(defences) - len([d for d in defences if d[0] in open_sans])
        mv = shown.get("move")
        self.write_log(f"Split{f' after {mv}' if mv else ''}: {made} new piece{'s' if made != 1 else ''}, "
                       f"{proven} repl{'ies' if proven != 1 else 'y'} already proven (kept as settled).", "good")
        if self.adb_user and self.adb_pass and proven:
            # what the partial proof did prove goes to AtomicDB too
            rec = self._rec(partial)
            try:
                rec["confirmed"] = (self.v_adb_mode.get(), int(self.v_adb_reach.get()))
            except ValueError:
                rec["confirmed"] = (self.v_adb_mode.get(), 12)
            self.share_start(preview=False, proof=partial)
        self._campaign_next()

    def _campaign_end(self):
        c = self.campaign
        self.campaign = None
        if c is None:
            return
        st = c.state
        root = c.pieces[st["root"]]
        took = fmt_duration(time.time() - st["started"])
        if st["result"] == "won":
            self.set_banner(f"\u2714  Solved in pieces: {st['attacker']} wins"
                            + (f" within {root['mate']} moves" if root.get("mate") else ""), "win",
                            f"{st['searches']} searches over {took}; every piece was shared with AtomicDB.")
            if root.get("proof"):
                self.set_proof(root["proof"])
            self.write_log(f"Solved in pieces after {st['searches']} searches ({took}).", "good")
        elif st["result"] == "held":
            if st.get("most"):
                self.set_banner(f"\u2716  provari proved {st['attacker']} has no win within {st['most']} moves here.",
                                "lose")
            else:
                self.set_banner(f"\u2716  provari proved {st['attacker']} has no win here.", "lose")
        elif st["result"] == "not found":
            self.set_banner("Solve in pieces found no win in the lines it tried.", "warn",
                            "Some lines went too deep and were given up, so this isn't a proof that there is "
                            "no win. Pieces won stay settled (and shared).")
        else:
            bad = [p for p in c.pieces.values() if p["status"] == "given up"]
            why = bad[0].get("last_problem") if bad else "nothing left to try"
            self.set_banner("Solve in pieces stopped: a piece could not be split further.", "warn",
                            f"{why}. Pieces won so far stay settled (and shared).")
        self._add_history(f"Solve in pieces: {st['result']}", root.get("proof"))
        self.set_status("Ready")
        self._queue_done(f"Solve in pieces: {st['result']}"
                         + (f" (within {root['mate']} moves)" if st["result"] == "won" and root.get("mate") else ""),
                         proof=root.get("proof"))

    def _partner_share(self, proof):
        """Work with AtomicDB, the end: share the win so that AtomicDB re-solves the position itself.
        Each proof once. (This runs a moment after its search ends, when Solve in pieces may already
        be searching the next piece: it used to mark that search as shared, and that piece's win then
        went unshared.)"""
        done = self.__dict__.setdefault("_partner_shared", set())
        if proof in done:
            return
        done.add(proof)
        rec = self._rec(proof)
        try:
            reach = int(self.v_adb_reach.get())
        except ValueError:
            reach = 12
        rec["confirmed"] = (self.v_adb_mode.get(), reach)
        self.write_log("Sharing the win with AtomicDB, so that its workers re-solve the position "
                       "(AtomicDB tab).", "good")
        self._share_select(proof)
        self.share_start(preview=False, proof=proof)

    def _live_send(self):
        """Hand provari the verdicts the lookups during the search have found."""
        lines = []
        try:
            while len(lines) < 500:
                lines.append(self.live.out.get_nowait())
        except queue.Empty:
            pass
        proc = self.runner.proc
        if lines and self.job and self.job.get("max_moves"):
            # under Max moves, only verdicts with a mate count (see _launch_prove)
            att = self.job["who"].lower()
            lines = [x for x in lines if len(x.split("\t")) >= 3 or x.split("\t")[1].lower() != att]
        if lines and proc is not None and proc.stdin is not None:
            try:
                proc.stdin.write("".join(f"outside {x}\n" for x in lines).encode())
                proc.stdin.flush()
            except (OSError, ValueError):
                pass
        pt = self.partner
        if pt is not None:
            t0, sent0, solved0 = self._partner_noted
            solved = pt.solved()
            if time.time() - t0 > 60:
                skipped = (f"; {len(pt.searched):,} positions provari sat on were already searched by "
                           "AtomicDB, so they weren't sent again" if pt.searched else "")
                paced = (f" Requests are paced to the workers: {REQUEST_PACE.describe(1)}."
                         if pt.paced and REQUEST_PACE is not None else "")
                self.write_log(f"Working with AtomicDB: {pt.sent:,} positions sent to its workers "
                               f"({pt.waiting():,} waiting), {solved:,} solved by them; "
                               f"{self.live.lookups:,} looked up during the search and {self.live.added:,} "
                               f"AtomicDB wins handed to provari{skipped}.{paced}", "good")
                self._partner_noted = (time.time(), pt.sent, solved)
            if pt.problem:
                self.write_log(f"AtomicDB: {pt.problem}", "err")
                pt.problem = ""
        t, n = self._live_noted
        if self.live.added > n and time.time() - t > 30:
            self.write_log(f"AtomicDB, during the search: {self.live.lookups:,} positions looked up along "
                           f"provari's line, {self.live.added:,} more declared won and handed to provari.",
                           "cmd")
            self._live_noted = (time.time(), self.live.added)

    SPARE_MB = 1024   # memory left free for Windows and other programs when the app starts provari

    def _export_need(self, proof):
        """About the memory provari needs to read a proof out to PGN (for sharing), in MB. A provari
        that writes the tree as it goes needs little (under 300 MB for a 325 KB mate in 52); an older
        one holds the whole tree, which grows far faster than the proof (over 6 GB for that one)."""
        try:
            size = os.path.getsize(proof)
        except OSError:
            return 512
        features = provari_features(self.exe())
        if "graph" in features:  # (453 MB for a 255 KB mate in 49)
            return max(300, int(size * 2500 / 2 ** 20))
        if "pgn-streams" in features:
            return max(300, int(size * 1500 / 2 ** 20))
        return max(300, int(size * 20000 / 2 ** 20))

    def _search_memory(self, wanted):
        """The memory a search gets: what's set, unless less is free. Room is kept for Windows and other
        programs (SPARE_MB) and for a proof waiting to be read for sharing, which runs beside it."""
        _, avail = self.sys.memory()
        if not avail:
            return wanted
        reserve = self.SPARE_MB
        waiting = list(self._sharepgn_wait)  # (one being read already shows in what's free)
        if waiting:
            reserve += max(self._export_need(p) for p in waiting)
        mem = max(256, min(wanted, int(avail - reserve)))
        if mem < wanted:
            self.write_log(f"Memory: {avail / 1024:.1f} GB free, so this search gets {mem:,} MB rather than "
                           f"{wanted:,} (keeping {reserve / 1024:.1f} GB for other programs"
                           + (" and a proof waiting to be shared" if waiting else "") + ").", "cmd")
        return mem

    def _launch_prove(self, most):
        j = self.job
        os.makedirs(PROOFS_DIR, exist_ok=True)
        stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
        self.pending_proof = os.path.join(PROOFS_DIR, f"proof-{stamp}.pvr")
        self.pending_fen = j["fen"]
        self.pending_most = most
        args = [j["exe"], "prove", j["fen"], "--seconds", f"{j['seconds']:.10g}", "--threads", str(j["threads"]),
                "--proofs", self.pending_proof, "--progress", "1"]
        if j["memory"]:
            mem = self._search_memory(int(j["memory"]))
            args += ["--memory", str(mem)]
            total, _ = self.sys.memory()
            if total and mem > total * 0.5:  # provari caps all searches at half the RAM by default
                args += ["--max-memory", str(mem)]
        if j["attacker"] in ("White", "Black"):
            args += ["--attacker", j["attacker"].lower()]
        if most:
            args += ["--most", str(most)]
        if j["shorten"] and not j["unlimited"]:
            args.append("--shorten")
        pieces = self.campaign.verdict_lines() if (self.campaign is not None and j.get("campaign")) else {}
        if j.get("live") or pieces:
            # every verdict so far, those found during earlier searches of a chain too, and the pieces
            # a 'solve in pieces' campaign has settled (provari's own, with their moves: they win over
            # AtomicDB's for the same position)
            os.makedirs(CACHE_DIR, exist_ok=True)
            path = j.get("outside") or os.path.join(
                CACHE_DIR, "atomicdb-verdicts-" + datetime.datetime.now().strftime("%Y%m%d-%H%M%S") + ".txt")
            verdicts = dict(j.get("found") or {}) if j.get("live") else {}
            verdicts.update(pieces)
            if j.get("max_moves"):
                # Under Max moves the whole line counts, AtomicDB's part of it too: a verdict without
                # a mate count can't be held to the limit, so it isn't used
                # (a win for the defender has no length to hold: those stay, refuting moves)
                att = j["who"].lower()
                dropped = sum(1 for v in verdicts.values() if v[2] is None and v[1].lower() == att)
                verdicts = {k: v for k, v in verdicts.items() if v[2] is not None or v[1].lower() != att}
                if dropped and not j.get("dropped_noted"):
                    j["dropped_noted"] = True
                    self.write_log(f"Max moves: {dropped:,} AtomicDB verdict{'s' if dropped != 1 else ''} without a mate "
                                   "count left out (their lines couldn't be held to the limit).", "cmd")
            with open(path, "w", encoding="utf-8") as f:
                f.write("# positions declared won: FEN, winner, attacker moves if known\n")
                for vf, w, n in list(verdicts.values()):
                    f.write(verdict_line(vf, w, n) + "\n")
            j["outside"] = path
            args += ["--outside", path]
        # a partial proof only while no win is in hand (the first search of a chain)
        stoppable = bool(j.get("partial")) and not (self.chain and self.chain.get("best"))
        if stoppable:
            args.append("--partial")
        args += j["tb"]
        self.run_stoppable = stoppable
        started = self._run(args, "prove", budget=None if j["unlimited"] else float(j["seconds"]),
                            stoppable=stoppable or bool(j.get("live")))
        if started and j.get("live"):
            if self.live:
                self.live.stop()
            self.live = LiveLookups(self._search_client(), j["fen"], j["looked"], j["found"])
            self._live_noted = (time.time(), 0)
            if j.get("partner"):
                try:
                    most_waiting = max(1, int(self.v_adb_partner_max.get()))
                except ValueError:
                    most_waiting = 1000
                self.partner = AtomicDBPartner(self._search_client(), self.live, j["fen"], most_waiting,
                                               attacker_white=j["who"] == "White")
                self._partner_noted = (time.time(), 0, 0)
        return started

    def stop(self):
        if self.prep is not None:
            self.prep.set()
            self.set_status("Stopping...")
            return
        if self.runner.busy:
            stoppable = self.current_run == "prove" and getattr(self, "run_stoppable", False)
            if stoppable and self._partial_mode() == "ask":
                answer = messagebox.askyesnocancel(
                    APP_NAME, "Stop the search?\n\nSave what it has found so far as a partial proof? You can "
                              "explore it on the board; the lines it hasn't proven are marked open.\n\n"
                              "Yes: stop and save it.   No: stop without saving.   Cancel: keep searching.\n\n"
                              "(Settings tab: Partial proofs, to stop asking.)")
                if answer is None or not self.runner.busy:
                    return
                stoppable = bool(answer)
            self.runner.stop(grace=120 if stoppable else 0)
            self.set_status("Stopping - saving what the search found so far..." if stoppable else "Stopping...")

    def check_proof(self):
        exe = self.exe()
        if not exe:
            return
        if not self.current_proof or not os.path.isfile(self.current_proof):
            if not self.open_proof():
                return
        self.nb.select(0)
        self.write_log("")
        self.write_log(f"Verifying  {self.current_proof}", "head")
        extra = ["--outside"] if "--outside" in provari_features(exe) else []
        if self._run([exe, "check", self.current_proof] + self.tb_args() + extra, "check"):
            self.set_banner("Verifying the proof with provari's independent checker...", "run")

    def explore(self):
        exe = self.exe()
        if not exe:
            return
        if not self.current_proof or not os.path.isfile(self.current_proof):
            if not self.open_proof():
                return
        args = [exe, "line", self.current_proof]
        moves = " ".join(self.v_moves.get().split())
        if moves:
            args.append(moves)
        args += self.tb_read_args()
        self.nb.select(1)
        self._explore_set(f"Loading{' after ' + moves if moves else ''}...\n")
        self._run_aux(args, "line")

    def explore_back(self):
        moves = self.v_moves.get().split()
        self.v_moves.set(" ".join(moves[:-1]))
        self.explore()

    def explore_root(self):
        self.v_moves.set("")
        self.explore()

    def _explore_dclick(self, e):
        idx = self.explore_txt.index(f"@{e.x},{e.y}")
        line = self.explore_txt.get(f"{idx} linestart", f"{idx} lineend")
        col = int(idx.split(".")[1])
        # find the token under the cursor
        start = col
        while start > 0 and not line[start - 1].isspace():
            start -= 1
        end = col
        while end < len(line) and not line[end].isspace():
            end += 1
        tok = line[start:end].strip(",;:()[]")
        tok = re.sub(r"^\d+\.(\.\.)?", "", tok)  # drop move numbers like 12. or 12...
        if tok and (SAN_RE.match(tok) or UCI_RE.match(tok)):
            self.v_moves.set((self.v_moves.get().strip() + " " + tok).strip())
            self.explore()
        return "break"

    def _explore_set(self, text, tag=None):
        self.explore_txt.configure(state="normal")
        self.explore_txt.delete("1.0", "end")
        self.explore_txt.insert("end", text, (tag,) if tag else ())
        self.explore_txt.configure(state="disabled")

    def export_pgn(self):
        exe = self.exe()
        if not exe:
            return
        if not self.current_proof or not os.path.isfile(self.current_proof):
            if not self.open_proof():
                return
        base = os.path.splitext(os.path.basename(self.current_proof))[0]
        path = filedialog.asksaveasfilename(title="Export proof tree as PGN", defaultextension=".pgn",
                                            initialdir=os.path.dirname(self.current_proof),
                                            initialfile=base + ".pgn", filetypes=[("PGN files", "*.pgn")])
        if not path:
            return
        self.pending_pgn = path
        self.nb.select(0)
        self.write_log("")
        self.write_log(f"Exporting PGN to {path}", "head")
        self._run_aux([exe, "line", self.current_proof, "--pgn", path] + self.tb_read_args(), "pgn")

    def show_version(self):
        exe = self.exe()
        if exe:
            self.nb.select(0)
            self._run([exe, "version"], "version")

    def open_proof(self):
        path = filedialog.askopenfilename(title="Open a provari proof",
                                          initialdir=PROOFS_DIR if os.path.isdir(PROOFS_DIR) else APP_DIR,
                                          filetypes=[("provari proofs", "*.pvr *.jsonl"), ("All files", "*.*")])
        if not path:
            return False
        self.set_proof(path)
        return True

    def set_proof(self, path):
        self._set_proof(path)
        if self.banner_kind == "win":  # offer "Explore on board" next to the result
            self.set_banner(self.banner.cget("text"), "win", self.banner_detail.cget("text"))

    def _set_proof(self, path):
        self.current_proof = path
        self.v_proof_label.set(f"Proof: {path}")
        self.v_moves.set("")

    def open_proofs(self):
        os.makedirs(PROOFS_DIR, exist_ok=True)
        open_in_explorer(PROOFS_DIR)

    def browse_tb(self):
        d = filedialog.askdirectory(title="Folder with Atomic tablebases (.atbw files)",
                                    initialdir=PARENT_DIR)
        if d:
            cur = self.v_tb.get().strip()
            d = os.path.normpath(d)
            if cur and d not in cur.split(TB_SEP) and messagebox.askyesno(
                    APP_NAME, "Add this folder to the existing tablebase folders?\n(No replaces them.)"):
                self.v_tb.set(cur + TB_SEP + d)
            else:
                self.v_tb.set(d)
            self.v_use_tb.set(True)

    def browse_exe(self):
        p = filedialog.askopenfilename(title="Find provari", initialdir=PARENT_DIR,
                                       filetypes=[("provari", EXE_NAME), ("Programs", "*.exe"), ("All files", "*.*")])
        if p:
            self.v_exe.set(os.path.normpath(p))
            self.save_settings()

    def autodetect(self):
        exe, tb = find_provari(), find_tablebases()
        if exe:
            self.v_exe.set(exe)
        if tb:
            self.v_tb.set(tb)
        messagebox.showinfo(APP_NAME, f"provari: {exe or 'not found'}\nTablebases: {tb or 'not found'}")

    # ---- history
    def _refresh_history(self):
        self.hist.delete(*self.hist.get_children())
        for i, h in enumerate(reversed(self.history)):
            self.hist.insert("", "end", iid=str(len(self.history) - 1 - i),
                             values=(h.get("when", ""), h.get("result", ""), h.get("fen", "")))

    def _add_history(self, result, proof):
        self.history.append({"when": datetime.datetime.now().strftime("%Y-%m-%d %H:%M"),
                             "fen": self.pending_fen, "result": result, "proof": proof or ""})
        self.history = self.history[-300:]
        save_json(HISTORY_FILE, self.history)
        self._refresh_history()

    def _hist_open(self, _e=None):
        sel = self.hist.selection()
        if not sel:
            return
        h = self.history[int(sel[0])]
        if self.mode == "edit":
            self._leave_edit()
        if self.mode == "proof":
            self.close_proof()
        fen = h.get("fen", START_FEN)
        node = self._find_node(fen)
        if node is not None:
            self.game.current = node
            self.refresh_position()
        elif self._confirm_replace():
            try:
                self.new_game(fen)
            except ValueError:
                return
        else:
            return
        if h.get("proof") and os.path.isfile(h["proof"]):
            self.set_proof(h["proof"])
            self.set_banner(f"Loaded from history: {h.get('result', '')}", "info")
        else:
            self.set_banner(f"Loaded from history: {h.get('result', '')}  (no proof file)", "info")

    def clear_history(self):
        if messagebox.askyesno(APP_NAME, "Clear the history list? (Proof files are kept.)"):
            self.history = []
            save_json(HISTORY_FILE, self.history)
            self._refresh_history()

    # ---- queue: positions solved one after another
    def _refresh_queue(self):
        self.qtree.delete(*self.qtree.get_children())
        for i, q in enumerate(self.queue):
            st = {"waiting": "waiting", "running": "▶ solving..."}.get(q.get("status"), q.get("result") or q.get("status"))
            fin = time.strftime("%a %H:%M", time.localtime(q["finished"])) if q.get("finished") else ""
            self.qtree.insert("", "end", iid=str(i), values=(i + 1, st, fin, q["fen"]))
        save_json(QUEUE_FILE, self.queue)
        self.btn_queue.configure(text="Stop queue" if self.queue_running else "Start queue")

    def _queue_add(self, fens):
        added = 0
        for fen in fens:
            fen = fen.strip()
            if not fen or fen.startswith("#"):
                continue
            problem = self._position_problem(fen)
            if problem:
                messagebox.showwarning(APP_NAME, f"Not added: {fen}\n\n{problem}")
                continue
            self.queue.append({"fen": fen, "status": "waiting", "added": time.time()})
            added += 1
        self._refresh_queue()
        return added

    # ---- Fill in mate counts (FillJob)
    def fill_toggle(self):
        job = self.fill_job
        if job is not None and job.is_alive():
            job.stop()
            self.v_fill.set("Stopping...")
            return
        if not (self.adb_user and self.adb_pass):
            messagebox.showinfo(APP_NAME, "Sign in to AtomicDB first (AtomicDB tab, Options).")
            return
        exe = self.exe()
        if not exe or not os.path.isfile(exe):
            messagebox.showwarning(APP_NAME, "provari wasn't found (Settings tab).")
            return
        if "graph" not in provari_features(exe):
            messagebox.showwarning(APP_NAME, "Fill in mate counts needs the newer provari (with line --graph). "
                                             "Replace provari.exe with the latest build.")
            return
        fen = self.current_fen()
        if self.fill_log.get("1.0", "end").strip():
            self._fill_write("")
        self._fill_write(f"{time.strftime('%b %d %H:%M')}  Filling in AtomicDB's mate counts:  {fen}", "head")
        try:
            most = self._int(self.v_adb_max, "Most waiting at once", 1)
        except ValueError:
            most = 1000
        self.fill_job = FillJob(self.fill_q, self._adb_client(), exe, fen, max_waiting=most, pace=REQUEST_PACE)
        self.fill_job.start()
        self.btn_fill.configure(text="■  Stop", style="TButton")
        self.v_fill.set("Starting...")
        self.v_fill_pos.set(fen)
        self.fill_bar.configure(maximum=1, value=0)
        self._fill_steps(1)

    def _fill_event(self, ev):
        job = self.fill_job
        if "log" in ev:
            self._fill_write(ev["log"], ev.get("tag"))
        if "step" in ev:
            self._fill_steps(ev["step"])
            self.fill_bar.configure(maximum=1, value=0)
        if "bar" in ev:
            done, total = ev["bar"]
            self.fill_bar.configure(maximum=max(1, total), value=min(done, total))
        if "phase" in ev:
            self.v_fill.set(ev["phase"])
        if "confirm" in ev and job is not None:
            c = ev["confirm"]
            job.answer = messagebox.askyesno(
                APP_NAME, f"{c['side']} mates in {c['total']} here with best play, by provari's count.\n\n"
                          f"For AtomicDB to show it, {c['todo']:,} position{'s' if c['todo'] != 1 else ''} "
                          f"(in the lines down from {c['endings']:,} tablebase position"
                          f"{'s' if c['endings'] != 1 else ''}) need analysing. Ask AtomicDB for them now?")
            job.answered.set()
        if "done" in ev:
            self.v_fill.set(ev["done"])
            self.btn_fill.configure(text="▶  Fill in mate counts", style="Accent.TButton")
            if ev.get("ok"):
                self._fill_steps(None, done_all=True)
                self.fill_bar.configure(maximum=1, value=1)
            if ev.get("warn"):
                self._fill_write(f"{ev['done']}.", "err")

    def queue_add_current(self):
        self._queue_add([self.current_fen()])

    def queue_add_many(self):
        win = tk.Toplevel(self.root)
        win.title("Add positions to the queue")
        win.transient(self.root)
        ttk.Label(win, text="One FEN per line:").pack(anchor="w", padx=10, pady=(10, 4))
        txt = tk.Text(win, width=90, height=12)
        txt.pack(fill="both", expand=True, padx=10)

        def ok():
            n = self._queue_add(txt.get("1.0", "end").splitlines())
            win.destroy()
            self.set_status(f"Added {n} position{'s' if n != 1 else ''} to the queue.")
        ttk.Button(win, text="Add", style="Accent.TButton", command=ok).pack(anchor="e", padx=10, pady=10)

    def queue_open(self, _e=None):
        """Show the selected queue position on the board (and its proof, if it was won)."""
        sel = self.qtree.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Select a position in the queue first.")
            return
        q = self.queue[int(sel[0])]
        if self.mode == "edit":
            self._leave_edit()
        if self.mode == "proof":
            self.close_proof()
        node = self._find_node(q["fen"])
        if node is not None:
            self.game.current = node
            self.refresh_position()
        elif self._confirm_replace():
            try:
                self.new_game(q["fen"])
            except ValueError:
                return
        else:
            return
        proof = q.get("proof")
        if not proof:
            # (positions queued before the queue kept proofs: Solve in pieces saved the winning one)
            for who in ("White", "Black"):
                st = load_json(PiecesCampaign.path_for(q["fen"], who), None)
                if st and st.get("result") == "won":
                    proof = (st["pieces"].get(st["root"]) or {}).get("proof")
                    break
        have = bool(proof and os.path.isfile(proof))
        self.set_banner(f"From the queue: {q.get('result') or q.get('status')}", "win" if have else "info")
        if have:
            self.set_proof(proof)  # (after the banner: a won one offers Explore on board)

    def queue_remove(self):
        for iid in sorted((int(x) for x in self.qtree.selection()), reverse=True):
            if self.queue[iid].get("status") != "running":
                del self.queue[iid]
        self._refresh_queue()

    def queue_clear_done(self):
        self.queue = [q for q in self.queue if q.get("status") in ("waiting", "running")]
        self._refresh_queue()

    def queue_toggle(self):
        if self.queue_running:
            self.queue_running = False
            self._refresh_queue()
            self.write_log("The queue stops after the position it's on (press Stop to end that one now).", "warn")
            return
        if not any(q.get("status") == "waiting" for q in self.queue):
            messagebox.showinfo(APP_NAME, "The queue has no positions waiting. Add some first.")
            return
        if self.runner.busy or self.prep is not None or self.campaign is not None:
            messagebox.showinfo(APP_NAME, "A search is running: the queue can start once it has finished.")
            return
        self.queue_running = True
        self._refresh_queue()
        self._queue_next()

    def _queue_next(self):
        if not self.queue_running:
            return
        item = next((q for q in self.queue if q.get("status") == "waiting"), None)
        if item is None:
            self.queue_running = False
            self._refresh_queue()
            self.write_log("The queue is finished.", "good")
            return
        if self.mode == "edit":
            self._leave_edit()
        if self.mode == "proof":
            self.close_proof()
        try:
            self.new_game(item["fen"])
        except ValueError as e:
            item.update(status="failed", result=f"bad position: {e}")
            return self._queue_next()
        item.update(status="running", started=time.time())
        self._refresh_queue()
        self.write_log("")
        self.write_log(f"Queue: position {self.queue.index(item) + 1} of {len(self.queue)}", "head")
        self.solve()
        if not (self.runner.busy or self.prep is not None or self.campaign is not None):
            # it didn't start (a setting or sign-in problem): the queue stops here
            item.update(status="waiting")
            self.queue_running = False
            self._refresh_queue()

    def _queue_done(self, result, stopped=False, proof=None):
        """The search (or campaign) for the queue's current position has ended."""
        item = next((q for q in self.queue if q.get("status") == "running"), None)
        if item is None:
            return
        if stopped:
            item["status"] = "waiting"  # stopped by hand: it stays in the queue, and the queue stops
            self.queue_running = False
        else:
            item.update(status="done", result=result, finished=time.time(), proof=proof)
        self._refresh_queue()
        if self.queue_running:
            self.root.after(3000, self._queue_next)

    # ---- process output
    def _poll(self):
        try:
            while True:
                msg = self.runner.q.get_nowait()
                kind = msg[0]
                if kind == "status":
                    self.set_status(msg[2][:160])
                    if self.current_run == "prove":
                        self.last_status = msg[2]
                        if self.live is not None and self.job:
                            fens = line_positions(self.job["fen"], msg[2])
                            self.live.offer(fens)
                            if self.partner is not None:
                                self.partner.line(fens)
                elif kind == "line":
                    _, stream, text = msg
                    (self.out_lines if stream == "out" else self.err_lines).append(text)
                    if self.current_run not in ("line", "pgnload"):
                        self.write_log(text, "err" if stream == "err" and self._looks_error(text) else None)
                elif kind == "done":
                    self._finished(msg[1], msg[2])
                elif kind == "proof":
                    self._proof_ready(msg[1], msg[2])
                elif kind == "proofprogress":
                    self._aux_status(f"Opening the proof... {msg[2]:.0%}")
                    if not self.runner.busy:
                        self.progress.configure(value=msg[2] * 1000)
        except queue.Empty:
            pass
        try:
            while True:
                self._share_event(self.share_q.get_nowait()[1])
        except queue.Empty:
            pass
        try:
            while True:
                self._fill_event(self.fill_q.get_nowait())
        except queue.Empty:
            pass
        try:
            while True:
                self._prep_event(self.prep_q.get_nowait())
        except queue.Empty:
            pass
        try:
            while True:
                fn = self.campaign_q.get_nowait()
                fn()
        except queue.Empty:
            pass
        if self.live is not None:
            self._live_send()
        try:
            while True:
                msg = self.aux.q.get_nowait()
                if msg[0] == "line":
                    (self.aux_out if msg[1] == "out" else self.aux_err).append(msg[2])
                elif msg[0] == "done":
                    self._aux_finished(msg[1], msg[2])
        except queue.Empty:
            pass
        if self.runner.busy:
            el = time.time() - (self.chain["start"] if self.chain else self.run_started)
            if self.run_budget:
                self.progress.configure(value=min(1000, el / self.run_budget * 1000))
                self.v_elapsed.set(f"{el:5.0f} / {self.run_budget:g} s")
            else:
                self.v_elapsed.set(fmt_duration(el))
        self.root.after(100, self._poll)

    @staticmethod
    def _looks_error(text):
        t = text.lower()
        return "error" in t or "cannot" in t or "bad " in t or "unknown" in t

    def _finished(self, tag, rc):
        stopped = self.runner.stopped
        if tag == "prove" and self.partner is not None:
            pt, self.partner = self.partner, None
            pt.stop()
            self.write_log(f"Worked with AtomicDB: {pt.sent:,} positions sent to its workers, "
                           f"{pt.solved():,} solved by them. AtomicDB keeps them: a new search picks up "
                           "from there.", "good")
        if tag == "prove" and self.live is not None:
            live, self.live = self.live, None
            live.stop()
            if live.lookups:
                self.write_log(f"AtomicDB, during the search: {live.lookups:,} positions looked up along "
                               f"provari's line, {live.added:,} more declared won and handed to provari.", "cmd")
        self.runner.proc = None
        self._awake("search", False)
        self.progress.stop()
        self.progress.configure(mode="determinate", value=0 if stopped else 1000)
        self._busy(False)
        out = "\n".join(self.out_lines)
        err = "\n".join(self.err_lines)
        both = out + "\n" + err
        el = self.run_elapsed = time.time() - self.run_started
        self.v_elapsed.set(fmt_duration(el))
        if tag == "prove":
            self._finish_prove(rc, out, err, both, stopped)
        elif tag == "check":
            self._finish_check(rc, both, stopped)
        elif tag == "line":
            if rc == 0 and out.strip():
                self._explore_set(out.rstrip() + "\n")
            else:
                self._explore_set((err or out or f"provari exited with code {rc}").rstrip() + "\n", "err")
            self.set_status("Ready")
        elif tag == "pgnload":
            self._pgn_loaded(rc)
        elif tag == "pgn":
            if rc == 0 and os.path.isfile(getattr(self, "pending_pgn", "")):
                self.write_log(f"PGN written to {self.pending_pgn}", "good")
                self.set_banner(f"PGN saved: {os.path.basename(self.pending_pgn)}", "win")
            else:
                self.write_log(f"PGN export failed (code {rc}).", "err")
            self.set_status("Ready")
        else:
            self.set_status("Ready")

    def _finish_prove(self, rc, out, err, both, stopped):
        proof = self.pending_proof if os.path.isfile(self.pending_proof) else None
        m_win = re.search(r"\b(White|Black) (?:mates in \d+|wins within \d+ moves?)(?:, shortened from \d+)?", both)
        m_len = re.search(r"\b(?:mates in|wins within) (\d+)", both)
        m_long = re.search(r"Longest line:\s*(.+)", both)
        m_nowin = re.search(r"\b(White|Black) has no win[^,.\n]*", both)
        m_notfound = re.search(r"No win found for[^\n]*", both)
        m_over = re.search(r"The game is over:[^\n]*", both)
        m_hard = re.search(r"Hardest line:\s*(.+)", both)
        m_full = re.search(r"filled (their|its) memory", both)
        m_part = re.search(r"Partial proof written to (.+?) \(([\d.,]+[kMG]?) moves?, ([\d.,]+[kMG]?) "
                           r"positions? left open\)", both)
        partial = m_part.group(1).strip() if m_part and os.path.isfile(m_part.group(1).strip()) else None
        m_outside = re.search(r"It ends lines at (\d+) positions? an outside verdict wins", both)
        took = fmt_duration(self.run_elapsed)
        part_note = (f"Partial proof saved: what the search had proven, with {m_part.group(3)} positions "
                     "still open - explore it on the board." if partial else "")

        if m_win and proof and m_len:  # name the file after the win's length, e.g. proof-...-in15.pvr
            named = proof[:-4] + f"-in{m_len.group(1)}.pvr"
            try:
                os.replace(proof, named)
                proof = named
            except OSError:
                pass

        if self.chain is not None:
            if self._chain_step(stopped, proof, m_win, m_len, m_long, m_nowin, m_full, took):
                return

        if partial:
            self.write_log(f"Partial proof saved: {partial}  ({m_part.group(2)} moves written, "
                           f"{m_part.group(3)} positions still open)", "good")
        if stopped:
            detail = part_note or (f"Last progress: {self.last_status}" if self.last_status else "")
            self.set_banner(f"Stopped after {took} - no win found yet." + (
                "" if partial else " (A stopped search writes no proof.)"), "warn", detail)
            self.write_log(f"Stopped by you after {took}." + (f"  Last progress: {self.last_status}"
                                                               if self.last_status else ""), "err")
            result = f"Stopped after {took}"
        elif m_win:
            head = m_win.group(0).strip()
            detail = f"Line: {m_long.group(1).strip()}" if m_long else ""
            if m_outside:
                n_out = int(m_outside.group(1))
                detail = (detail + "\n" if detail else "") + (
                    f"It rests on {n_out} position{'s' if n_out != 1 else ''} declared won outside it "
                    "(AtomicDB's verdicts, or Solve in pieces' own pieces) - "
                    "share it with AtomicDB so its workers can close this position.")
            m_err = re.search(r"^error: (.+)$", both, re.M)
            if proof:
                self.set_banner(f"\u2714  {head}", "win", detail)
            else:
                # The search proved the win, but provari couldn't write the proof out.
                why = m_err.group(1).strip() if m_err else "provari wrote no proof file"
                self.set_banner(f"{head} - but the proof couldn't be written.", "warn",
                                part_note or f"provari: {why}")
                self.write_log(f"The win was found, but no proof was written: {why}", "err")
            result = head if proof else head + " (no proof written)"
            if proof and self.job and (self.job.get("partner") or (self.queue_running and self.adb_user
                                                                    and self.adb_pass and not self.job.get("campaign"))):
                self.root.after(500, lambda p=proof: self._partner_share(p))  # (a queue shares every win)
            if proof:
                self.set_proof(proof)
                self.write_log(f"Proof saved: {proof}   (Proof tab: verify / explore / PGN)", "good")
        elif m_nowin:
            result = m_nowin.group(0).strip()
            self.set_banner(f"\u2716  {result} - provari proved there is no forced win.", "lose")
        elif m_over:
            result = m_over.group(0).strip()
            self.set_banner(result, "info")
        elif m_full:
            result = f"Memory full after {took}"
            detail = f"Hardest line: {m_hard.group(1).strip()}" if m_hard else (
                f"Last progress: {self.last_status}" if self.last_status else "")
            self.set_banner(f"The search filled its memory after {took} without "
                            "finding a win. Close other programs or raise Memory to search further.", "warn",
                            part_note or detail)
        elif m_notfound:
            result = "No win found in time"
            detail = f"Hardest line: {m_hard.group(1).strip()}" if m_hard else ""
            self.set_banner("No win found within the time budget. Try more time, threads or memory.", "warn",
                            part_note or detail)
        elif rc != 0:
            msg = (err.strip() or out.strip() or f"exit code {rc}").splitlines()[-1]
            result = "Error"
            self.set_banner(f"provari reported a problem: {msg}", "lose")
        else:
            result = (out.strip().splitlines() or ["Finished"])[0][:120]
            self.set_banner(result, "info")
        if partial and not proof:
            self.set_proof(partial)
            result += "  (partial proof)"
        self._add_history(result, proof or partial)  # stopped runs are kept in the history too
        self.set_status("Ready")
        if not (self.job and self.job.get("campaign")):
            self._queue_done(result, stopped, proof)
        if self.campaign is not None and self.job and self.job.get("campaign"):
            mate = int(m_len.group(1)) if (m_win and m_len) else None
            self.root.after(300, lambda: self._campaign_result(
                stopped, proof if m_win else None, mate, bool(m_nowin), partial, rc, both, bool(m_full)))

    def _chain_step(self, stopped, proof, m_win, m_len, m_long, m_nowin, m_full, took):
        """One search of a 'keep looking for shorter wins' chain has ended. True if handled here."""
        c = self.chain
        who = self.job["who"]
        total = fmt_duration(time.time() - c["start"])
        if not stopped and m_win and m_len and proof:
            n = int(m_len.group(1))
            c.update(best=n, proof=proof, line=m_long.group(1).strip() if m_long else "", head=m_win.group(0).strip())
            self.set_proof(proof)
            self.write_log(f"Win in {n} saved: {proof}", "good")
            self._add_history(f"{c['head']}  (searching for shorter)", proof)
            if n <= 1:
                return self._chain_end(f"\u2714  {c['head']} - it can't get any shorter.", "Shortest possible")
            self.set_banner(f"\u2714  {c['head']}  -  saved. Looking for a win in {n - 1} moves or fewer...", "win",
                            f"Line: {c['line']}" if c["line"] else "")
            self.write_log(f"Looking for a win in at most {n - 1} moves...", "head")
            self._launch_prove(n - 1)
            return True
        if c["best"] is None:
            self.chain = None
            if self.job.get("shorter") and c.get("adb"):
                self.write_log(f"Make shorter for AtomicDB: no win shorter than AtomicDB's mate in {c['adb']} "
                               "found" + (" before you stopped." if stopped else "."), "warn")
            return False  # no win found at all: report it the normal way
        n = c["best"]
        if stopped:
            return self._chain_end(f"\u2714  {c['head']}  (the shortest found - stopped after {total})",
                                   f"Shortest found: {n} (stopped)")
        if m_nowin:
            return self._chain_end(f"\u2714  {c['head']}  -  the shortest win: provari proved {who} has no win "
                                   f"in {n - 1} moves or fewer.", f"Shortest win: {n} (proven)")
        if m_full:
            return self._chain_end(f"\u2714  {c['head']}  -  the shortest found. The search for a shorter win "
                                   f"filled its memory after {took}.", f"Shortest found: {n} (memory full)")
        return self._chain_end(f"\u2714  {c['head']}  -  the shortest found.", f"Shortest found: {n}")

    def _chain_end(self, banner, result):
        c = self.chain
        self.chain = None
        self.set_banner(banner, "win", f"Line: {c['line']}" if c.get("line") else "")
        if c.get("proof"):
            self.set_proof(c["proof"])
            self.write_log(f"Best proof: {c['proof']}   (Proof tab: verify / explore / PGN)", "good")
        self._add_history(f"{c['head']}  -  {result}", c.get("proof"))
        self.set_status("Ready")
        self._queue_done(f"{c['head']}  -  {result}", proof=c.get("proof"))
        if self.job.get("shorter") and c.get("proof"):
            self.root.after(500, lambda p=c["proof"], a=c.get("adb"), n=c.get("best"): self._share_shorter(p, a, n))
        return True

    def _share_shorter(self, proof, adb=None, ours=None):
        """Make shorter for AtomicDB, the end: share the shortest proof so that AtomicDB's own mate
        count comes down to the proof's (a share in mode 'shorten': see ShareJob)."""
        rec = self._rec(proof)
        rec["mode"] = "shorten"
        if not (self.adb_user and self.adb_pass):
            self.write_log("Sign in to AtomicDB (AtomicDB tab), then press Start sharing to bring AtomicDB's "
                           "mate down.", "err")
            self._share_select(proof)
            return
        self.write_log(f"Sharing the shortest proof (mate in {ours}) so that AtomicDB takes up the shorter mate"
                       + (f" (it shows mate in {adb})" if adb else "") + " - AtomicDB tab.", "good")
        self._share_select(proof)
        self.share_start(preview=False, proof=proof)

    def _finish_check(self, rc, both, stopped):
        if stopped:
            self.set_banner("Verification stopped.", "warn")
            self.set_status("Ready")
            return
        valid, d = None, {}
        for line in both.splitlines():
            line = line.strip()
            if line.startswith("{"):
                try:
                    d = json.loads(line)
                    if "valid" in d:
                        valid = d["valid"]
                except Exception:
                    pass
        if valid is None and rc == 0:
            valid = True
        error = str(d.get("error") or "")
        if valid is True and d.get("outside"):
            n = d["outside"]
            self.set_banner(f"✔  Proof verified, resting on {n} position{'s' if n != 1 else ''} AtomicDB "
                            "declares won.", "win",
                            "Every line checks; the win holds as long as AtomicDB's verdicts on those "
                            "positions are right. Sharing it lets AtomicDB's workers confirm them.")
        elif valid is True:
            self.set_banner("✔  Proof verified - the win is correct.", "win")
        elif error.startswith("a partial proof"):
            self.set_banner("This is a partial proof - it doesn't prove the win yet.", "warn",
                            error[0].upper() + error[1:] + ".")
        elif valid is False:
            self.set_banner("✖  The checker rejected this proof.", "lose")
        else:
            self.set_banner("The checker could not decide (missing tablebases, or the proof is too large "
                            "for its limits).", "warn")
        self.set_status("Ready")

    # ---- start / close
    def _startup_checks(self):
        self._title_bar(self.v_theme.get() == "dark")
        # the provari that comes with the app adds AtomicDB support and partial proofs: switch to it
        # once (per build), unless the chosen one already has them
        cur = self.v_exe.get().strip().strip('"')
        if os.path.isfile(BUNDLED_PROVARI):
            stamp = str(int(os.path.getmtime(BUNDLED_PROVARI)))
            same = cur and os.path.normcase(os.path.abspath(cur)) == os.path.normcase(BUNDLED_PROVARI)
            if not same and self.settings.get("bundled_provari") != stamp and \
                    "--outside" not in provari_features(cur):
                self.v_exe.set(BUNDLED_PROVARI)
                self.write_log("Now using the provari that comes with Provari Solver - the same search, plus "
                               "AtomicDB support and partial proofs.", "good")
            self.settings["bundled_provari"] = stamp
        if not self.v_exe.get() or not os.path.isfile(self.v_exe.get()):
            self.set_banner("provari.exe was not found. Open the Settings tab and point to it.", "warn")
        else:
            tb = self.v_tb.get()
            self.write_log(f"provari: {self.v_exe.get()}", "cmd")
            self.write_log(f"Tablebases: {tb if tb else 'none found (optional)'}", "cmd")
            self.write_log(f"Proofs folder: {PROOFS_DIR}", "cmd")

    def save_settings(self):
        secs = self.v_seconds.get()
        if secs == "\u221E":
            secs = getattr(self, "_saved_seconds", "30")
        s = {"exe": self.v_exe.get(), "seconds": secs, "threads": self.v_threads.get(),
             "memory": self.v_memory.get(), "attacker": self.v_attacker.get(), "most": self.v_most.get(),
             "shorten": self.v_shorten.get(), "unlimited": self.v_unlimited.get(), "use_tb": self.v_use_tb.get(), "tb": self.v_tb.get(),
             "fen": self.v_fen.get(), "proof": self.current_proof or "", "auto": self.v_auto.get(),
             "theme": self.v_theme.get(), "board_theme": self.v_board_theme.get(),
             "settings_open": self.v_settings_open.get(), "layout_version": 4,
             "adb_reach": self.v_adb_reach.get(), "adb_max": self.v_adb_max.get(), "adb_poll": self.v_adb_poll.get(),
             "adb_mode": self.v_adb_mode.get(), "adb_ceiling": self.v_adb_ceiling.get(),
             "adb_solve": self.v_adb_solve.get(), "adb_lookups": self.v_adb_lookups.get(),
             "adb_partner": self.v_adb_partner.get(), "adb_partner_max": self.v_adb_partner_max.get(),
             "adb_pace": self.v_adb_pace.get(), "pieces": self.v_pieces.get(),
             "adb_first": "shares" if self.v_adb_first.get() == self.FIRST_LABELS[1] else "search",
             "piece_minutes": self.v_piece_minutes.get(),
             "partial_mode": self._partial_mode(), "bundled_provari": self.settings.get("bundled_provari", ""),
             "adb_user": self.settings.get("adb_user", ""), "share_proof": self.share_proof or "",
             "share_list": self.share_list[-50:], "share_resume": self.settings.get("share_resume") or [],
             **({"atomicdb_url": self.settings["atomicdb_url"]} if self.settings.get("atomicdb_url") else {})}
        try:
            if self.root.state() == "normal":
                s["geometry"] = self.root.geometry()
            else:
                s["geometry"] = self.settings.get("geometry", "")
        except Exception:
            pass
        self.settings = s
        save_json(SETTINGS_FILE, s)

    # ---------------- AtomicDB: account and sharing
    def _awake(self, reason, on):
        """Keep Windows awake while a search or a share is running."""
        reasons = self.__dict__.setdefault("_awake_reasons", set())
        (reasons.add if on else reasons.discard)(reason)
        keep_awake(bool(reasons))

    def _adb_client(self):
        return AtomicDBClient(self.settings.get("atomicdb_url") or ATOMICDB_URL,
                              self.adb_user or "", self.adb_pass or "")

    def _adb_refresh_account(self):
        if self.adb_user and self.adb_pass:
            self.v_adb_account.set(f"Signed in as {self.adb_user}" + ("  (remembered)" if self.adb_remembered else ""))
            self.btn_signin.configure(text="Sign out", command=self.adb_sign_out)
        else:
            self.v_adb_account.set("Not signed in - Start sharing will ask you to sign in.")
            self.btn_signin.configure(text="Sign in...", command=self.adb_sign_in_dialog)

    def adb_sign_out(self):
        self.adb_user = self.adb_pass = None
        self.adb_remembered = False
        cred_delete()
        self._adb_refresh_account()

    def adb_sign_in_dialog(self):
        p = self.pal
        d = tk.Toplevel(self.root)
        d.title("Sign in to AtomicDB")
        d.transient(self.root)
        d.configure(bg=p["bg"])
        d.resizable(False, False)
        f = ttk.Frame(d, padding=16)
        f.pack(fill="both", expand=True)
        ttk.Label(f, text="Sign in to AtomicDB", style="Section.TLabel").grid(row=0, column=0, columnspan=2, sticky="w")
        ttk.Label(f, text="Use your AtomicDB (OpenBench) username and password.\n"
                          "They are sent only to AtomicDB, with each request.",
                  style="Stat.TLabel", justify="left").grid(row=1, column=0, columnspan=2, sticky="w", pady=(2, 10))
        u, pw, rem = tk.StringVar(value=self.settings.get("adb_user", "")), tk.StringVar(), tk.BooleanVar(value=can_remember())
        ttk.Label(f, text="Username").grid(row=2, column=0, sticky="w")
        eu = ttk.Entry(f, textvariable=u, width=28)
        eu.grid(row=2, column=1, sticky="ew", pady=2)
        ttk.Label(f, text="Password").grid(row=3, column=0, sticky="w")
        ep = ttk.Entry(f, textvariable=pw, show="•", width=28)
        ep.grid(row=3, column=1, sticky="ew", pady=2)
        where = "Windows Credential Manager" if IS_WIN else "your desktop's keyring"
        cb = ttk.Checkbutton(f, text=f"Remember me (stored in {where})", variable=rem)
        cb.grid(row=4, column=0, columnspan=2, sticky="w", pady=(6, 0))
        if not can_remember():
            cb.state(["disabled"])
            rem.set(False)
            Tooltip(cb, "Needs secret-tool (package libsecret-tools, or libsecret) and a keyring such as GNOME\n"
                        "Keyring or KWallet, so the password is never kept in a plain file.")
        msg = tk.StringVar()
        ttk.Label(f, textvariable=msg, style="Stat.TLabel", wraplength=320).grid(row=5, column=0, columnspan=2, sticky="w", pady=(6, 0))
        bf = ttk.Frame(f)
        bf.grid(row=6, column=0, columnspan=2, sticky="e", pady=(10, 0))

        def done(ok, text, user, password):
            if not d.winfo_exists():
                return
            if not ok:
                msg.set(text)
                go.state(["!disabled"])
                return
            self.adb_user, self.adb_pass = user, password
            self.adb_remembered = bool(rem.get()) and cred_save(user, password)
            if not rem.get():
                cred_delete()
            self.settings["adb_user"] = user
            self.save_settings()
            self._adb_refresh_account()
            d.destroy()

        def sign_in(*_):
            user, password = u.get().strip(), pw.get()
            if not user or not password:
                msg.set("Enter your username and password.")
                return
            go.state(["disabled"])
            msg.set("Checking with AtomicDB...")

            def check():
                try:
                    AtomicDBClient(self.settings.get("atomicdb_url") or ATOMICDB_URL, user, password).my_queue()
                    res = (True, "", user, password)
                except AtomicDBAuthError:
                    res = (False, "AtomicDB didn't accept that username and password.", user, password)
                except AtomicDBError as e:
                    res = (False, f"Couldn't check the sign-in: {e}", user, password)
                self.root.after(0, lambda: done(*res))
            threading.Thread(target=check, daemon=True).start()

        go = ttk.Button(bf, text="Sign in", style="Accent.TButton", command=sign_in)
        go.pack(side="right")
        ttk.Button(bf, text="Cancel", command=d.destroy).pack(side="right", padx=6)
        ep.bind("<Return>", sign_in)
        (ep if u.get() else eu).focus_set()
        d.grab_set()

    def _share_mode_changed(self):
        self.sp_adb_reach.state(["disabled"] if self.v_adb_mode.get() == "top" else ["!disabled"])

    @staticmethod
    def _hours(h):
        if h < 1 / 60:
            return "under a minute"
        if h < 1:
            return f"about {h * 60:.0f} min"
        return f"about {h:.1f} h" if h < 10 else f"about {h:.0f} h"

    def _estimate_text(self, est, mode):
        if est["root"] == "solved":
            return "AtomicDB has already solved this position - there is nothing to share."
        if mode == "top":
            t = est["top"]
            w0, w1 = self._hours(t["worker_hours"][0]), self._hours(t["worker_hours"][1])
            now = t.get("now", 1)
            if t.get("known_deep") or now != 1:
                skip = (f"AtomicDB has already searched {t['known_deep']:,} of the proof's positions without solving "
                        "them, so those are skipped. " if t.get("known_deep") else "")
                first = (f"{'at least ' if t.get('capped') else ''}{now:,} request{'s' if now != 1 else ''} now "
                         "(the first positions below what AtomicDB has already searched)")
                return (f"Top-down: {skip}{first}. It goes deeper only where AtomicDB can't solve a position: up to "
                        f"about {t['high']:,} requests in all, depending on how much AtomicDB solves by itself "
                        f"({w0} to {w1} of worker time), waiting for each answer before going deeper.")
            if t["high"] <= 1:
                return (f"Top-down: 1 request (the starting position, {w0} of worker time). If AtomicDB can't "
                        "solve it alone, the proof's next positions follow.")
            return (f"Top-down: 1 request now (the starting position). It goes deeper only where AtomicDB can't "
                    f"solve a position: between 1 and about {t['high']:,} requests in all, depending on how much "
                    f"AtomicDB solves by itself ({w0} to {w1} of worker time). It waits for each answer before "
                    f"going deeper: up to {t['levels']} round{'s' if t['levels'] != 1 else ''} through "
                    "AtomicDB's queue.")
        b = est["bottom"]
        span = f"{b['low']:,}" if b["low"] == b["high"] else f"{b['low']:,} to {b['high']:,}"
        if est.get("upper"):
            start = "" if b["now"] == b["low"] == b["high"] else \
                f"{b['now']:,} request{'s' if b['now'] != 1 else ''} at the start and "
            return (f"Bottom-up: at most {start}about {span} in all ({self._hours(b['worker_hours'][0])}"
                    + (f" to {self._hours(b['worker_hours'][1])}" if b["high"] != b["low"] else "")
                    + " of worker time) - fewer for whatever AtomicDB has already solved, which the share "
                    "looks up as it goes. It goes as fast as AtomicDB's queue allows.")
        return (f"Bottom-up: {b['now']:,} request{'s' if b['now'] != 1 else ''} now, about {span} in all "
                f"({self._hours(b['worker_hours'][0])}"
                + (f" to {self._hours(b['worker_hours'][1])}" if b["high"] != b["low"] else "")
                + " of worker time). It goes as fast as AtomicDB's queue allows.")

    # ---- sharing: several proofs can be shared at once; the tab shows the one picked in its list
    def _rec(self, proof):
        rec = self.shares.get(proof)
        if rec is None:
            rec = self.shares[proof] = {"job": None, "log": [], "counts": "", "phase": "", "bar": (0, 1),
                                        "preview": False, "estimate": None, "start_after": False,
                                        "confirmed": None, "args": None, "mode": "top"}
        if proof not in self.share_list:
            self.share_list.append(proof)
        return rec

    def _share_alive(self, proof):
        rec = self.shares.get(proof)
        return bool(rec and rec["job"] and rec["job"].is_alive())

    def _share_running(self):
        """Proofs being shared right now (previews don't count)."""
        return [p for p, r in self.shares.items() if r["job"] and r["job"].is_alive() and not r["preview"]]

    @staticmethod
    def _share_short_name(proof):
        """proof-20261203-161237-in51.pvr -> 'Mate in 51 · Dec 3 16:12'."""
        base = os.path.basename(proof)
        m = re.match(r"proof-(\d{4})(\d\d)(\d\d)-(\d\d)(\d\d)\d\d-in(\d+)\.pvr$", base)
        if not m:
            return base
        y, mo, d, h, mi, n = m.groups()
        months = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()
        return f"Mate in {n} · {months[int(mo) - 1]} {int(d)} {h}:{mi}"

    def _share_summary(self, proof):
        """A share's saved state, as far as the lists need it (finished; requests sent), read again
        only when its file has changed: a busy share's file runs to megabytes, and re-reading them
        all whenever the list is drawn kept the window from answering for minutes."""
        path = self._share_state_path(proof)
        try:
            st = os.stat(path)
            stamp = (st.st_mtime_ns, st.st_size)
        except OSError:
            return {}
        cache = self.__dict__.setdefault("_summaries", {})
        got = cache.get(path)
        if got is None or got[0] != stamp:
            full = load_json(path, None) or {}
            got = (stamp, {"finished": full.get("finished"), "sent": full.get("sent")})
            cache[path] = got
        return got[1]

    def _share_status_label(self, proof):
        rec = self.shares.get(proof) or {}
        name = self._share_short_name(proof)
        if self._share_alive(proof):
            done, total = rec.get("bar", (0, 1))
            return f"{name} · {'previewing' if rec.get('preview') else f'sharing {done / max(1, total):.0%}'}"
        st = self._share_summary(proof)
        if st.get("finished"):
            return f"{name} · done"
        if st.get("sent"):
            return f"{name} · paused, {st['sent']:,} sent"
        return f"{name} · not started"

    def _share_refresh_list(self):
        self.share_list = [p for p in self.share_list if os.path.isfile(p) or self._share_alive(p)]
        labels = [self._share_status_label(p) for p in self.share_list]
        self.cb_share.configure(values=labels)
        if self.share_proof in self.share_list:
            self.cb_share.current(self.share_list.index(self.share_proof))
        else:
            self.cb_share.set("No proof chosen - use a Share button, or 'Use the current proof' under Options.")
        n = len(self._share_running())
        self.nb.tab(self.tab_adb, text=f"  AtomicDB ({n} sharing)  " if n else "  AtomicDB  ")

    def _share_picked(self, _e=None):
        i = self.cb_share.current()
        if 0 <= i < len(self.share_list):
            self._share_select(self.share_list[i])

    def _share_select(self, proof):
        self.share_proof = proof
        rec = self._rec(proof)
        self.settings["share_proof"] = proof
        t = self.share_log
        t.configure(state="normal")
        t.delete("1.0", "end")
        for line in rec["log"]:
            t.insert("end", line + "\n")
        t.see("end")
        t.configure(state="disabled")
        if self._share_alive(proof) or rec["phase"]:
            self.v_share_counts.set(rec["counts"])
            self.v_share_phase.set(rec["phase"])
            done, total = rec["bar"]
            self.share_bar.configure(maximum=max(1, total), value=done)
        else:
            self._share_show_saved()
        self._share_refresh_list()
        self._share_buttons()

    def share_use_current(self):
        if not self.current_proof or not os.path.isfile(self.current_proof):
            if not self.open_proof():
                return
        self._share_select(self.current_proof)
        self.save_settings()

    def share_current_proof(self):
        """The Share buttons: pick the current proof and preview what sharing it would do."""
        self.nb.select(self.tab_adb)
        self.share_use_current()
        if self.share_proof and not self._share_alive(self.share_proof):
            self.share_start(preview=True)

    def _share_state_path(self, proof):
        return os.path.join(SHARES_DIR, os.path.basename(proof) + ".json")

    def _share_show_saved(self):
        """Show where the picked share stands from its saved state (before or between runs)."""
        if not self.share_proof:
            self.v_share_counts.set("")
            self.v_share_phase.set("Several proofs can be shared at once - each one waits on AtomicDB's workers "
                                   "most of the time.")
            self._share_refresh_list()
            self._share_buttons()
            return
        st = load_json(self._share_state_path(self.share_proof), None)
        if not st:
            self.v_share_phase.set("Not shared yet. Preview first to see what it would send.")
            self.v_share_counts.set("")
            self.share_bar.configure(value=0)
        elif st.get("finished"):
            self.v_share_phase.set("✔ Done: AtomicDB has re-solved this proof's starting position.")
            self.share_bar.configure(maximum=1, value=1)
        else:
            self.v_share_phase.set(f"Paused - {st.get('sent', 0)} requests sent so far. Press Start sharing to resume.")
        self._share_refresh_list()
        self._share_buttons()

    def _share_buttons(self):
        running = self._share_alive(self.share_proof) if self.share_proof else False
        have = bool(self.share_proof)
        self.btn_share_preview.state(["!disabled"] if have and not running else ["disabled"])
        self.btn_share_start.state(["!disabled"] if have and not running else ["disabled"])
        self.btn_share_pause.state(["!disabled"] if running else ["disabled"])
        self.btn_share_withdraw.state(["!disabled"] if have and self.adb_user else ["disabled"])

    def share_start(self, preview=False, proof=None):
        proof = proof or self.share_proof
        if not proof or not os.path.isfile(proof):
            self.share_use_current()
            proof = self.share_proof
            if not proof:
                return
        if self._share_alive(proof):
            return
        if not preview and not (self.adb_user and self.adb_pass):
            self.adb_sign_in_dialog()
            return
        try:
            reach = int(self.v_adb_reach.get())
            most = int(self.v_adb_max.get())
            poll = max(15, int(self.v_adb_poll.get()))
        except ValueError:
            messagebox.showwarning(APP_NAME, "The sharing settings must be whole numbers.")
            return
        rec = self._rec(proof)
        st = load_json(self._share_state_path(proof), {})
        if st.get("reach") and st.get("reach") != reach and st.get("sent"):
            reach = st["reach"]  # keep a running share consistent with what it already asked for
            self.v_adb_reach.set(str(reach))
        mode = self.v_adb_mode.get()
        if st.get("sent") and st.get("mode") in ("top", "bottom") and st["mode"] != mode and not st.get("finished"):
            mode = st["mode"]  # a share that has already sent requests carries on the way it started
            self._share_log(f"Carrying on {'top-down' if mode == 'top' else 'bottom-up'}, the way this share started.",
                            proof)
        if st.get("mode") == "shorten" or rec.get("mode") == "shorten":
            mode, preview = "shorten", False  # making AtomicDB's mate shorter (Make shorter for AtomicDB)
        if not preview and mode != "shorten" and rec["confirmed"] != (mode, reach):
            # show what it would take, and ask, before anything is sent
            rec["start_after"] = True
            preview = True
        rec["mode"] = mode
        self.save_settings()
        pgn, _ = self._proof_export(proof)
        rec["args"] = (preview, reach, most, poll, pgn)
        if os.path.isfile(pgn) and os.path.getsize(pgn) > 0 and os.path.getmtime(pgn) >= os.path.getmtime(proof):
            return self._share_launch(proof)
        if proof not in self._sharepgn_wait:
            self._sharepgn_wait.append(proof)
        self._share_phase(proof, "Reading the proof...")
        self._share_next_pgn()

    def _share_next_pgn(self):
        """Export the proofs waiting to be read, one at a time (provari reads one proof at a time here)."""
        if not self._sharepgn_wait or self._sharepgn_for:
            return
        if self.aux.busy:
            self.root.after(1000, self._share_next_pgn)
            return
        exe = self.exe()
        if not exe:
            self._sharepgn_wait.clear()
            return
        need = self._export_need(self._sharepgn_wait[0])
        _, avail = self.sys.memory()
        if avail and avail - need < self.SPARE_MB:
            # not enough memory free beside the search (and everything else): wait for some
            first = self._sharepgn_wait[0]
            self._share_phase(first, f"Waiting for memory to read the proof (needs about {need / 1024:.1f} GB; "
                                     f"{avail / 1024:.1f} GB free)...")
            self.root.after(30000, self._share_next_pgn)
            return
        proof = self._sharepgn_wait.pop(0)
        pgn = self.shares[proof]["args"][4]
        os.makedirs(CACHE_DIR, exist_ok=True)
        self._forget_pgn(pgn)
        self._sharepgn_for = proof
        flag = "--graph" if pgn.endswith(".graph") else "--pgn"
        if not self._run_aux([exe, "line", proof, flag, pgn] + self.tb_read_args(), "sharepgn"):
            self._sharepgn_for = None
            self._sharepgn_wait.insert(0, proof)
            self.root.after(1000, self._share_next_pgn)

    def _sharepgn_done(self, rc, out, err):
        proof, self._sharepgn_for = self._sharepgn_for, None
        if proof:
            if rc == 0 and os.path.isfile(self.shares[proof]["args"][4]):
                self._share_launch(proof)
                self._trim_pgn_cache()
            else:
                lines = [x for x in (err or out or "").strip().splitlines()
                         if x.strip() and not x.startswith("note: run with")]
                msg = lines[-1] if lines else f"provari exited with code {rc}"
                if "memory allocation" in msg or "capacity overflow" in msg or rc in (3221225477, -1073741819):
                    msg += " (it ran out of memory)"
                self._share_phase(proof, "Couldn't read the proof: " + msg)
        self.root.after(100, self._share_next_pgn)

    def _share_phase(self, proof, text):
        self._rec(proof)["phase"] = text
        if proof == self.share_proof:
            self.v_share_phase.set(text)

    def _share_launch(self, proof):
        rec = self.shares[proof]
        preview, reach, most, poll, pgn = rec["args"]
        rec["job"] = ShareJob(self.share_q, self._adb_client(), proof, pgn, reach=reach,
                              max_waiting=most, poll=poll, dry_run=preview, mode=rec["mode"])
        if not preview:
            rec["confirmed"] = None
        rec["preview"] = preview
        rec["job"].start()
        self._share_awake()
        how = {"top": "top-down", "shorten": "to make AtomicDB's mate as short as the proof's"}.get(
            rec["mode"], f"bottom-up from mate in {reach}")
        self._share_log(f"Previewing {os.path.basename(proof)}." if preview
                        else f"Sharing {os.path.basename(proof)} {how}.", proof)
        self._share_refresh_list()
        self._share_buttons()

    def _share_offer_resume(self):
        """Offer to carry on with the shares that were running when the app closed."""
        todo = [p for p in (self.settings.get("share_resume") or []) if isinstance(p, str) and os.path.isfile(p)]
        todo = [p for p in todo if not self._share_summary(p).get("finished")]
        self.settings["share_resume"] = []
        if not todo or not (self.adb_user and self.adb_pass):
            return
        names = "\n".join("  " + os.path.basename(p) for p in todo[:8]) + ("\n  ..." if len(todo) > 8 else "")
        if not messagebox.askyesno(APP_NAME, f"Carry on sharing with AtomicDB?\n\n{names}\n\n"
                                             "They were being shared when Provari Solver closed."):
            return
        for p in todo:
            st = load_json(self._share_state_path(p), {}) or {}
            rec = self._rec(p)
            mode, reach = st.get("mode") or "top", st.get("reach") or 12
            rec["confirmed"], rec["mode"] = (mode, reach), mode
            saved = (self.v_adb_mode.get(), self.v_adb_reach.get())
            self.v_adb_mode.set(mode)
            self.v_adb_reach.set(str(reach))
            self.share_start(preview=False, proof=p)
            self.v_adb_mode.set(saved[0])
            self.v_adb_reach.set(saved[1])
        self._share_mode_changed()
        self.nb.select(self.tab_adb)
        self._share_refresh_list()

    def _share_awake(self):
        self._awake("share", bool(self._share_running()))

    def _confirm_share(self, proof):
        rec = self.shares.get(proof)
        if not rec or not rec["estimate"]:
            return
        if proof != self.share_proof:
            self._share_select(proof)
        reach, est = rec["estimate"]
        mode = self.v_adb_mode.get()
        if est["root"] == "solved":
            messagebox.showinfo(APP_NAME, self._estimate_text(est, mode))
            return
        other = "bottom" if mode == "top" else "top"
        if messagebox.askyesno(APP_NAME, os.path.basename(proof) + "\n\n" + self._estimate_text(est, mode)
                               + "\n\nFor comparison - " + self._estimate_text(est, other) + "\n\nStart sharing "
                               + ("top-down" if mode == "top" else "bottom-up") + " now?\n\n"
                               "(Press No and open ⚙ Options to switch.)"):
            rec["confirmed"] = (mode, reach)
            self.share_start(preview=False, proof=proof)

    def share_pause(self, proof=None):
        proof = proof or self.share_proof
        if self._share_alive(proof):
            self.shares[proof]["job"].stop()
            self._share_phase(proof, "Pausing after the current step...")

    def share_withdraw(self):
        proof = self.share_proof
        if not proof or not self.adb_user:
            return
        st = load_json(self._share_state_path(proof), {})
        mine = {k for k, r in (st.get("requested") or {}).items() if not r.get("done_t")}
        if not messagebox.askyesno(APP_NAME, f"Pause sharing {os.path.basename(proof)} and cancel its requests "
                                             "that AtomicDB hasn't started?"):
            return
        self.share_pause(proof)
        client = self._adb_client()

        def work():
            try:
                queue_now = client.my_queue()
                n = 0
                for k, t in queue_now.items():
                    if k in mine and t.get("state") == "PENDING" and t.get("task_id"):
                        n += bool(client.cancel(t["task_id"]))
                self.share_q.put(("share", {"proof": proof, "log": f"Withdrew {n} waiting request{'s' if n != 1 else ''}."}))
            except AtomicDBError as e:
                self.share_q.put(("share", {"proof": proof, "log": f"Couldn't withdraw: {e}"}))
        threading.Thread(target=work, daemon=True).start()

    def _share_log(self, text, proof=None):
        proof = proof or self.share_proof
        line = time.strftime("%H:%M  ") + text
        if proof:
            rec = self._rec(proof)
            rec["log"].append(line)
            del rec["log"][:-500]
        if proof == self.share_proof:
            t = self.share_log
            t.configure(state="normal")
            t.insert("end", line + "\n")
            t.see("end")
            t.configure(state="disabled")

    def _share_event(self, m):
        proof = m.get("proof") or self.share_proof
        if not proof:
            return
        rec = self._rec(proof)
        here = proof == self.share_proof
        if "log" in m:
            self._share_log(m["log"], proof)
        if m.get("parts"):
            rec["partial"] = True
            self._share_log(f"A partial proof: its starting position isn't proven yet, but {m['parts']:,} positions "
                            "below it are, with every line under them. Those finished parts are what's shared.",
                            proof)
        if "plan" in m:
            rec["bar"] = (rec["bar"][0], max(1, m["plan"]))
            if here:
                self.share_bar.configure(maximum=max(1, m["plan"]))
        if "progress" in m:
            p = m["progress"]
            rec["bar"] = (p["done"], max(1, p["total"]))
            pct = p["done"] / max(1, p["total"])
            parts = [f"{p['done']:,} of {p['total']:,} positions confirmed by AtomicDB ({pct:.0%})",
                     *([f"{self._hours(p['eta'] / 3600)} left at the current pace"] if p.get("eta") else []),
                     f"{p['waiting']} waiting in its queue", f"{p['sent']:,} request{'s' if p['sent'] != 1 else ''} sent"]
            if p.get("deferred"):
                parts.append(f"{p['deferred']} short defences held back")
            if p.get("conflicts"):
                parts.append(f"{p['conflicts']} disagreement{'s' if p['conflicts'] != 1 else ''}!")
            rec["counts"] = "  ·  ".join(parts)
            if here:
                self.share_bar.configure(maximum=max(1, p["total"]), value=p["done"])
                self.v_share_counts.set(rec["counts"])
        if "preview" in m:
            est = m["preview"]
            rec["estimate"] = (rec["job"].reach if rec["job"] else 12, est)
            self._share_log("Preview (nothing was sent):", proof)
            for mode in ("top", "bottom"):
                self._share_log("  " + self._estimate_text(est, mode), proof)
        phase = m.get("phase")
        if phase == "planning":
            self._share_phase(proof, "Reading the proof...")
        elif phase == "checking":
            self._share_phase(proof, "Asking AtomicDB...")
        elif phase == "waiting":
            self._share_phase(proof, f"Waiting for AtomicDB's workers - next check at "
                                     f"{time.strftime('%H:%M', time.localtime(m['next_round']))}.")
        elif phase == "done":
            if rec.get("partial"):
                self._share_phase(proof, "✔ Done: AtomicDB has re-solved every finished part of this partial proof.")
                self._share_log("✔ AtomicDB has re-solved the finished parts. Thank you for sharing!", proof)
            else:
                self._share_phase(proof, "✔ Done: AtomicDB has re-solved this proof's starting position.")
                self._share_log("✔ AtomicDB has re-solved the starting position. Thank you for sharing!", proof)
            self.root.after(3000, self._trim_pgn_cache)  # its PGN export isn't needed any more
        elif phase == "previewed":
            self._share_phase(proof, "Preview finished - press Start sharing to begin.")
            if rec["start_after"]:
                rec["start_after"] = False
                self.root.after(250, lambda: self._confirm_share(proof))
        elif phase == "stopped":
            self._share_phase(proof, "Paused. Press Start sharing to resume from where it stopped.")
        elif phase == "error":
            self._share_phase(proof, "Stopped: " + m["error"])
            self._share_log("Stopped: " + m["error"], proof)
        elif phase == "retrying":
            at = time.strftime("%H:%M", time.localtime(m["next_round"]))
            self._share_phase(proof, f"AtomicDB isn't answering ({m['error']}) - trying again at {at}.")
            self._share_log(f"AtomicDB isn't answering ({m['error']}): the share waits and tries again at {at}, "
                            "and keeps trying until it answers.", proof)
        if phase in ("done", "previewed", "stopped", "error"):
            self.root.after(200, lambda: (self._share_awake(), self._share_refresh_list(), self._share_buttons()))
        elif (phase or "progress" in m) and not getattr(self, "_share_list_due", False):
            self._share_list_due = True

            def later():
                self._share_list_due = False
                self._share_refresh_list()
            self.root.after(1000, later)

    def on_close(self):
        sharing = self._share_running()
        if sharing:
            n = len(sharing)
            if not messagebox.askyesno(APP_NAME, f"{n} proof{'s are' if n != 1 else ' is'} being shared with AtomicDB. "
                                                 "Pause and quit?\n\nRequests already sent stay in AtomicDB's queue, and "
                                                 "next time Provari Solver will offer to carry on from where it stopped."):
                return
        self.settings["share_resume"] = sharing
        self.save_settings()
        if self.runner.busy:
            if not messagebox.askyesno(APP_NAME, "provari is still running. Stop it and quit?"):
                return
            self.runner.stop()
        self.aux.stop()
        jobs = [r["job"] for r in self.shares.values() if r["job"] and r["job"].is_alive()]
        for j in jobs:
            j.stop()
        for j in jobs:
            j.join(3)
        for _, tree in self._proof_cache.values():
            tree.close()
        self.save_settings()
        self._save_game()
        self.root.destroy()


class LagWatch(threading.Thread):
    """Keeps a note of what the app is busy with, and of what the window was doing whenever it
    stopped responding for a moment, in cache/responsiveness.txt - so a slow-down can be tracked down."""

    IDLE = {"sleep", "wait", "get", "select", "recv_into", "readinto", "_wait_for_tstate_lock", "accept",
            "poll", "read", "readline", "_readline", "acquire", "join", "communicate", "mainloop"}

    def __init__(self):
        super().__init__(daemon=True, name="lagwatch")
        self.last = time.monotonic()
        self.busy, self.stalls = {}, {}
        self.samples = self.stall_samples = 0
        self.worst = 0.0
        self.started = time.time()
        self.path = os.path.join(CACHE_DIR, "responsiveness.txt")

    def tick(self):
        self.last = time.monotonic()

    @staticmethod
    def _stack(frame, depth=4):
        out = []
        while frame is not None and len(out) < depth:
            c = frame.f_code
            out.append(f"{c.co_name}:{frame.f_lineno}" + ("" if c.co_filename == __file__ else
                                                          f" ({os.path.basename(c.co_filename)})"))
            frame = frame.f_back
        return " < ".join(out)

    @staticmethod
    def _waiting(frame):
        """A thread whose current line just sleeps or waits (in C, with no Python frame of its own)."""
        import linecache
        line = linecache.getline(frame.f_code.co_filename, frame.f_lineno)
        return any(w in line for w in ("sleep(", ".wait(", "with self._lock", ".acquire(", "q.get("))

    def run(self):
        main_id = threading.main_thread().ident
        next_write = time.time() + 30
        while True:
            time.sleep(0.05)
            names = {t.ident: t.name for t in threading.enumerate()}
            lag = time.monotonic() - self.last
            self.samples += 1
            for ident, frame in sys._current_frames().items():
                if ident == self.ident or frame is None:
                    continue
                name = names.get(ident, "?")
                if name.startswith("Thread"):
                    name = "other background work"
                if ident == main_id:
                    name = "window"
                    if lag > 0.3:
                        self.stall_samples += 1
                        self.worst = max(self.worst, lag)
                        k = self._stack(frame, 6)
                        self.stalls[k] = self.stalls.get(k, 0) + 1
                        continue
                if frame.f_code.co_name in self.IDLE or self._waiting(frame):
                    continue
                d = self.busy.setdefault(name, {})
                k = self._stack(frame)
                d[k] = d.get(k, 0) + 1
            if time.time() >= next_write:
                next_write = time.time() + 30
                self.write()

    def write(self):
        mins = (time.time() - self.started) / 60
        lines = [f"Provari Solver responsiveness, {time.strftime('%Y-%m-%d %H:%M:%S')}, over the last {mins:.0f} min",
                 f"window not responding: {self.stall_samples * 0.05:.1f} s in all, longest {self.worst:.1f} s", ""]
        if self.stalls:
            lines.append("what the window was doing while it didn't respond:")
            for k, n in sorted(self.stalls.items(), key=lambda x: -x[1])[:15]:
                lines.append(f"  {n * 0.05:6.1f} s  {k}")
            lines.append("")
        for name, d in sorted(self.busy.items()):
            tot = sum(d.values())
            lines.append(f"{name}: busy {tot * 0.05:.1f} s")
            for k, n in sorted(d.items(), key=lambda x: -x[1])[:10]:
                lines.append(f"  {n * 0.05:6.1f} s  {k}")
            lines.append("")
        try:
            os.makedirs(CACHE_DIR, exist_ok=True)
            with open(self.path, "w", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")
        except OSError:
            pass


def main():
    # background threads (shares, proof reading) give the window its turn sooner
    sys.setswitchinterval(0.001)
    if IS_WIN:
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("provari.gui")
        except Exception:
            pass
    root = tk.Tk()
    root.minsize(1000, 660)
    App(root)
    watch = LagWatch()
    watch.start()

    def tick():
        watch.tick()
        root.after(100, tick)
    tick()
    root.mainloop()


if __name__ == "__main__":
    main()
