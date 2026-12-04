# Provari Solver

A Windows desktop app for provari, the program in this repository that finds forced wins in [Atomic chess](https://lichess.org/variant/atomic) and proves them.

provari is a command-line program. Provari Solver puts a board on top of it: play or set up a position, press **Prove**, and step through the proof move by move once a win is found. The look follows [solvedchess.com](https://solvedchess.com/atomic).

![Provari Solver: a position with variations and a proven win](docs/screenshots/main.png)

## Features

- **A real Atomic board.** Only legal moves are allowed (captures explode; kings can't capture), with move dots, last-move and check highlights, and promotion choices.
- **Moves and variations.** Your moves are kept as a tree, as in a PGN viewer. Playing a different move from an earlier position adds a variation instead of overwriting anything. Click any move to jump to it, use the arrow keys to step through them, and right-click a move to delete it or make it the main line. The game is saved between sessions.
- **Board editor.** Put any piece on any square, set the side to move, castling rights and en passant, then play on from there.
- **Paste anything.** A FEN, or a list of moves such as `1. Nf3 f6 2. Ng5`.
- **Prove.** Search the position on the board with your choice of time, threads, memory, the side that should win, a maximum length, and tablebases.
- **No time limit.** Search until provari finds a win, proves there is none, or fills its memory, or until you press Stop. The PC is kept awake meanwhile.
- **Keep looking for shorter wins.** With no time limit, every win is saved the moment it is found (`proof-…-in48.pvr`, then `-in47.pvr`, …). The search goes on until provari proves no shorter win exists, or you stop it.
- **Explore proofs on the board.** At each position the winning side's move is shown, and every defence is listed with how long it lasts, longest first. Click a defence or play it on the board. You can copy any line into your own move list, and explore a saved proof while a new search is still running.
- **Share proofs with AtomicDB.** Sign in with your [AtomicDB](https://belzedar.duckdns.org/atomicdb/) account, and the app helps AtomicDB re-solve a proven position. AtomicDB's own workers prove every position themselves; the proof tells them which positions to look at, a few at a time, until AtomicDB has proven the starting position. You can share **top-down** (the default, lightest on AtomicDB's workers: deeper positions are sent only where AtomicDB can't solve one on its own) or **bottom-up** (faster, good for small proofs). A free preview estimates the requests and worker time for both before anything is sent. A progress bar shows the positions AtomicDB has confirmed and the time left at the current pace, and a share can be paused and resumed, even after closing the app.
- **Searching with AtomicDB** (both off by default; they need a provari that knows `--outside`): **Use AtomicDB to determine ceiling** asks AtomicDB for the win it already knows from the position and searches only for wins at least that short; **Solve using AtomicDB** looks up the positions near this one that AtomicDB declares won and lets provari stop wherever a line reaches one, so the proof rests on AtomicDB's verdicts and helps AtomicDB close the position once shared.
- **Partial proofs.** When a search ends without a win, what it had proven is saved as `proof-…-partial.pvr`, with the lines it hadn't proven marked open (needs a provari that knows `--partial`).
- **Verify and export.** Run provari's independent checker on a proof, or export its tree as PGN.
- **Threads and memory recommendations.** These are worked out from your CPU and your free RAM, and the reasoning is shown in the app.
- **Dark and light themes**, and four board colour sets.

| Exploring a proof | Board editor |
|---|---|
| ![Proof explorer](docs/screenshots/explorer.png) | ![Board editor](docs/screenshots/editor.png) |

## Getting started

1. **Install Python 3.8 or newer** from [python.org](https://www.python.org/downloads/windows/). Keep the default "tcl/tk and IDLE" option ticked. The app needs nothing else: its rules library, theme and pieces are in this folder.
2. **Get provari:** download the archive from the [latest release](https://github.com/aiorla/provari/releases/latest), or build it with Cargo as the main [README](../README.md#building-from-source) explains. Atomic tablebases (the `.atbw` files) are optional but make endings much faster.
3. **Put the app next to provari.** The app looks for `provari.exe` and tablebase folders in its own folder and the folder around it, up to four levels deep. That covers this `gui` folder inside a checkout (it finds `target/release/provari.exe`), or the folder unzipped next to a release. Anywhere else, point to them on the **Settings** tab.
4. **Start it:** double-click **Start Provari Solver.bat**. To get a desktop and Start-menu shortcut, double-click **Create Desktop Shortcut.bat** once.

Proofs are saved in a `Proofs` folder next to the app. Your settings, moves and run history live in `settings.json`, `game.json` and `history.json` in the same folder; `.gitignore` keeps them out of Git.

## Keys

| Key | Does |
|---|---|
| ← / → | Back / forward one move |
| ↑ / ↓ | Switch between variations |
| Home / End | Start / end of the current line |
| F | Flip the board |

## How it works

The app runs `provari.exe` with the options you choose and reads its output:
- **Searches** use `provari prove`.
- **Verifying** uses `provari check`.
- **Exploring a proof** reads the proof's tree from `provari line --pgn`. These exports can be hundreds of MB, so the app indexes the file once (a few seconds, then saved in `cache/`) and reads only the positions you visit. The cache keeps the six most recent exports.

Sharing with AtomicDB uses its documented API: `api/query` to read a position (one lookup also gives the status of every move from it), `api/request` to queue one, and `api/my-queue/` to see which requests are still waiting. AtomicDB has no way to upload a proof, so the app queues positions instead. It never asks for the same position twice by accident, since a repeated request buys a deeper and costlier search. It holds back short defences until their parent has been analysed, and it stays well under the API's rate limit. Your password is sent only to AtomicDB; with "remember me" it is kept in Windows Credential Manager. Each share's progress is saved in `shares/`.

The "shorter wins with no time limit" feature runs one search after another with `--most N-1`, because provari writes a proof only when a search ends.

The app is a single Python file (`ProvariGUI.pyw`) using Tkinter. Bundled with it:
- `lib/chess`: the core and variant modules of [python-chess](https://github.com/niklasf/python-chess), for the Atomic rules.
- `theme`: the [Sun Valley ttk theme](https://github.com/rdbende/Sun-Valley-ttk-theme), recoloured.
- `pieces`: the cburnett chess pieces, pre-rendered.

It has only been used on Windows. It should also start on Linux and macOS (with a provari binary for that system), but this hasn't been tried.

## Licence

GPL-3.0-or-later, as provari ([LICENSE](../LICENSE)).

Bundled third-party parts:
- **python-chess** by Niklas Fiekas: GPL-3.0-or-later (`lib/chess`).
- **Sun Valley ttk theme** by rdbende: MIT, recoloured here (see `theme/LICENSE-sv-ttk.txt`).
- **Chess pieces** by Colin M.L. Burnett: GPLv2+ / BSD / GFDL (see `pieces/CREDITS.txt`).
