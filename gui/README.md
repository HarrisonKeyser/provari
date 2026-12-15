# Provari Solver

A Windows desktop app for [provari](https://github.com/aiorla/provari), the program that finds forced wins in [Atomic chess](https://lichess.org/variant/atomic) and proves them.

provari itself is a command-line program. Provari Solver puts a board on top of it: play or set up a position, press **Prove**, and step through the proof move by move once a win is found. The look is modelled on [solvedchess.com](https://solvedchess.com/atomic), provari's home.

![Provari Solver: a position with variations and a proven win](docs/screenshots/main.png)

> This is an independent, unofficial project. It is not made or endorsed by provari's author.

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
- **Searching with AtomicDB** (both off by default; they need the provari build described below):
  - **Use AtomicDB to determine ceiling.** Before searching, the app asks AtomicDB whether it already knows a win from the position. If it does, provari only looks for wins at least that short, which is usually much faster.
  - **Solve using AtomicDB.** Before searching, the app looks up the positions near this one that AtomicDB already declares won (up to a number of lookups you choose), and provari takes them as settled: it stops searching wherever a line reaches one. The proof then rests on AtomicDB's verdicts, which it lists, and the checker accepts it only as resting on them. The idea is to use provari to help AtomicDB close positions: share the proof with AtomicDB afterwards.
  - **Work with AtomicDB.** For positions a bit too hard for provari alone. Everything "Solve using AtomicDB" does, and besides, the positions on the line provari is working on, and the replies there that AtomicDB never looked into, go to AtomicDB's workers, deepest first; whatever they solve reaches provari at once. When provari finds the win, it is shared with AtomicDB, which then re-solves the position itself. AtomicDB keeps everything it solves, so a later search picks up from there.
  - **Solve in pieces.** For positions too big for one search on your PC. provari searches the position for a while (each piece gets up to the minutes you set). If it doesn't win, its partial proof shows the move it was working on and which replies it had already proven. The replies left become pieces, each searched on its own with all the memory (for up to 4x the minutes, in one go, unless its memory fills first), and split again if still too big. Every piece won is shared with AtomicDB at once and handed to the searches above it as settled, so once all of a position's pieces are won, its own search only needs the top of the tree. If provari proves a piece can't be won, the move above it is dropped and another is searched. Stop pauses it; Solve on the same position carries on (`campaigns/`).
  - **Requests are paced** to how fast AtomicDB's workers clear them for you (measured in nodes, so easy positions count for little), keeping about 5 minutes of work in your queue. **Prioritize requests for** chooses who goes first when room is short: the search running now (the default) or sharing completed proofs. Among shares, the ones nearly finished, or holding the most memory, go first.
  - **Fill in mate counts.** Where AtomicDB shows only "win" for a position (it closes a line as won when it reaches a tablebase position, and tablebases don't say how long the mate takes), the app follows AtomicDB's count-less wins down to those endings, has provari prove each one to its shortest mate, keeps only the fastest win wherever there's a choice, and asks AtomicDB to analyse every position of those lines down to the end, so that it can count them up and show "M12" instead of "win". It tells you how many requests that takes and asks before sending any.
- **Queue.** A list of positions solved one after another with the settings you choose, each win shared with AtomicDB: leave it running overnight.
- **Partial proofs.** When a search ends without a win (you press Stop, or its time or memory runs out), what it had proven can be saved as `proof-…-partial.pvr`, with the lines it hadn't proven marked open. You can explore it on the board, and share its finished parts (the positions below which every line is proven) with AtomicDB.
- **Verify and export.** Run provari's independent checker on a proof, or export its tree as PGN.
- **Threads and memory recommendations.** These are worked out from your CPU and your free RAM, and the reasoning is shown in the app.
- **Dark and light themes**, and four board colour sets.

| Exploring a proof | Board editor |
|---|---|
| ![Proof explorer](docs/screenshots/explorer.png) | ![Board editor](docs/screenshots/editor.png) |

## Getting started

1. **Install Python 3.11 or newer** from [python.org](https://www.python.org/downloads/windows/). Keep the default "tcl/tk and IDLE" option ticked. The app needs nothing else: its rules library, theme and pieces are included.
2. **Download the app with provari included:** `Provari-Solver-windows.zip` from this repo's [latest release](https://github.com/HarrisonKeyser/provari-gui/releases/latest). Unzip it somewhere permanent, such as `Documents\Provari GUI`. It holds the app and, in its `provari` folder, the build of provari it needs: the one from the [`atomicdb` branch of this fork](https://github.com/HarrisonKeyser/provari/tree/atomicdb), which adds what the AtomicDB features rely on (`--outside`, `--partial`, `--graph`). That provari is also attached to the same release on its own (`provari-windows.zip`). The [official provari](https://github.com/aiorla/provari/releases/latest) works too, for searching and exploring without AtomicDB.
3. **Optional but recommended: Atomic tablebases.** The 3-, 4- and 5-piece files (about 1.3 GB) from [tablebase.lichess.ovh](https://tablebase.lichess.ovh/tables/atomic/), in one folder. They make endings much faster. The app looks for `provari.exe` and the tablebase folders in its own folder and in the folder around it (up to four levels deep); if they are somewhere else, point to them on the **Settings** tab.
4. **Start it:** double-click **Start Provari Solver.bat**. To get a desktop and Start-menu shortcut, double-click **Create Desktop Shortcut.bat** once. If Windows says it protected your PC, choose **More info → Run anyway**: the files aren't code-signed.
5. **For the AtomicDB features,** make an account on [AtomicDB](https://belzedar.duckdns.org/atomicdb/) and sign in on the **AtomicDB** tab (Options). Requests go through your account's queue.

To update later, download the newest release and copy its files over the old ones: your settings, proofs and shares stay where they are.

### On Linux

1. **Python 3.11 or newer with Tkinter:** `sudo apt install python3 python3-tk` (Debian, Ubuntu), `sudo dnf install python3 python3-tkinter` (Fedora), `sudo pacman -S python tk` (Arch).
2. **Download `Provari-Solver-linux-x86_64.tar.gz`** from the [latest release](https://github.com/HarrisonKeyser/provari-gui/releases/latest) and unpack it: `tar -xzf Provari-Solver-linux-x86_64.tar.gz`. Its provari runs on 64-bit Linux with glibc 2.34 or later (Ubuntu 22.04, Debian 12, Fedora 35 and later). Or build provari yourself: `cargo build --release --features bundled` in the fork's [`atomicdb` branch](https://github.com/HarrisonKeyser/provari/tree/atomicdb) after `sh data/fetch.sh`, and put `target/release/provari` in the app's `provari` folder.
3. **Start it:** `./start-provari-solver.sh` in the `Provari GUI` folder.
4. "Remember me" for AtomicDB keeps the password in your desktop's keyring (GNOME Keyring, KWallet) through `secret-tool` (package `libsecret-tools`, or `libsecret`); without it, you sign in each time. The app doesn't keep the computer awake during long searches as it does on Windows, so make sure it won't suspend.

Proofs are saved in a `Proofs` folder next to the app. Your settings, moves and run history live in `settings.json`, `game.json` and `history.json` in the same folder.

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
- **Exploring and sharing a proof** read its positions from `provari line --graph`, which writes each position once, however many lines reach it (with an older provari, from its PGN tree, `line --pgn`, which repeats everything below a position for every line that transposes into it and can run to many GB). The app reads only the positions it visits. Exports are kept in `cache/` while a proof is open or shared, and the six most recent besides.

Sharing with AtomicDB uses its documented API: `api/query` to read a position (one lookup also gives the status of every move from it), `api/request` to queue one, and `api/my-queue/` to see which requests are still waiting. AtomicDB has no way to upload a proof, so the app queues positions instead. It never asks for the same position twice by accident, since a repeated request buys a deeper and costlier search. It holds back short defences until their parent has been analysed, and it stays well under the API's rate limit. Your password is sent only to AtomicDB; with "remember me" it is kept in Windows Credential Manager. Each share's progress is saved in `shares/`.

The "shorter wins with no time limit" feature runs one search after another with `--most N-1`, because provari writes a proof only when a search ends.

The app is a single Python file (`ProvariGUI.pyw`) using Tkinter. Bundled with it:
- `lib/chess`: the core and variant modules of [python-chess](https://github.com/niklasf/python-chess), for the Atomic rules.
- `theme`: the [Sun Valley ttk theme](https://github.com/rdbende/Sun-Valley-ttk-theme), recoloured.
- `pieces`: the cburnett chess pieces, pre-rendered.

It is used on Windows and tested on Linux. It should also start on macOS (with a provari binary for it), but this hasn't been tried.

## Licence

GPL-3.0-or-later, the same as provari. See [LICENSE](LICENSE).

Bundled third-party parts:
- **python-chess** by Niklas Fiekas: GPL-3.0-or-later.
- **Sun Valley ttk theme** by rdbende: MIT, recoloured here (see `theme/LICENSE-sv-ttk.txt`).
- **Chess pieces** by Colin M.L. Burnett: GPLv2+ / BSD / GFDL (see `pieces/CREDITS.txt`).

provari is by [aiorla](https://github.com/aiorla) and is not included here; download it from its own releases page.
