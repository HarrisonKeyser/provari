//! Outside verdicts: positions another source, such as a database of solved
//! positions, declares won for one side, which a search may take as settled
//! (`--outside FILE`) and a proof's lines may end at. A proof that ends a
//! line at one lists it in its header (`FORMAT.md`), so that it shows what
//! it rests on: its checker settles those positions as the prover did, and
//! says that the proof holds only if they are won.
//!
//! Positions are keyed by their hash without the 50-move counter (`search::
//! hash`, which the search's board computes alike), so a verdict counts at
//! any counter. A search looks a verdict up for nearly every child it scores,
//! so the set keeps a small filter of its hashes in front of the map: most
//! lookups end at one bit.
//!
//! Verdicts may arrive while a search runs (`provari prove` reads them on
//! standard input), so the set takes them through a shared reference: the
//! filter's words are atomic, and the map sits behind a lock that a lookup
//! takes only once the filter has its bit, and then only to read. A search
//! sees a new verdict wherever it next scores that position. A proof's walk
//! holds them back (`hold`): a verdict met partway through it would end a
//! line its file wrote moves below the first time, which its readers, who
//! know the verdict from the start, could not follow.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::sync::{Mutex, PoisonError, RwLock};

use shakmaty::{Color, EnPassantMode, fen::Fen, variant::Atomic};

/// A map whose keys are hashes already: they are their own hash.
#[derive(Default)]
pub struct Unhashed(u64);

impl Hasher for Unhashed {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = (self.0 << 8) | u64::from(byte);
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = value;
    }
}

type Map<V> = HashMap<u64, V, BuildHasherDefault<Unhashed>>;

/// The bits of the filter: 2^20, 128 KB, a few percent full at 50,000
/// positions.
const FILTER_BITS: u32 = 20;

/// One position's verdict: the side that wins, and the attacker moves its
/// win counts, 0 where the source gives none, as a tablebase win counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    pub winner: Color,
    pub moves: u32,
}

/// Positions with their outside verdicts, by hash.
pub struct Outside {
    filter: Vec<AtomicU64>,
    verdicts: RwLock<Map<Verdict>>,
    count: AtomicUsize,
    /// While walks hold the set (`hold`), how many, and the verdicts that
    /// arrived meanwhile, added once the last ends.
    held: Mutex<(usize, Vec<(Atomic, Verdict)>)>,
}

/// The set held back from new verdicts while it lives (`Outside::hold`).
pub struct Hold<'a>(&'a Outside);

impl Drop for Hold<'_> {
    fn drop(&mut self) {
        let mut held = self.0.held.lock().unwrap_or_else(PoisonError::into_inner);
        held.0 -= 1;
        if held.0 == 0 {
            for (pos, verdict) in std::mem::take(&mut held.1) {
                self.0.insert(&pos, verdict);
            }
        }
    }
}

impl Outside {
    pub fn new() -> Outside {
        Outside {
            filter: (0..1 << (FILTER_BITS - 6))
                .map(|_| AtomicU64::new(0))
                .collect(),
            verdicts: RwLock::new(Map::default()),
            count: AtomicUsize::new(0),
            held: Mutex::new((0, Vec::new())),
        }
    }

    /// Holds the verdicts back while the guard lives: those that arrive
    /// meanwhile are added when it, and any other hold, ends.
    pub fn hold(&self) -> Hold<'_> {
        self.held.lock().unwrap_or_else(PoisonError::into_inner).0 += 1;
        Hold(self)
    }

    /// The verdicts of a file, one a line: a FEN, the side that wins
    /// (`white` or `black`, or `w` or `b`) and, if known, the attacker moves
    /// its win takes, separated by tabs or `;`. Empty lines and lines
    /// starting with `#` are skipped.
    pub fn read(text: &str) -> Result<Outside, String> {
        let outside = Outside::new();
        for (number, line) in text.lines().enumerate() {
            outside
                .add_line(line)
                .map_err(|what| format!("outside verdicts, line {}: {what}", number + 1))?;
        }
        Ok(outside)
    }

    /// Adds the verdict of a line as `read` reads one, if it holds one.
    pub fn add_line(&self, line: &str) -> Result<(), String> {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            return Ok(());
        }
        let fields: Vec<&str> = line.split(['\t', ';']).map(str::trim).collect();
        if fields.len() < 2 || fields.len() > 3 {
            return Err("a FEN, the winner and its moves, if known".into());
        }
        let winner = match fields[1] {
            "white" | "w" | "White" => Color::White,
            "black" | "b" | "Black" => Color::Black,
            other => return Err(format!("the winner is white or black, not {other}")),
        };
        let moves = match fields.get(2) {
            None | Some(&"") => 0,
            Some(moves) => moves
                .parse()
                .map_err(|_| format!("the moves are a count of moves, not {moves}"))?,
        };
        let pos = crate::position(fields[0])?;
        self.add(&pos, Verdict { winner, moves });
        Ok(())
    }

    /// The verdicts a proof's header lists: wins for `attacker`.
    pub fn listed(entries: &[(String, u32)], attacker: Color) -> Result<Outside, String> {
        let outside = Outside::new();
        for (fen, moves) in entries {
            let pos = crate::position(fen).map_err(|e| format!("an outside verdict: {e}"))?;
            outside.add(
                &pos,
                Verdict {
                    winner: attacker,
                    moves: *moves,
                },
            );
        }
        Ok(outside)
    }

    /// Adds a verdict, also while searches read the set, or keeps it for
    /// later while a walk holds the set (`hold`).
    pub fn add(&self, pos: &Atomic, verdict: Verdict) {
        let mut held = self.held.lock().unwrap_or_else(PoisonError::into_inner);
        if held.0 > 0 {
            held.1.push((pos.clone(), verdict));
            return;
        }
        self.insert(pos, verdict);
    }

    /// Adds a verdict: the map first, then the filter's bit, so that a lookup
    /// that sees the bit finds it.
    fn insert(&self, pos: &Atomic, verdict: Verdict) {
        let hash = crate::search::hash(pos);
        let added = self
            .verdicts
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(hash, verdict)
            .is_none();
        if added {
            self.count.fetch_add(1, Relaxed);
        }
        let word = (hash >> 6) as usize & (self.filter.len() - 1);
        self.filter[word].fetch_or(1 << (hash & 63), Relaxed);
    }

    pub fn len(&self) -> usize {
        self.count.load(Relaxed)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The verdict on a position, by its hash.
    #[inline(always)]
    pub fn get(&self, hash: u64) -> Option<Verdict> {
        let word = (hash >> 6) as usize & (self.filter.len() - 1);
        if self.filter[word].load(Relaxed) & (1 << (hash & 63)) == 0 {
            return None;
        }
        self.found(hash)
    }

    #[inline(never)]
    fn found(&self, hash: u64) -> Option<Verdict> {
        self.verdicts
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&hash)
            .copied()
    }

    /// The verdict's win for `attacker` on a position: its moves.
    #[inline(always)]
    pub fn won(&self, hash: u64, attacker: Color) -> Option<u32> {
        self.get(hash)
            .filter(|verdict| verdict.winner == attacker)
            .map(|verdict| verdict.moves)
    }
}

impl Default for Outside {
    fn default() -> Outside {
        Outside::new()
    }
}

/// A position's FEN as a proof's header lists an outside verdict: with its
/// counters at 0 and 1, as a verdict holds at any counter.
pub fn listed_fen(pos: &Atomic) -> String {
    let fen = Fen::from_position(pos, EnPassantMode::Legal).to_string();
    let fields: Vec<&str> = fen.split(' ').take(4).collect();
    format!("{} 0 1", fields.join(" "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_verdicts_and_finds_them_by_hash() {
        let text = "# from AtomicDB\n\
            rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1\twhite\t30\n\
            \n\
            r3kbn1/p4Np1/3p1p1r/1p2p2p/8/1QP5/PP1PPPPP/R1B1KB1R b KQq - 2 8;w\n";
        let outside = Outside::read(text).unwrap();
        assert_eq!(outside.len(), 2);
        let start =
            crate::position("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 5 9").unwrap();
        let hash = crate::search::hash(&start);
        assert_eq!(outside.won(hash, Color::White), Some(30));
        assert_eq!(outside.won(hash, Color::Black), None);
        let other =
            crate::position("r3kbn1/p4Np1/3p1p1r/1p2p2p/8/1QP5/PP1PPPPP/R1B1KB1R b KQq - 0 1")
                .unwrap();
        assert_eq!(
            outside.won(crate::search::hash(&other), Color::White),
            Some(0)
        );
        assert!(Outside::read("8/8/8/8 w\twhite").is_err());
        assert!(
            Outside::read("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1\tred").is_err()
        );
    }

    #[test]
    fn the_search_board_hashes_as_the_verdicts_do() {
        let pos =
            crate::position("r3kbn1/p4Np1/3p1p1r/1p2p2p/8/1QP5/PP1PPPPP/R1B1KB1R b KQq - 2 8")
                .unwrap();
        let board = crate::board::Position::from_atomic(&pos);
        assert_eq!(board.hash(), crate::search::hash(&pos));
        for &m in board.pseudo_legal().as_slice() {
            if !board.legal(m) {
                continue;
            }
            let next = board.play(m);
            assert_eq!(next.hash(), crate::search::hash(&next.to_atomic()));
        }
    }
}
