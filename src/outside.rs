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

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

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

/// Positions with their outside verdicts, by hash, and their FENs, which a
/// proof's header lists.
pub struct Outside {
    filter: Vec<u64>,
    verdicts: Map<Verdict>,
    fens: Map<String>,
}

impl Outside {
    pub fn new() -> Outside {
        Outside {
            filter: vec![0; 1 << (FILTER_BITS - 6)],
            verdicts: Map::default(),
            fens: Map::default(),
        }
    }

    /// The verdicts of a file, one a line: a FEN, the side that wins
    /// (`white` or `black`, or `w` or `b`) and, if known, the attacker moves
    /// its win takes, separated by tabs or `;`. Empty lines and lines
    /// starting with `#` are skipped.
    pub fn read(text: &str) -> Result<Outside, String> {
        let mut outside = Outside::new();
        for (number, line) in text.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let fields: Vec<&str> = line.split(['\t', ';']).map(str::trim).collect();
            let bad = |what: &str| format!("outside verdicts, line {}: {what}", number + 1);
            if fields.len() < 2 || fields.len() > 3 {
                return Err(bad("a FEN, the winner and its moves, if known"));
            }
            let winner = match fields[1] {
                "white" | "w" | "White" => Color::White,
                "black" | "b" | "Black" => Color::Black,
                other => return Err(bad(&format!("the winner is white or black, not {other}"))),
            };
            let moves = match fields.get(2) {
                None | Some(&"") => 0,
                Some(moves) => moves.parse().map_err(|_| bad("bad moves"))?,
            };
            let pos = crate::position(fields[0]).map_err(|e| bad(&e))?;
            outside.add(&pos, Verdict { winner, moves });
        }
        Ok(outside)
    }

    /// The verdicts a proof's header lists: wins for `attacker`.
    pub fn listed(entries: &[(String, u32)], attacker: Color) -> Result<Outside, String> {
        let mut outside = Outside::new();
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

    pub fn add(&mut self, pos: &Atomic, verdict: Verdict) {
        let hash = crate::search::hash(pos);
        let word = (hash >> 6) as usize & (self.filter.len() - 1);
        self.filter[word] |= 1 << (hash & 63);
        self.verdicts.insert(hash, verdict);
        self.fens.insert(
            hash,
            Fen::from_position(pos, EnPassantMode::Legal).to_string(),
        );
    }

    pub fn len(&self) -> usize {
        self.verdicts.len()
    }

    pub fn is_empty(&self) -> bool {
        self.verdicts.is_empty()
    }

    /// The verdict on a position, by its hash.
    #[inline(always)]
    pub fn get(&self, hash: u64) -> Option<Verdict> {
        if self.filter[(hash >> 6) as usize & (self.filter.len() - 1)] & (1 << (hash & 63)) == 0 {
            return None;
        }
        self.verdicts.get(&hash).copied()
    }

    /// The verdict's win for `attacker` on a position: its moves.
    #[inline(always)]
    pub fn won(&self, hash: u64, attacker: Color) -> Option<u32> {
        self.get(hash)
            .filter(|verdict| verdict.winner == attacker)
            .map(|verdict| verdict.moves)
    }

    /// The FEN of a position with a verdict, without its counters' meaning:
    /// a verdict holds at any counter.
    pub fn fen(&self, hash: u64) -> Option<&str> {
        self.fens.get(&hash).map(String::as_str)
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
