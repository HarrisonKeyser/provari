//! A proof's lines, as `provari line` and the browser page show them: the
//! proof's move and every defence with the attacker moves it lasts, a
//! longest line, and the proof's tree as PGN; and for the page, how many
//! attacker moves the proof takes from any position it covers.

use std::io::Write;

use serde_json::{Value, json};
use shakmaty::san::{San, SanPlus};
use shakmaty::{
    Color, EnPassantMode, Move, Position as _, fen::Fen, uci::UciMove, variant::Atomic,
};

use crate::search;
use crate::tablebase::{Tablebase, Verdict};
use crate::walk::{self, Ending, Leaves};

/// A proof's lines from the position after `played` (SAN or UCI, move
/// numbers allowed), as JSON: against the proof's moves for `attacker`, the
/// most attacker moves the defender can last from there, the proof's move,
/// each defence with the attacker moves it lasts, longest first, and a
/// longest line. With `pgn`, the proof's tree from there too, as PGN, ending
/// its lines where the proof wins within `until` attacker moves; with
/// `graph`, its positions from there, each once (see `Lines::graph`).
#[allow(clippy::too_many_arguments)]
pub fn show(
    root: Atomic,
    attacker: Color,
    moves: walk::Moves,
    leaves: Leaves,
    tablebase: Option<&Tablebase>,
    played: &str,
    pgn: Option<&mut dyn Write>,
    graph: Option<&mut dyn Write>,
    until: Option<u32>,
) -> Result<Value, String> {
    let mut proof = Proof::with_leaves(attacker, moves, leaves);
    let mut quiet = |_| {};
    let mut lines = Lines {
        proof: &mut proof,
        tablebase,
        until,
        report: &mut quiet,
        written: 0,
    };
    let mut pos = root;
    for token in played.split_whitespace() {
        // A move number, alone or before its move: "6.", "6...", "7.e4".
        let text = match token.find(|c: char| !c.is_ascii_digit()) {
            Some(i) if token[i..].starts_with('.') => token[i..].trim_start_matches('.'),
            _ => token,
        };
        if text.is_empty() {
            continue;
        }
        if !lines.open(&pos) {
            return Err("the game is over here".into());
        }
        let m = text
            .parse::<San>()
            .ok()
            .and_then(|san| san.to_move(&pos).ok())
            .or_else(|| text.parse::<UciMove>().ok()?.to_move(&pos).ok())
            .ok_or(format!("{token} is not a legal move here"))?;
        let ends = format!(
            "the proof ends here, {}",
            lines.proof.end_words(&pos, tablebase)
        );
        if pos.turn() == attacker {
            match lines.proof_move(&pos)? {
                None => return Err(ends),
                Some(proved) if proved != m => {
                    return Err(format!(
                        "the proof plays {} here, not {token}",
                        SanPlus::from_move(pos.clone(), proved)
                    ));
                }
                Some(_) => {}
            }
        } else if lines.probe(&pos) == Some(Verdict::Loss) || lines.proof.settled_defender(&pos) {
            return Err(ends);
        }
        pos.play_unchecked(m);
    }
    if !lines.open(&pos) {
        return Err("the game is over here".into());
    }
    let fen = Fen::from_position(&pos, EnPassantMode::Legal).to_string();
    let mut result = json!({ "fen": fen });
    let mut after = pos.clone();
    if pos.turn() == attacker {
        let Some(m) = lines.proof_move(&pos)? else {
            result["moves"] = json!(lines.proof.value(&pos, tablebase).unwrap_or(0));
            result["line"] = json!(format!("({})", lines.proof.end_words(&pos, tablebase)));
            return Ok(result);
        };
        result["move"] = json!(SanPlus::from_move(pos.clone(), m).to_string());
        after.play_unchecked(m);
    }
    let defences = lines.replies(&after)?;
    let longest = defences.first().map_or(0, |d| d.0);
    result["moves"] = json!(longest + u32::from(pos.turn() == attacker));
    result["defences"] = json!(
        defences
            .iter()
            .map(|&(length, reply)| json!([
                SanPlus::from_move(after.clone(), reply).to_string(),
                length
            ]))
            .collect::<Vec<_>>()
    );
    // A partial proof's defences whose lines aren't all proven yet.
    if !lines.proof.walk.leaves.open.is_empty() {
        let mut open = Vec::new();
        for &(_, reply) in &defences {
            let mut next = after.clone();
            next.play_unchecked(reply);
            if lines.proof.open_below(&next, tablebase)? {
                open.push(SanPlus::from_move(after.clone(), reply).to_string());
            }
        }
        result["open_defences"] = json!(open);
    }
    let (longest, at_table) = lines.proof.longest_line(&pos, tablebase)?;
    let mut line = Vec::new();
    let mut here = pos.clone();
    for (i, &m) in longest.iter().enumerate() {
        line.push(play(&mut here, m, i == 0));
    }
    if at_table {
        line.push(format!("({})", lines.proof.end_words(&here, tablebase)));
    }
    result["line"] = json!(line.join(" "));
    if let Some(out) = graph {
        let positions = lines.graph(pos.clone(), &fen, out)?;
        result["graph_positions"] = json!(positions);
    }
    if let Some(out) = pgn {
        let moves = lines.tree(pos, &fen, out)?;
        result["pgn_moves"] = json!(moves);
    }
    Ok(result)
}

/// A proof read for its lines: its attacker's moves, and the measures of
/// the positions walked so far.
pub struct Proof {
    attacker: Color,
    moves: walk::Moves,
    walk: walk::Walk,
}

impl Proof {
    pub fn new(attacker: Color, moves: walk::Moves) -> Proof {
        Proof::with_leaves(attacker, moves, Leaves::default())
    }

    /// A proof whose lines may end at outside verdicts, or, partial, open.
    pub fn with_leaves(attacker: Color, moves: walk::Moves, leaves: Leaves) -> Proof {
        let mut walk = walk::Walk::measures_only();
        walk.leaves = leaves;
        Proof {
            attacker,
            moves,
            walk,
        }
    }

    /// How a line ends where the proof plays on no further, in words.
    pub fn end_words(&self, pos: &Atomic, tablebase: Option<&Tablebase>) -> String {
        match self.walk.leaves.ending(search::hash(pos)) {
            _ if probe(tablebase, pos).is_some_and(|v| v != Verdict::Other) => {
                "at a tablebase win".into()
            }
            Some(Ending::Outside(0)) => "at a position an outside verdict wins".into(),
            Some(Ending::Outside(moves)) => {
                format!("at a position an outside verdict wins in {moves}")
            }
            Some(Ending::Open) => "at a position the partial proof leaves open".into(),
            None => "at a tablebase win".into(),
        }
    }

    /// The PGN comment for a line that ends where the proof plays on no
    /// further.
    fn end_comment(&self, pos: &Atomic, tablebase: Option<&Tablebase>) -> String {
        match self.walk.leaves.ending(search::hash(pos)) {
            _ if probe(tablebase, pos).is_some_and(|v| v != Verdict::Other) => {
                "{tablebase win}".into()
            }
            Some(Ending::Outside(0)) => "{outside verdict: won}".into(),
            Some(Ending::Outside(moves)) => format!("{{outside verdict: mate in {moves}}}"),
            Some(Ending::Open) => "{open}".into(),
            None => "{tablebase win}".into(),
        }
    }

    /// The comment on how many attacker moves a defence lasts, from the
    /// position it reaches: a lower bound where a line below ends open.
    fn lasts_comment(
        &mut self,
        next: &Atomic,
        length: u32,
        tablebase: Option<&Tablebase>,
    ) -> String {
        let here = search::hash(next);
        if self.walk.leaves.ending(here) == Some(Ending::Open)
            && self.moves.get(&here).is_none_or(Option::is_none)
        {
            // The line's own end says so.
            return String::new();
        }
        let open = self.open(next)
            && walk::measure(next, self.attacker, &self.moves, tablebase, &mut self.walk)
                .is_ok_and(|measure| measure.open);
        if open {
            format!("{{open, at least {length}}}")
        } else {
            format!("{{mate in {length}}}")
        }
    }

    /// Whether an outside verdict settles a defender position.
    fn settled_defender(&self, pos: &Atomic) -> bool {
        matches!(
            self.walk.leaves.ending(search::hash(pos)),
            Some(Ending::Outside(_))
        )
    }

    pub fn attacker(&self) -> Color {
        self.attacker
    }

    pub fn moves(&self) -> &walk::Moves {
        &self.moves
    }

    fn open(&self, pos: &Atomic) -> bool {
        matches!(search::status(pos, self.attacker), search::Status::Open)
    }

    /// The attacker's move as the proof's length counts it: none at a
    /// tablebase win, a capture that wins at once where there is one, and
    /// the proof's move otherwise.
    pub fn proof_move(
        &self,
        pos: &Atomic,
        tablebase: Option<&Tablebase>,
    ) -> Result<Option<Move>, String> {
        if probe(tablebase, pos) == Some(Verdict::Win) {
            return Ok(None);
        }
        if let Some(m) = walk::winning_capture(pos, self.attacker) {
            return Ok(Some(m));
        }
        let here = search::hash(pos);
        if self.moves.get(&here).is_none_or(Option::is_none)
            && self.walk.leaves.ending(here).is_some()
        {
            return Ok(None);
        }
        self.moves.get(&here).copied().ok_or_else(|| {
            format!(
                "the proof has no move for {}",
                Fen::from_position(pos, EnPassantMode::Legal)
            )
        })
    }

    /// The defender's replies with the attacker moves each lasts, longest
    /// first and the larger subproof first among equals; none once the game
    /// or the tablebase has decided.
    fn replies(
        &mut self,
        after: &Atomic,
        tablebase: Option<&Tablebase>,
    ) -> Result<Vec<(u32, Move)>, String> {
        if !self.open(after)
            || probe(tablebase, after) == Some(Verdict::Loss)
            || self.settled_defender(after)
        {
            return Ok(Vec::new());
        }
        let mut replies = Vec::new();
        for reply in after.legal_moves() {
            let mut next = after.clone();
            next.play_unchecked(reply);
            let lasts = if self.open(&next) {
                let measure =
                    walk::measure(&next, self.attacker, &self.moves, tablebase, &mut self.walk)?;
                (measure.length, measure.tree)
            } else {
                (0, 0)
            };
            replies.push((lasts, reply));
        }
        replies.sort_by_key(|&(lasts, _)| std::cmp::Reverse(lasts));
        Ok(replies
            .into_iter()
            .map(|((length, _), reply)| (length, reply))
            .collect())
    }

    /// Whether a line of the proof from `pos` ends open (a partial proof's).
    pub fn open_below(
        &mut self,
        pos: &Atomic,
        tablebase: Option<&Tablebase>,
    ) -> Result<bool, String> {
        if !self.open(pos) {
            return Ok(false);
        }
        Ok(walk::measure(pos, self.attacker, &self.moves, tablebase, &mut self.walk)?.open)
    }

    /// A longest line from `pos`: the proof's moves against the replies that
    /// last longest, and whether it ends at a tablebase win.
    pub fn longest_line(
        &mut self,
        pos: &Atomic,
        tablebase: Option<&Tablebase>,
    ) -> Result<(Vec<Move>, bool), String> {
        let mut line = Vec::new();
        let mut here = pos.clone();
        while self.open(&here) {
            let m = if here.turn() == self.attacker {
                self.proof_move(&here, tablebase)?
            } else {
                self.replies(&here, tablebase)?
                    .first()
                    .map(|&(_, reply)| reply)
            };
            let Some(m) = m else {
                return Ok((line, true));
            };
            here.play_unchecked(m);
            line.push(m);
        }
        Ok((line, false))
    }

    /// Whether the attacker's move here ends the game.
    fn wins_at_once(&self, pos: &Atomic, tablebase: Option<&Tablebase>) -> Result<bool, String> {
        Ok(self.proof_move(pos, tablebase)?.is_some_and(|m| {
            let mut next = pos.clone();
            next.play_unchecked(m);
            matches!(search::status(&next, self.attacker), search::Status::Won)
        }))
    }

    /// The whole tree from `root` as a PGN game, as `provari line --pgn`
    /// writes it, handing `report` the moves and comments written so far
    /// every few thousand.
    pub fn pgn(
        &mut self,
        root: &Atomic,
        tablebase: Option<&Tablebase>,
        report: &mut dyn FnMut(u64),
    ) -> Result<String, String> {
        let fen = Fen::from_position(root, EnPassantMode::Legal).to_string();
        let mut lines = Lines {
            proof: self,
            tablebase,
            until: None,
            report,
            written: 0,
        };
        let mut text = Vec::new();
        lines.tree(root.clone(), &fen, &mut text)?;
        String::from_utf8(text).map_err(|e| e.to_string())
    }

    /// How many attacker moves the proof takes to win from `pos`, whoever
    /// is to move, a tablebase win counted as reached: none where it does not
    /// cover `pos`, and 0 where the attacker has won.
    pub fn value(&mut self, pos: &Atomic, tablebase: Option<&Tablebase>) -> Option<u32> {
        match search::status(pos, self.attacker) {
            search::Status::Won => return Some(0),
            search::Status::Over => return None,
            search::Status::Open => {}
        }
        let (attacker, moves, walk) = (self.attacker, &self.moves, &mut self.walk);
        let measure = if pos.turn() == attacker {
            walk::measure(pos, attacker, moves, tablebase, walk)
        } else {
            walk::measure_after(pos, attacker, moves, tablebase, walk)
        };
        measure.ok().map(|measure| measure.length)
    }
}

fn probe(tablebase: Option<&Tablebase>, pos: &Atomic) -> Option<Verdict> {
    tablebase.and_then(|tables| tables.probe(pos))
}

/// A proof read for its lines from a position, with the tables, and where
/// its PGN tree stops.
struct Lines<'a> {
    proof: &'a mut Proof,
    tablebase: Option<&'a Tablebase>,
    /// Where the tree stops: at positions the proof wins within this many
    /// attacker moves.
    until: Option<u32>,
    /// Hears the moves and comments written so far, every few thousand.
    report: &'a mut dyn FnMut(u64),
    written: u64,
}

impl Lines<'_> {
    fn probe(&self, pos: &Atomic) -> Option<Verdict> {
        probe(self.tablebase, pos)
    }

    fn open(&self, pos: &Atomic) -> bool {
        self.proof.open(pos)
    }

    fn proof_move(&self, pos: &Atomic) -> Result<Option<Move>, String> {
        self.proof.proof_move(pos, self.tablebase)
    }

    fn replies(&mut self, after: &Atomic) -> Result<Vec<(u32, Move)>, String> {
        self.proof.replies(after, self.tablebase)
    }

    fn wins_at_once(&self, pos: &Atomic) -> Result<bool, String> {
        self.proof.wins_at_once(pos, self.tablebase)
    }

    /// Writes the proof's tree from `pos`, whose FEN is `fen`, to `out` as a
    /// PGN game as it walks it (a tree can run to gigabytes: it is never held
    /// whole), and returns the moves it wrote.
    fn tree(&mut self, pos: Atomic, fen: &str, out: &mut dyn Write) -> Result<usize, String> {
        let attacker = self.proof.attacker;
        let (us, them) = if attacker.is_white() {
            ("White", "Black")
        } else {
            ("Black", "White")
        };
        let cut = self.until.map_or(String::new(), |until| {
            format!(" Lines end where the proof wins within {until} moves.")
        });
        let outcome = if attacker.is_white() { "1-0" } else { "0-1" };
        let fail = |e: std::io::Error| e.to_string();
        let mut out = std::io::BufWriter::with_capacity(1 << 20, out);
        write!(
            out,
            "[Event \"Proof\"]\n[Site \"?\"]\n[Date \"????.??.??\"]\n[Round \"?\"]\n\
             [White \"?\"]\n[Black \"?\"]\n[Result \"{outcome}\"]\n[Variant \"Atomic\"]\n\
             [SetUp \"1\"]\n[FEN \"{fen}\"]\n\n"
        )
        .map_err(fail)?;
        let mut tokens = Movetext::new(&mut out);
        tokens.push(&format!(
            "{{The proof's tree. The main line is {them}'s longest defence and the \
             variations are its other defences, except those after which {us} wins \
             at once. At each branch, mate in N counts {us}'s moves in the proof \
             from there, a tablebase win counted as reached.{cut}}}"
        ));
        self.pgn(pos, &mut tokens, true)?;
        let moves = tokens.moves;
        tokens.push(outcome);
        tokens.done().map_err(fail)?;
        out.write_all(b"\n\n").map_err(fail)?;
        out.flush().map_err(fail)?;
        Ok(moves)
    }

    /// Writes the proof's positions from `pos`, whose FEN is `fen`, to `out`,
    /// each once, however many lines reach it (a PGN tree repeats everything
    /// below a position for each line that transposes into it, and can run
    /// to gigabytes where this stays near the proof's own size), and returns
    /// how many it wrote. JSON lines: first `{"graph": 1, "fen", "attacker"}`;
    /// then each position, numbered from 0 (the start) in the order written,
    /// as `[fen, comment, moves]`, `moves` the tree's moves from there in its
    /// order (the proof's move; or the longest defence, then the others but
    /// those after which the attacker wins at once), each `[san, uci, n]`,
    /// `n` the position it reaches; last `{"positions": count}`, so that a
    /// file cut short shows. `comment` is what the tree's comments say there:
    /// how many attacker moves a defence lasts ("mate in N", or "open, at
    /// least N" where a line below ends open), then how a line ends where the
    /// proof plays on no further ("tablebase win", "outside verdict: ...",
    /// "open"), or "".
    fn graph(&mut self, root: Atomic, fen: &str, out: &mut dyn Write) -> Result<usize, String> {
        let attacker = self.proof.attacker;
        let fail = |e: std::io::Error| e.to_string();
        let mut out = std::io::BufWriter::with_capacity(1 << 20, out);
        let side = if attacker.is_white() {
            "white"
        } else {
            "black"
        };
        writeln!(
            out,
            "{}",
            json!({ "graph": 1, "fen": fen, "attacker": side })
        )
        .map_err(fail)?;
        let mut numbers = std::collections::HashMap::new();
        numbers.insert(search::hash(&root), 0usize);
        let mut queue = std::collections::VecDeque::from([(root, false)]);
        let mut written = 0usize;
        // Numbered as they're first reached, and written in that order.
        while let Some((pos, replied)) = queue.pop_front() {
            let mut comment = Vec::new();
            if replied {
                let length = if self.open(&pos) {
                    walk::measure(
                        &pos,
                        attacker,
                        &self.proof.moves,
                        self.tablebase,
                        &mut self.proof.walk,
                    )?
                    .length
                } else {
                    0
                };
                comment.push(self.proof.lasts_comment(&pos, length, self.tablebase));
            }
            let mut next = Vec::new();
            if self.open(&pos) {
                if pos.turn() == attacker {
                    match self.proof_move(&pos)? {
                        Some(m) => next.push(m),
                        None => comment.push(self.proof.end_comment(&pos, self.tablebase)),
                    }
                } else {
                    let replies = self.replies(&pos)?;
                    for (i, &(_, reply)) in replies.iter().enumerate() {
                        let mut after = pos.clone();
                        after.play_unchecked(reply);
                        if i == 0 || !self.wins_at_once(&after)? {
                            next.push(reply);
                        }
                    }
                    if next.is_empty() {
                        comment.push(self.proof.end_comment(&pos, self.tablebase));
                    }
                }
            }
            let mut moves = Vec::new();
            for m in next {
                let mut after = pos.clone();
                after.play_unchecked(m);
                let key = search::hash(&after);
                let count = numbers.len();
                let n = *numbers.entry(key).or_insert_with(|| {
                    queue.push_back((after.clone(), pos.turn() != attacker));
                    count
                });
                moves.push(json!([
                    SanPlus::from_move(pos.clone(), m).to_string(),
                    m.to_uci(shakmaty::CastlingMode::Standard).to_string(),
                    n
                ]));
            }
            let comment = comment
                .iter()
                .map(|c| c.trim_start_matches('{').trim_end_matches('}'))
                .filter(|c| !c.is_empty())
                .collect::<Vec<_>>()
                .join(" ");
            let here = Fen::from_position(&pos, EnPassantMode::Legal).to_string();
            writeln!(out, "{}", json!([here, comment, moves])).map_err(fail)?;
            written += 1;
            if written.is_multiple_of(4096) {
                (self.report)(written as u64);
            }
        }
        writeln!(out, "{}", json!({ "positions": written })).map_err(fail)?;
        out.flush().map_err(fail)?;
        Ok(written)
    }

    /// Writes a move or a comment of the tree, and reports every few
    /// thousand.
    fn write(&mut self, tokens: &mut Movetext, token: String) {
        tokens.push(&token);
        self.written += 1;
        if self.written.is_multiple_of(4096) {
            (self.report)(self.written);
        }
    }

    /// Writes the proof's tree from `pos` as PGN movetext: the attacker's
    /// moves, the defence that lasts longest as the main line and the others
    /// as variations, but those after which the attacker wins at once, and at
    /// each branch the attacker moves each defence lasts; with `until`, a
    /// defence that lasts no longer ends its line there.
    fn pgn(
        &mut self,
        mut pos: Atomic,
        tokens: &mut Movetext,
        mut numbered: bool,
    ) -> Result<(), String> {
        while self.open(&pos) {
            if pos.turn() == self.proof.attacker {
                let Some(m) = self.proof_move(&pos)? else {
                    let comment = self.proof.end_comment(&pos, self.tablebase);
                    self.write(tokens, comment);
                    break;
                };
                self.write(tokens, play(&mut pos, m, numbered));
                numbered = false;
                continue;
            }
            let replies = self.replies(&pos)?;
            let Some(&(lasts, main)) = replies.first() else {
                let comment = self.proof.end_comment(&pos, self.tablebase);
                self.write(tokens, comment);
                break;
            };
            let mut others = Vec::new();
            for &(length, reply) in &replies[1..] {
                let mut next = pos.clone();
                next.play_unchecked(reply);
                if !self.wins_at_once(&next)? {
                    others.push((length, reply));
                }
            }
            let until = self.until;
            let short = |length: u32| until.is_some_and(|until| length <= until);
            let ends = short(lasts);
            let before = pos.clone();
            self.write(tokens, play(&mut pos, main, numbered));
            if !others.is_empty() || ends {
                let comment = self.proof.lasts_comment(&pos, lasts, self.tablebase);
                if !comment.is_empty() {
                    self.write(tokens, comment);
                }
            }
            for &(length, reply) in &others {
                let mut next = before.clone();
                tokens.push("(");
                self.write(tokens, play(&mut next, reply, true));
                let comment = self.proof.lasts_comment(&next, length, self.tablebase);
                if comment.is_empty() {
                    self.write(tokens, "{open}".to_owned());
                    tokens.push(")");
                    continue;
                }
                self.write(tokens, comment);
                if !short(length) {
                    self.pgn(next, tokens, false)?;
                }
                tokens.push(")");
            }
            if ends {
                break;
            }
            numbered = !others.is_empty();
        }
        Ok(())
    }
}

/// Plays a move and writes it in SAN, numbered as PGN numbers it: always for
/// White, for Black where `numbered`.
pub fn play(pos: &mut Atomic, m: Move, numbered: bool) -> String {
    let number = pos.fullmoves().get();
    let white = pos.turn().is_white();
    let san = SanPlus::from_move_and_play_unchecked(pos, m);
    match (white, numbered) {
        (true, _) => format!("{number}. {san}"),
        (false, true) => format!("{number}... {san}"),
        (false, false) => san.to_string(),
    }
}

/// PGN movetext written as its tokens come, in lines of at most 79
/// characters where tokens allow, with variations in parentheses that hug
/// their moves; and the moves among the tokens counted.
struct Movetext<'w> {
    out: &'w mut dyn Write,
    width: usize,
    glued: bool,
    moves: usize,
    /// The first write that failed: the rest are skipped, and `done` says so.
    error: Option<std::io::Error>,
}

impl<'w> Movetext<'w> {
    fn new(out: &'w mut dyn Write) -> Movetext<'w> {
        Movetext {
            out,
            width: 0,
            glued: true,
            moves: 0,
            error: None,
        }
    }

    fn push(&mut self, token: &str) {
        if self.error.is_some() {
            return;
        }
        if !token.starts_with(['{', '(', ')']) {
            self.moves += 1;
        }
        let mut gap = "";
        if !self.glued && token != ")" {
            if self.width + 1 + token.len() > 79 {
                gap = "\n";
                self.width = 0;
            } else {
                gap = " ";
                self.width += 1;
            }
        }
        if let Err(e) = self
            .out
            .write_all(gap.as_bytes())
            .and_then(|()| self.out.write_all(token.as_bytes()))
        {
            self.error = Some(e);
        }
        self.width += token.len();
        self.glued = token == "(";
    }

    fn done(self) -> std::io::Result<()> {
        self.error.map_or(Ok(()), Err)
    }
}

#[cfg(test)]
mod tests {
    use serde_json::Value;
    use shakmaty::san::SanPlus;
    use shakmaty::{EnPassantMode, Position as _, fen::Fen, uci::UciMove, variant::Atomic};

    use super::Proof;
    use crate::format::{SMALL, decode, encode_jsonl, small_defended, strategy};
    use crate::search;

    fn play(pos: &Atomic, uci: &str) -> Atomic {
        let m = uci.parse::<UciMove>().unwrap().to_move(pos).unwrap();
        let mut next = pos.clone();
        next.play_unchecked(m);
        next
    }

    /// The page's PGN tree is the one `provari line --pgn` writes.
    #[test]
    fn writes_the_tree_as_the_line_command() {
        let (_, bytes) = encode_jsonl(SMALL, None).unwrap();
        let (header, indices) = decode(&bytes).unwrap().unwrap();
        let (root, attacker, moves) = strategy(&header, &indices, None).unwrap();
        let mut proof = Proof::new(attacker, moves.clone());
        let mut written = Vec::new();
        let shown = super::show(
            root.clone(),
            attacker,
            moves,
            Default::default(),
            None,
            "",
            Some(&mut written),
            None,
            None,
        )
        .unwrap();
        let mut reports = 0;
        assert_eq!(
            proof.pgn(&root, None, &mut |_| reports += 1).unwrap(),
            String::from_utf8(written).unwrap()
        );
        // Too few moves and comments to report any.
        assert_eq!(
            (reports, shown["pgn_moves"].as_u64().unwrap() < 4096),
            (0, true)
        );
    }

    /// `--graph` writes each position once, numbered as first reached, with
    /// the tree's moves from it, each leading to the position it reaches.
    #[test]
    fn writes_each_position_once() {
        let (_, bytes) = encode_jsonl(SMALL, None).unwrap();
        let (header, indices) = decode(&bytes).unwrap().unwrap();
        let (root, attacker, moves) = strategy(&header, &indices, None).unwrap();
        let mut written = Vec::new();
        let shown = super::show(
            root.clone(),
            attacker,
            moves.clone(),
            Default::default(),
            None,
            "",
            None,
            Some(&mut written),
            None,
        )
        .unwrap();
        let text = String::from_utf8(written).unwrap();
        let rows: Vec<Value> = text
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        let count = shown["graph_positions"].as_u64().unwrap() as usize;
        assert_eq!(rows.len(), count + 2);
        assert_eq!(rows[0]["graph"], 1);
        assert_eq!(rows[0]["attacker"], "white");
        assert_eq!(rows[count + 1]["positions"], count);
        let fen_of = |pos: &Atomic| Fen::from_position(pos, EnPassantMode::Legal).to_string();
        assert_eq!(rows[1][0], fen_of(&root));
        let mut fens = std::collections::HashSet::new();
        let mut defences = 0;
        for row in &rows[1..=count] {
            let fen: Fen = row[0].as_str().unwrap().parse().unwrap();
            let pos: Atomic = fen.into_position(shakmaty::CastlingMode::Standard).unwrap();
            assert!(fens.insert(search::hash(&pos)), "a position written twice");
            let moves = row[2].as_array().unwrap();
            if pos.turn() == attacker {
                assert!(moves.len() <= 1);
            } else {
                defences += moves.len();
            }
            for m in moves {
                let next = play(&pos, m[1].as_str().unwrap());
                let n = m[2].as_u64().unwrap() as usize;
                assert_eq!(rows[1 + n][0], fen_of(&next));
                assert_eq!(
                    SanPlus::from_move(
                        pos.clone(),
                        m[1].as_str()
                            .unwrap()
                            .parse::<UciMove>()
                            .unwrap()
                            .to_move(&pos)
                            .unwrap()
                    )
                    .to_string(),
                    m[0].as_str().unwrap()
                );
            }
        }
        assert!(defences > 1);
        // The root's comment is the tree's: none; a defence's says how long it lasts.
        assert_eq!(rows[1][1], "");
        assert!(text.contains("mate in "), "{text}");
    }

    /// The attacker moves the page shows: 4 at the root, one fewer after the
    /// proof's move, none off the proof, and 0 once its longest line wins.
    #[test]
    fn values_follow_the_proof() {
        let (_, bytes) = encode_jsonl(SMALL, None).unwrap();
        let (header, indices) = decode(&bytes).unwrap().unwrap();
        let (root, attacker, moves) = strategy(&header, &indices, None).unwrap();
        let mut proof = Proof::new(attacker, moves);
        assert_eq!(proof.value(&root, None), Some(4));
        assert_eq!(proof.value(&play(&root, "g5f7"), None), Some(3));
        assert_eq!(proof.value(&play(&root, "h4h5"), None), None);
        // A failed walk leaves the next one unharmed.
        assert_eq!(proof.value(&root, None), Some(4));
        let (line, at_table) = proof.longest_line(&root, None).unwrap();
        assert!(!at_table);
        assert_eq!(line.len(), 7);
        let end = line.iter().fold(root, |mut pos, &m| {
            pos.play_unchecked(m);
            pos
        });
        assert_eq!(proof.value(&end, None), Some(0));
    }

    /// A proof whose root has the defender to move shows its defences
    /// first, with no move of its own there, and its tree starts with
    /// them.
    #[test]
    fn shows_a_proof_from_the_defender_to_move() {
        let (_, bytes) = small_defended();
        let (header, indices) = decode(&bytes).unwrap().unwrap();
        let (root, attacker, moves) = strategy(&header, &indices, None).unwrap();
        let mut written = Vec::new();
        let shown = super::show(
            root.clone(),
            attacker,
            moves.clone(),
            Default::default(),
            None,
            "",
            Some(&mut written),
            None,
            None,
        )
        .unwrap();
        assert_eq!(
            (shown["moves"].as_u64(), shown.get("move")),
            (Some(3), None)
        );
        assert_eq!(shown["defences"][0][1], 3);
        let pgn = String::from_utf8(written).unwrap();
        assert!(
            pgn.contains("[Result \"1-0\"]") && pgn.contains("}\n1... "),
            "{pgn}"
        );
        assert_eq!(Proof::new(attacker, moves).value(&root, None), Some(3));
    }
}
