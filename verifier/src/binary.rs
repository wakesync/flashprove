// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines bitcommit, bitfold, bitopen, bitend, bitweigh, lift and unpack (MACHINE.md, section 11).
//! From the proof: roots, answers at outside points, rounds in E, columns and paths.
//! Checks: columns lead to their root, and each root is folded and opened once. The values join the binary equation.

use crate::Machine;
use crate::ext::{E, dot, short_dot};
use crate::field::{F, bits_for};
use crate::hash::{Strings, number, plain, siblings, top};
use crate::json::Json;
use crate::memory::{Buffer, Memory, Run};
use crate::nested::{Words, eq_at, eq_table, opening};
use crate::parallel::parallel;
use crate::transcript::{Transcript, is_blind};
use std::array::from_fn;
use std::collections::HashMap;
use std::iter::{successors, zip};
use std::ops::Range;
use std::sync::{Arc, OnceLock};

pub struct Root {
    root: &'static [u8],
    line: &'static Json,
    z: Vec<E>,
    answers: Vec<E>,
    /// The rows' weights m, once they are folded, and for the end the fold's coins and 1 / pi.
    fold: OnceLock<([E; 64], Vec<E>, E)>,
    /// The positions and their weights.
    opened: OnceLock<(Vec<usize>, Vec<E>)>,
    end: OnceLock<End>,
}

/// The last sum-check's point, and what follows from it for every root: its words' point, rooms and factor.
pub struct End {
    r: Vec<E>,
    on_card: Vec<E>,
    over_pi: E,
    openings: E,
    words: HashMap<&'static str, (Vec<E>, Vec<(usize, usize)>, E)>,
}

/// An element of E, as its two words.
type Short = [u64; 2];

/// Consecutive elements of E. Each has half of its bits in one cell, and half in the next.
#[derive(Clone, Copy)]
pub struct Elements<'a>(Run<'a>);

impl Elements<'_> {
    pub fn get(self, i: usize) -> E {
        let (F(low), F(high)) = (self.0.get(2 * i), self.0.get(2 * i + 1));
        E([low as u64, high as u64])
    }

    fn set(self, i: usize, E([a, b]): E) {
        self.0.set(2 * i, F(a as u128));
        self.0.set(2 * i + 1, F(b as u128));
    }

    pub fn add(self, i: usize, x: E) {
        self.set(i, self.get(i) + x);
    }
}

impl Memory {
    pub fn elements(&self, spot: &Json, n: usize) -> Elements<'_> {
        Elements(self.shared_of("ext", spot, 2 * n))
    }

    /// A whole buffer, which must be every card's own.
    fn own_buffer(&self, name: &Json, kind: &str) -> &Buffer {
        let buffer = self.buffer(name, kind);
        ensure!(buffer.copies == self.cards, "{} must depend on the card", buffer.name);
        buffer
    }

    /// All columns of a shared buffer of bits, which must have n.
    fn columns(&self, name: &Json, n: usize) -> Arc<Vec<Short>> {
        let bits = self.buffer(name, "bits");
        ensure!(!bits.each && n <= bits.n, "{} must be shared, and long enough", bits.name);
        let all = || Arc::new(polynomials(bits, 0, bits.n));
        bits.still_tossed().map_or_else(all, |(_, columns, _)| columns.get_or_init(all).clone())
    }

    /// A fingerprint's weights on a table, at a point.
    fn table_value(&self, term: &Json, words: &Words, on_card: &[E]) -> E {
        term.only("at shape words bits R scale b b2 run c c0 c1 d A J2 from count places draw");
        let [rows, a, j2, from, count] = ["R", "A", "J2", "from", "count"].map(|key| term[key].size());
        let sizes = |key: &str| Vec::from_iter(term[key].list().iter().map(Json::size));
        let (at, &[long, parts]) = (sizes("at"), &sizes("shape")[..]) else { reject!("a shape has two sizes") };
        let (width, run, whole) = (rows / 2, term["run"].size(), |x: &[Short]| Vec::from_iter(x.iter().map(|&x| E(x))));
        let (&[first, end], u) =
            (&term.get("words").map_or(vec![0, width * parts], |_| sizes("words"))[..], term.or("bits", 6usize))
        else {
            reject!("a cut has two ends")
        };
        ensure!(first < end && end <= width * parts && u <= 6, "a cut is malformed");
        let (bits, slices, unit) = (
            at.len().wrapping_sub(1),
            (end - first).div_ceil(1 << u),
            if term.get("words").is_some() { 1 } else { 64 },
        );
        ensure!(
            rows.is_multiple_of(2) && ![rows, a, j2, run, long, parts].contains(&0) && bits <= 12,
            "a table is malformed"
        );
        let (b, d) = (self.columns(&term["b"], run.min(a)), self.columns(&term["d"], width));
        let b2 = whole(&self.columns(&term["b2"], a.div_ceil(run)));
        let chunks = (from + count).div_ceil(a * j2) * j2;
        let (c1, c0) = (self.columns(&term["c1"], self.cards), term["c0"].size());
        let c = whole(&self.columns(&term["c"], c0 + chunks)[c0..][..chunks]);
        let over = |cards: &[usize]| times(&c, short_dot(cards.iter().map(|&k| (&on_card[k], &c1[k]))));
        // What d gives on each slice that a part of the long place meets.
        let share = |part: usize| {
            let (on_row, within) = (words.low(0, u), (part * width).max(first)..(part * width + width).min(end));
            let slice = |same: &[usize]| {
                (
                    same[0] - first >> u,
                    short_dot(same.iter().map(|i| (&on_row[(i - first) % (1 << u)], &d[i - part * width]))),
                )
            };
            Vec::from_iter(Vec::from_iter(within).chunk_by(|x, y| x - first >> u == y - first >> u).map(slice))
        };
        let shares = Vec::from_iter((0..parts).map(share));
        // The i for which a's block has size 2^i, and the block's weight on slice m.
        let size = |x: usize| bits.min((x ^ long).ilog2() as usize);
        let block = |j1: usize, m: usize, x: usize, i: usize| {
            let number =
                if i == bits { (j1 * slices + m) * (long >> i << i) + (x >> i << i) } else { j1 * slices + m << i };
            words.block(i + u, unit * at[i] + (number << u))
        };
        // Entries from q on, which lie at these places of one chunk.
        let some = |c: &[E], mut q: usize, chunk: usize, mut x: &[usize]| {
            let mut sum = E::ZERO;
            while let Some(&first) = x.first() {
                let (own, i) = ((from + q) / j2, size(first));
                let (line, low) = (own % a, words.low(u, i));
                let most = if j2 == 1 { (run - line % run).min(a - line) } else { 1 };
                let same = x.split_off(..x.iter().take(most).take_while(|&x| x >> i == first >> i).count()).unwrap();
                let slices: E = shares[chunk % parts].iter().map(|&(m, w)| w * block(chunk / parts, m, first, i)).sum();
                let picked = short_dot(same.iter().map(|x| &low[x & (low.len() - 1)]).zip(&b[line % run..]));
                (sum, q) = (sum + c[own / a * j2 + (from + q) % j2] * b2[line / run] * slices * picked, q + same.len());
            }
            sum
        };
        let total: E = if let Some(places) = term.get("places") {
            let own = |k| (over(&[k]), self.spot(places, "list").run(k, count).read().into_iter().map(|x| x.0 as usize));
            let one = |c: &[E], (q, s): (_, usize)| some(c, q, s / parts / long * parts + s % parts, &[s / parts % long]);
            (0..self.cards).map(own).map(|(c, list)| list.enumerate().map(|x| one(&c, x)).sum()).sum()
        } else if let Some(draw) = term.get("draw") {
            // One place in each group (MACHINE.md, section 12).
            let [first, times, sides, g] =
                ["first", "times", "sides", "g"].map(|key| draw.only("bytes first steps times sides g")[key].size());
            let (steps, groups) = ([0, 1, 2].map(|i| draw["steps"].list()[i].size()), long.div_ceil(g.max(1)));
            let fits = g * times * sides * count > 0 && count.is_multiple_of(times * groups);
            ensure!(fits && j2 == 1, "a draw is malformed");
            let on = |side| over(&Vec::from_iter((0..self.cards).filter(|k| sides * k / self.cards == side)));
            let (c, below) = (Vec::from_iter((0..sides).map(on)), from_fn::<_, 256, _>(|byte| byte % g));
            let (raw, span) = (self.buffer(&draw["bytes"], "raw"), (groups - 1) * steps[2] + sides);
            let start = |turn: usize| first + turn / times * steps[0] + turn % times * steps[1];
            ensure!(start(count / groups - 1) + span <= raw.n, "a view leaves {}", raw.name);
            let near = |turns: &[usize]| {
                let bytes = raw.stream(start(turns[0])..start(turns[turns.len() - 1]) + span);
                let one = |(turn, side): (usize, usize)| {
                    let bytes = &bytes[start(turn) - start(turns[0]) + side..];
                    let mut x = Vec::from_iter((0..groups).map(|i| g * i + below[bytes[i * steps[2]] as usize]));
                    x[groups - 1] = g * (groups - 1) + x[groups - 1] % g % (long - g * (groups - 1));
                    some(&c[side], turn * groups, turn / times, &x)
                };
                turns.iter().flat_map(|&turn| (0..sides).map(move |side| (turn, side))).map(one).sum::<E>()
            };
            let met = Vec::from_iter((0..count / groups).filter(|turn| !shares[turn / times % parts].is_empty()));
            met.chunk_by(|&x, &y| start(y).wrapping_sub(start(x)) < span + 128).map(near).sum()
        } else {
            let fits = from == 0 && count.is_multiple_of(a * j2) && [long, parts] == [a, j2];
            ensure!(fits && (a <= run || run.is_multiple_of(1 << bits)), "a table must have all its places");
            let (c, folds) = (over(&Vec::from_iter(0..self.cards)), words.folds(term["b"].text(), &b, u, bits));
            let blocks = Vec::from_iter(successors(Some(0), |&x| Some(x + (1 << size(x))).filter(|&x| x < a)));
            let on_a = Vec::from_iter(blocks.iter().map(|&x| b2[x / run] * folds[size(x)][x % run >> size(x)]));
            let part = |i: usize| {
                let slice = |&(m, w): &(usize, E)| {
                    w * zip(&blocks, &on_a).map(|(&x, &y)| y * block(i / j2, m, x, size(x))).sum::<E>()
                };
                c[i] * shares[i % j2].iter().map(slice).sum::<E>()
            };
            (0..chunks).map(part).sum()
        };
        total * self.elements(&term["scale"], 1).get(0)
    }
}

fn times(w: &[E], x: E) -> Vec<E> {
    w.iter().map(|&w| w * x).collect()
}

/// The first n columns of a buffer of bits. Each group is four squares of 32 x 32, which are transposed side by side.
fn polynomials(bits: &Buffer, card: usize, n: usize) -> Vec<Short> {
    let group = |cells: &[[u8; 16]; 32]| {
        let word = |i: usize| number(&cells[i / 4][i % 4 * 4..][..4]) as u64;
        let mut rows: [Short; 32] = from_fn(|k| [word(k) | word(32 + k) << 32, word(64 + k) | word(96 + k) << 32]);
        for s in [16, 8, 4, 2, 1] {
            let mask = u64::MAX / ((1 << s) + 1);
            for (k, h) in (0..32).filter(|k| k & s == 0).flat_map(|k| [(k, 0), (k, 1)]) {
                let change = (rows[k][h] >> s ^ rows[k + s][h]) & mask;
                (rows[k][h], rows[k + s][h]) = (rows[k][h] ^ change << s, rows[k + s][h] ^ change);
            }
        }
        rows
    };
    let some = |groups: Range<usize>| {
        let mut columns = Vec::with_capacity(32 * groups.len());
        unsafe { bits.groups(card, groups, |_, cells| columns.extend(group(cells))) };
        columns
    };
    let mut columns = parallel(n.div_ceil(32), 32, some).concat();
    columns.truncate(n);
    columns
}

/// A message of n elements, and the coins that follow it.
fn exchange(transcript: &mut Transcript, work: usize, n: usize, coins: usize) -> (Vec<E>, Vec<E>) {
    let message = transcript.receive_bytes(16 * n).chunks(16).map(E::decode).collect();
    transcript.toss(work);
    (message, transcript.strings(0, coins).items(0..coins, 32, E::coin))
}

/// A sum-check with three variables a round. Returns its coins and the inverse of their product, unless it only reads ahead.
fn block_rounds(
    transcript: &mut Transcript,
    memory: &Memory,
    line: &Json,
    blocks: usize,
    ahead: bool,
) -> Option<(Vec<E>, E)> {
    let work = line["work"].size();
    let (mu, eps) = exchange(transcript, work, 1, 1);
    let (messages, coins): (Vec<_>, Vec<_>) = (0..blocks).map(|_| exchange(transcript, work, 26, 3)).unzip();
    if ahead {
        return None;
    }
    // Coefficient e0 + 3 e1 + 9 e2 is that of X^e0 Y^e1 Z^e2. The sum over the cube gives number 13.
    let powers = |x: E| [E::ONE, x, x * x];
    let monomials = |r: &Vec<E>| from_fn(|e| powers(r[0])[e % 3] * powers(r[1])[e / 3 % 3] * powers(r[2])[e / 9]);
    let monomials: Vec<[E; 27]> = coins.iter().map(monomials).collect();
    let round = |target: E, (sent, monomials): (&Vec<E>, &[E; 27])| {
        let mut h = [&sent[..13], &[target], &sent[13..]].concat();
        h[13] = (0..27).filter(|e| e % 3 > 0 && e / 3 % 3 > 0 && e / 9 > 0).map(|e| h[e]).sum();
        dot(zip(&h, monomials))
    };
    let (phi, unit) =
        (memory.elements(&line["phi"], 1), (eps[0] * monomials.iter().map(|x| x[13]).product::<E>()).inverse());
    phi.set(0, unit * zip(&messages, &monomials).fold(mu[0] + eps[0] * phi.get(0), round));
    let mask_weights = memory.elements(&line["maskw"], 27 * blocks);
    for (a, own) in monomials.iter().enumerate() {
        let others = unit * (a + 1..blocks).map(|b| monomials[b][13]).product::<E>();
        (0..27).for_each(|e| mask_weights.set(27 * a + e, others * own[e]));
    }
    Some((coins.concat(), eps[0] * unit))
}

/// t positions in different cells.
pub fn draw_positions(strings: Strings, n: usize, cell: usize, t: usize) -> Vec<usize> {
    let fits = cell.is_power_of_two() && n.is_multiple_of(cell) && (1..=n / cell).contains(&t);
    assert!(fits, "cannot draw {t} cells of {cell} among {n} positions");
    let mut moved = HashMap::new();
    let next = |q| {
        let v = strings.below(q, n - q * cell);
        let [here, there] = [q, q + v / cell].map(|i| *moved.get(&i).unwrap_or(&i));
        moved.insert(q + v / cell, here);
        cell * there + v % cell
    };
    (0..t).map(next).collect()
}

/// A line's root, which must have been committed with the same values for these keys.
fn find<'a>(roots: &'a crate::flow::Table<Root>, json: &Json, keys: &str) -> &'a Root {
    let Some(root) = roots.get(json["tree"].text()) else { reject!("the tree was not committed") };
    assert!(keys.split_whitespace().all(|key| json[key] == root.line[key]), "the line does not fit its commitment");
    root
}

impl Machine {
    pub fn unpack(&mut self, line: &Json) {
        let (memory, n) = (&self.memory, line["n"].size());
        for (card, out) in memory.runs(&line["out"], 128 * n).into_iter().enumerate() {
            let input = Elements(memory.source(line, "in", "ext", card, 2 * n));
            out.fill(1, |range| range.map(|j| F((input.get(j / 128).0[j / 64 % 2] >> (j % 64) & 1).into())));
        }
    }

    pub fn lift(&mut self, line: &Json) {
        let (memory, n) = (&self.memory, line["n"].size());
        let w = memory.shared(&line["w"], 128).read();
        for (card, out) in memory.runs(&line["out"], n).into_iter().enumerate() {
            let input = Elements(memory.source(line, "in", "ext", card, 2 * n));
            let lifted = |x: E| (0..128).filter(|j| x.0[j / 64] >> (j % 64) & 1 == 1).map(|j| w[j]).sum::<F>();
            out.fill(128, |range| range.map(|i| lifted(input.get(i))));
        }
    }

    pub fn bit_commit(&mut self, line: &'static Json) {
        let (n, len) = (line["n"].size(), line["len"].size());
        assert!(n.is_multiple_of(256) && self.memory.cards * len < n && n <= 1 << 29, "the code is of a wrong size");
        assert!((3..=8).contains(&line["points"].size()), "a binary root has 3 to 8 outside points");
        let root = self.transcript.read(32);
        self.transcript.chain("root", root);
        let z = exchange(&mut self.transcript, 0, 0, line["points"].size()).1;
        let answers = self.transcript.receive_bytes(16 * 64 * z.len()).chunks(16).map(E::decode).collect();
        let root =
            Root { root, line, z, answers, fold: OnceLock::new(), opened: OnceLock::new(), end: OnceLock::new() };
        unsafe { self.roots.insert(self.memory.buffer(&line["tree"], "tree").name, root) };
    }

    pub fn binary_coins(&mut self, line: &Json) {
        let out = Elements(self.memory.buffer(&line["out"], "ext").shared());
        let n = out.0.len() / 2;
        let coins = self.transcript.strings(line["first"].size(), n).items(0..n, 32, E::coin);
        (0..).zip(coins).for_each(|(i, x)| out.set(i, x));
    }

    pub fn bit_fold(&mut self, line: &Json, ahead: bool) {
        ensure!(line.or("nested", false), "roots must be nested");
        let Some((r, over_pi)) = block_rounds(&mut self.transcript, &self.memory, line, 2, ahead) else { return };
        let m: [E; 64] = from_fn(|row| (0..6).map(|a| if row >> a & 1 == 1 { r[a] } else { r[a] + E::ONE }).product());
        for json in line["roots"].list() {
            let root =
                find(&self.roots, json.only("tree len tails label pieces cuts islands terms out weights"), "len");
            ensure!(root.fold.set((m, r.clone(), over_pi)).is_ok(), "a root is folded twice");
        }
    }

    pub fn bit_open(&mut self, line: &Json, ahead: bool) {
        let (root, transcript) = (find(&self.roots, line, "n len"), &mut self.transcript);
        let [n, t, cell, first] = ["n", "t", "cell", "first"].map(|key| line[key].size());
        assert!(cell >= 4, "a cell must hold four leaves");
        let positions = draw_positions(transcript.strings(first, t), n, cell, t);
        let columns = Vec::from_iter(transcript.read(512 * t).chunks(512));
        let (others, paths) = (transcript.read(96 * t), transcript.read(32 * siblings(positions.iter().map(|x| x / 4), n / 4)));
        let node = |(q, others): (usize, &[u8])| {
            let (before, after) = others.split_at(positions[q] % 4 * 32);
            (positions[q] / 4, plain(&[before, &plain(columns[q]), after].concat()))
        };
        ensure!(
            ahead || is_blind() || top(others.chunks(96).enumerate().map(node).collect(), n / 4, paths) == root.root,
            "the opened columns do not lead to the root"
        );
        transcript.toss(line["work"].size());
        let eta = transcript.strings(0, t + root.z.len()).items(0..t + root.z.len(), 32, E::coin);
        if ahead {
            return;
        }

        let Some(&(m, ..)) = root.fold.get() else { reject!("a root is opened before it is folded") };
        let fold = |column: &&[u8]| zip(column.as_chunks().0, m).map(|(&word, x)| x * u64::from_le_bytes(word)).sum();
        let values = Vec::from_iter(columns.iter().map(fold).chain(root.answers.chunks(64).map(|x| dot(zip(&m, x)))));
        self.memory.elements(&line["phi"], 1).add(0, dot(zip(&eta, &values)));
        ensure!(root.opened.set((positions, eta)).is_ok(), "a root is opened twice");
    }

    pub fn bit_end(&mut self, line: &Json, ahead: bool) {
        let (len, blocks, card_bits) = (line["len"].size(), line["blocks"].size(), bits_for(self.memory.cards));
        let Some((r, over_pi)) = block_rounds(&mut self.transcript, &self.memory, line, blocks, ahead) else { return };
        let (bits, mut openings, mut words) = (bits_for(len), vec![], HashMap::new());
        ensure!(bits + card_bits <= r.len(), "the last sum-check is too short");
        let on_card = &r[bits..][..card_bits];
        let (own, trees) = (find(&self.roots, line, "len"), line["trees"].list());
        let mut waiting = vec![(line["tree"].text(), r[..bits].to_vec(), eq_at(&r[bits + card_bits..], 0))];
        while let Some((name, on_column, factor)) = waiting.pop() {
            let found = self.roots.get(name).and_then(|x| Some((x.line, &x.z, x.fold.get()?, x.opened.get()?)));
            let Some((line, z, (_, coins, over_pi), (positions, eta))) = found else { reject!("{name} isn't opened") };
            let own = on_column.clone();
            openings.push(move || factor * opening(positions, z, eta, on_card, &own, line["len"].size()));
            let (point, factor, mut rooms) = ([&coins[..], &on_column].concat(), factor * *over_pi, vec![]);
            for island in line.get("islands").map_or(&[][..], Json::list) {
                ensure!(trees.contains(&island["tree"]), "a root is left out");
                let inner = find(&self.roots, island.only("tree at room"), "").line["len"].size();
                let (k, at) = (bits_for(inner), [0, 1].map(|h| 64 * island["at"].list()[h].size()));
                ensure!(
                    at.iter().all(|at| at % (1 << k) == 0) && inner <= 64 * island["room"].size(),
                    "an island is out of line"
                );
                ensure!(k <= point.len(), "an island is too large");
                let [low, high] = at.map(|at| eq_at(&point[k..], at >> k));
                waiting.push((island["tree"].text(), point[..k].to_vec(), factor * (low + high * E::Y)));
                rooms.extend(at.map(|at| (at, 64 * island["room"].size())));
            }
            ensure!(words.insert(name, (point, rooms, factor)).is_none(), "a root lies on two islands");
        }
        ensure!(words.len() == trees.len(), "a root is left out");
        let end = End {
            on_card: eq_table(on_card),
            r: r[..bits].to_vec(),
            over_pi: over_pi * eq_at(&r[bits + card_bits..], 0),
            openings: parallel(openings.len(), 1, |i| openings[i.start]()).into_iter().sum(),
            words,
        };
        ensure!(own.end.set(end).is_ok(), "a root is ended twice");
    }

    pub fn bit_weigh(&mut self, line: &Json) {
        #[cfg(feature = "chain")]
        let folded = self.folded;
        let (Some(end), memory) = (find(&self.roots, line, "").end.get(), &self.memory) else {
            reject!("bitend must come first")
        };
        let value = |root: &Json| {
            let Some((point, rooms, factor)) = end.words.get(root.only("tree terms")["tree"].text()) else {
                reject!("the tree was not committed")
            };
            let (words, terms) = (Words::new(point, rooms.clone()), root["terms"].list());
            let value = |term: &Json| {
                #[cfg(feature = "chain")]
                if term.get("start").is_some() {
                    return crate::folded::columns_value(memory, &folded, term, &words, &end.on_card);
                }
                memory.table_value(term, &words, &end.on_card)
            };
            *factor * parallel(terms.len(), 1, |i| value(&terms[i.start])).into_iter().sum::<E>()
        };
        let roots = line["roots"].list();
        let total = end.openings + parallel(roots.len(), 1, |i| value(&roots[i.start])).into_iter().sum();
        let (out, on_column) = (memory.own_buffer(&line["out"], "ext"), eq_table(&end.r));
        for (card, &w) in end.on_card.iter().enumerate() {
            let w = w * total * end.over_pi;
            (0..out.n / 2).for_each(|i| Elements(out.on(card)).set(i, w * on_column[i]));
        }
    }
}
