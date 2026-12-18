// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Folded messages, whose small roots are tied to a binary root (LONG.md, section 1).

use super::parts::{Part, add_to};
use crate::Machine;
use crate::binary::draw_positions;
use crate::ext::{E, dot, point};
use crate::flow::Table;
use crate::hash::{plain, siblings, top};
use crate::json::Json;
use crate::memory::Memory;
use crate::nested::Words;
use crate::parallel::{aside, parallel};
use crate::transcript::is_blind;
use std::collections::BTreeMap;
use std::iter::zip;
use std::sync::{Arc, Mutex, OnceLock};

const OUTSIDE: usize = 7;
/// The outside points weigh no term that begins below this coefficient.
const SKIP: usize = 352;

#[derive(PartialEq)]
enum Stage {
    Committed,
    Opened,
    Weighed,
}

pub struct Folded {
    root: &'static [u8],
    sizes: [usize; 2],
    /// Points and the values there. At last only the outside points are left, with their weights.
    points: Vec<(E, E)>,
    stage: Stage,
    /// The opened points, and this tree's factor on their weights.
    inside: Option<(Arc<Inside>, E)>,
}

/// The opened points v with their eta, which the trees of one line share, and the sums that eta and eta v gave so far.
#[derive(Default)]
struct Inside {
    points: Vec<(E, E)>,
    known: Mutex<BTreeMap<([usize; 3], Vec<[u64; 2]>), Arc<OnceLock<[Vec<E>; 2]>>>>,
}

fn power(x: E, exponent: usize) -> E {
    (0..usize::BITS - exponent.leading_zeros())
        .rfold(E::ONE, |y, bit| if exponent >> bit & 1 == 1 { y * y * x } else { y * y })
}

/// What the weights w v^from, w v^(from + 2), ... on n columns from "at" on give under m, summed over the pairs (v, w).
fn series(pairs: impl Iterator<Item = (E, E)>, m: &[E], at: usize, n: usize, from: usize) -> Vec<E> {
    let mut sums = vec![E::ZERO; (at + n).div_ceil(m.len()) - at / m.len()];
    for (v, w) in pairs {
        let mut powers = vec![E::ONE, v * v];
        (2..=m.len()).for_each(|i| powers.push(powers[i / 2] * powers[i - i / 2]));
        let share = |start: usize, n: usize| dot(zip(&m[start..start + n], &powers));
        let head = n.min(at.next_multiple_of(m.len()) - at);
        let (whole, tail, mut w) = ((n - head) / m.len(), (n - head) % m.len(), w * power(v, from));
        let (first, rest) = sums.split_at_mut((head > 0) as usize);
        first.iter_mut().for_each(|sum| *sum = *sum + w * share(at % m.len(), head));
        w = w * powers[head];
        let (mut x, step) = (w * share(0, m.len()), powers[m.len()]);
        rest[..whole].iter_mut().for_each(|sum| (*sum, x) = (*sum + x, x * step));
        rest[whole..].iter_mut().for_each(|sum| *sum = *sum + w * power(step, whole) * share(0, tail));
    }
    sums
}

pub fn folds_part(folded: &Table<Folded>, term: &Json, at: usize, m: &[E; 64]) -> Part {
    let [count, from] =
        ["count", "from"].map(|key| term.only("at shape words bits R start count from folds")[key].size());
    ensure!(count > 0 && term["folds"].list().len() <= 32, "the folds don't fit");
    let (mut outside, mut groups) = (Vec::new(), Vec::<(Arc<Inside>, [E; 2])>::new());
    for (tree, m) in term["folds"].list().iter().zip(m.chunks(2)) {
        let Some(Folded { points, inside: Some((inside, alpha)), .. }) = folded.get(tree.text()) else {
            reject!("a fold has no weights")
        };
        outside.extend(points.iter().filter(|_| from >= SKIP).map(|&(z, weight)| (z, weight * (m[0] + m[1] * z))));
        if !groups.last().is_some_and(|last| Arc::ptr_eq(&last.0, inside)) {
            groups.push((inside.clone(), [E::ZERO; 2]));
        }
        let factors = &mut groups.last_mut().unwrap().1;
        *factors = [factors[0] + *alpha * m[0], factors[1] + *alpha * m[1]];
    }
    Box::new(move |m, on_card, out| {
        let on_cards = |&(v, w): &(E, E)| {
            let step = power(v, 2 * count);
            (v, w * on_card.iter().rfold(E::ZERO, |later, &g| later * step + g))
        };
        let mut sums = series(outside.iter().map(on_cards), m, at, count, from);
        for (inside, [a, b]) in &groups {
            let key = ([at % m.len(), count, from], m.iter().chain(on_card).map(|x| x.0).collect());
            let known = inside.known.lock().unwrap().entry(key).or_default().clone();
            let [low, high] =
                known.get_or_init(|| [0, 1].map(|h| series(inside.points.iter().map(on_cards), m, at, count, from + h)));
            zip(&mut sums, zip(low, high)).for_each(|(sum, (&low, &high))| *sum = *sum + *a * low + *b * high);
        }
        add_to(out, (at / m.len()..).zip(sums));
    })
}

impl Machine {
    pub fn fold_commit(&mut self, line: &Json) {
        let sizes @ [n, _] = ["n", "count"].map(|key| line[key].size());
        assert!(n.is_power_of_two() && (1 << 8..=1 << 29).contains(&n), "the code is of a wrong size");
        let root = self.transcript.read(32);
        self.transcript.chain("root", root);
        self.transcript.toss(0);
        let z = self.transcript.strings(0, OUTSIDE).items(0..OUTSIDE, 32, E::coin);
        let points = z.into_iter().zip(self.transcript.receive_bytes(16 * OUTSIDE).chunks(16).map(E::decode)).collect();
        let new = Folded { root, sizes, points, stage: Stage::Committed, inside: None };
        let old = unsafe { self.folded.insert(self.memory.buffer(&line["tree"], "tree").name, new) };
        ensure!(old.is_none(), "a tree is committed twice");
    }

    fn folded(&mut self, name: &Json, stage: Stage) -> &mut Folded {
        let tree = unsafe { self.folded.get_mut(name.text()) }.filter(|tree| tree.stage == stage);
        tree.unwrap_or_else(|| reject!("no such tree is waiting"))
    }

    pub fn fold_open(&mut self, line: &Json) {
        let [n, t, cell, first] = ["n", "t", "cell", "first"].map(|key| line[key].size());
        let positions = draw_positions(self.transcript.strings(first, t), n, cell, t);
        let inside =
            Vec::from_iter(positions.iter().flat_map(|&a| (0..16).map(move |j| point(1 << 31 | a) * (1 << j))));
        let (missing, mut all) = (siblings(positions.iter().copied(), n), vec![]);
        for json in line["trees"].list() {
            let [leaves, paths] = [128 * t, 32 * missing].map(|n| self.transcript.read(n));
            let tree = self.folded(&json.only("tree tail in count")["tree"], Stage::Committed);
            ensure!(tree.sizes == [n, json["count"].size()], "the opening does not fit its commitment");
            all.push([leaves, paths, tree.root]);
            let words = leaves.as_chunks().0.iter().map(|&word| E([u64::from_le_bytes(word), 0]));
            tree.points.splice(..0, inside.iter().copied().zip(words));
            tree.stage = Stage::Opened;
        }
        let leads = move |[leaves, paths, root]: [&[u8]; 3]| {
            is_blind() || top(positions.iter().copied().zip(leaves.chunks(128).map(plain)).collect(), n, paths) == root
        };
        aside(move || _ = parallel(all.len(), 1, |i| ensure!(leads(all[i.start]), "the leaves do not lead to the root")));
    }

    pub fn fold_weigh(&mut self, line: &Json) {
        let (trees, first) = (line["trees"].list(), line["first"].size());
        let points = trees.first().map_or(0, |name| self.folded(name, Stage::Opened).points.len());
        let coins = self.transcript.strings(first, points + trees.len()).items(0..points + trees.len(), 32, E::coin);
        let ((eta, alphas), mut total) = (coins.split_at(points), E::ZERO);
        let mut shared = None;
        for (name, &alpha) in trees.iter().zip(alphas) {
            let tree = self.folded(name, Stage::Opened);
            let opened = || zip(&tree.points[..points - OUTSIDE], eta).map(|(x, &eta)| (x.0, eta));
            ensure!(tree.points.len() == points, "the trees were opened apart");
            let inside =
                shared.get_or_insert_with(|| Arc::new(Inside { points: opened().collect(), ..Inside::default() }));
            ensure!(opened().eq(inside.points.iter().copied()), "the trees were opened apart");
            total = total + alpha * dot(zip(eta, tree.points.iter().map(|x| &x.1)));
            tree.points = zip(&tree.points, eta).skip(points - OUTSIDE).map(|(x, &eta)| (x.0, alpha * eta)).collect();
            (tree.inside, tree.stage) = (Some((inside.clone(), alpha)), Stage::Weighed);
        }
        self.memory.elements(&line["phi"], 1).add(0, total);
    }
}

/// The value at a point of a term on whole columns, under nested roots. Runs of 2^q columns share their addresses' upper bits.
pub fn columns_value(memory: &Memory, trees: &Table<Folded>, term: &Json, words: &Words, on_card: &[E]) -> E {
    let sizes = |key: &str| Vec::from_iter(term[key].list().iter().map(Json::size));
    let (at, &[long, parts]) = (sizes("at"), &sizes("shape")[..]) else { reject!("a shape has two sizes") };
    let (start, end, planes) =
        (term["start"].size(), term["start"].size() + term["count"].size(), parts * term["R"].size());
    ensure!((1..=13).contains(&at.len()) && long * planes > 0 && planes.is_multiple_of(128), "the term is malformed");
    let cut = term.get("words").map(|_| sizes("words") == [0, planes / 2] && term["bits"].size() == 6);
    ensure!(cut != Some(false), "the term needs one cut, into whole columns");
    let (m, bits, slices) = (words.low(0, 6).try_into().unwrap(), at.len() - 1, planes / 128);
    // Longer runs pay for long terms, if they stay in line.
    let most = term.get("pages").map_or(6, |_| (start | term["len"].size()).trailing_zeros().min((end - start + 1).ilog2() / 2));
    let q = if slices == 1 { bits.min(most.max(8) as usize - 2).min(long.trailing_zeros() as usize) } else { 0 };
    let part = match term.get("folds") {
        Some(_) => folds_part(trees, term, start % (1 << q), m),
        None => memory.switch_part(term, start % (1 << q), m),
    };
    let sums = Mutex::new(vec![E::ZERO; end.div_ceil(1 << q) - (start >> q)]);
    part(words.low(6, q), on_card, &sums);
    let sums = sums.into_inner().unwrap();
    let run = |j: usize| {
        let (place, slice) = ((j << q) / slices, (j << q) % slices);
        let (a, before) = (place % long, place / long * slices + slice);
        let i = bits.min((a ^ long).ilog2() as usize);
        let column = if i == bits { before * (long >> i << i) + a } else { (before << i) + a % (1 << i) };
        words.block(q + 6, if cut.is_some() { 1 } else { 64 } * at[i] + 64 * column) * sums[j - (start >> q)]
    };
    parallel(sums.len(), 4096, |j| j.map(|j| run(j + (start >> q))).sum()).into_iter().sum()
}
