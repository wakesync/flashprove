// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines commit, given and open (MACHINE.md, section 5). From the proof: roots, answers at outside points, salts, columns and paths.
//! Checks: columns lead to their root, sizes fit, and a stack is opened once and all at once. Later lines test the values.

use crate::Machine;
use crate::field::{F, Field};
use crate::hash::{Tag, hash, plain, siblings, top};
use crate::json::Json;
use crate::memory::{Memory, Run};
use crate::parallel::aside;
use crate::transcript::{Mark, Transcript, is_blind};
use std::collections::HashMap;
use std::ops::Range;

#[derive(Clone, Copy, PartialEq)]
pub enum Salt {
    Master = 1,
    Copy,
    Proof,
}

#[derive(Clone, Copy, PartialEq)]
struct Tree {
    root: &'static [u8],
    leaves: usize,
    cosets: Option<usize>,
    /// The number of values in a column.
    height: usize,
    salt: Option<Salt>,
}

pub struct Commitment {
    tree: Tree,
    /// Which of a card's rows in the tree are its own.
    rows: Range<usize>,
    line: &'static Json,
}

/// A tree's opened columns. A stack's serve several lines.
pub struct Opening {
    tree: Tree,
    first: usize,
    end: Mark,
    columns: Vec<(usize, &'static [u8])>,
    /// For each of a card's rows, whether a line has taken it.
    taken: Vec<bool>,
}

impl Opening {
    fn read(transcript: &mut Transcript, tree: Tree, first: usize, t: usize, cards: usize) -> Opening {
        let strings = transcript.strings(first, t);
        let positions = Vec::from_iter((0..t).map(|q| strings.below(q, tree.leaves)));
        let last = HashMap::<_, _>::from_iter(positions.iter().zip(0..));
        let (mut columns, mut leaves) = (HashMap::new(), Vec::new());
        for (&i, _) in positions.iter().zip(0..).filter(|(i, q)| last[i] == *q) {
            let salt = tree.salt.map(|kind| (transcript.read(32), [kind as u8, (i >> 32) as u8]));
            let column = transcript.read(16 * tree.height);
            columns.insert(i, column);
            leaves.push((i, column, salt));
        }
        let paths = transcript.read(32 * siblings(positions.iter().copied(), tree.leaves));
        let leaf = |(i, column, salt): (usize, &[u8], Option<(&[u8], [u8; 2])>)| match salt {
            Some((salt, kind)) => (i, hash(&[column, salt, &(i as u32).to_le_bytes(), &kind], Tag::Leaf)),
            None => (i, plain(column)),
        };
        let leads = move || is_blind() || top(leaves.into_iter().map(leaf).collect(), tree.leaves, paths) == tree.root;
        aside(move || ensure!(leads(), "the opened columns do not lead to the root"));
        let columns = positions.iter().map(|i| (*i, columns[i])).collect();
        Opening { tree, first, end: transcript.mark(), columns, taken: vec![false; tree.height / cards] }
    }
}

fn part_sizes(line: &Json, key: &str) -> impl Iterator<Item = usize> {
    line["parts"].list().iter().map(move |part| part.only("b o c rows len stride blocks")[key].size())
}

/// Where the values of a line's rows go: to each card, or to one shared run.
pub fn row_runs<'a>(memory: &'a Memory, line: &Json, key: &str, n: usize) -> Vec<Run<'a>> {
    if line.or("woven", false) { vec![memory.shared(&line[key], n)] } else { memory.own_runs(&line[key], n) }
}

/// Hands some rows of these columns to the cards, row after row.
pub fn deal_rows<'a>(columns: impl ExactSizeIterator<Item = &'a [u8]>, rows: &Range<usize>, outs: &[Run]) {
    let t = columns.len();
    for (q, column) in columns.enumerate() {
        for (i, x) in column[16 * outs.len() * rows.start..16 * outs.len() * rows.end].chunks(16).enumerate() {
            outs[i % outs.len()].set(i / outs.len() * t + q, F::decode(x));
        }
    }
}

impl Machine {
    fn note(&mut self, commitment: Commitment, len: usize, z: impl Iterator<Item = F>, answers: &[u8]) {
        let Commitment { tree, rows, line } = &commitment;
        let points = line.or("points", 2);
        let (n, outs) = (line["n"].size(), row_runs(&self.memory, line, "answers", points * rows.len()));
        let cosets = tree.cosets.unwrap_or(1);
        assert!(cosets.is_power_of_two() && cosets <= n.min(8), "there can't be {cosets} cosets");
        assert!(!rows.is_empty() && n.is_power_of_two() && n <= cosets << 32, "the commitment is of a wrong size");
        let coefficients = (line.or("tails", 0) + len) * self.memory.cards / outs.len();
        assert!((coefficients.max(1)..=n).contains(&tree.leaves), "the code word is of a wrong length");
        self.memory.shared(&line["z"], points).write(0, z);
        deal_rows(answers.chunks(16 * tree.height), rows, &outs);
        unsafe { self.commitments.insert(self.memory.buffer(&line["tree"], "tree").name, commitment) };
    }

    pub fn commit(&mut self, line: &'static Json) {
        let rows = part_sizes(line, "rows").sum();
        let height = rows * if line.or("woven", false) { 1 } else { self.memory.cards };
        let root = self.transcript.read(32);
        self.transcript.chain("root", root);
        self.transcript.toss(0);
        let z = self.transcript.coins(line.or("points", 2)).into_iter().map(|x| F(3) * x * x);
        let answers = self.transcript.receive_elements(line.or("points", 2) * height);
        let (leaves, salt) = (line["n"].size(), line.get("salt").map(|_| Salt::Proof));
        let commitment = Commitment { tree: Tree { root, leaves, cosets: None, height, salt }, rows: 0..rows, line };
        self.note(commitment, part_sizes(line, "len").fold(0, usize::max), z, answers);
    }

    pub fn given(&mut self, line: &'static Json) {
        let Some(&stack) = self.stacks.get(line["stack"].text()) else { reject!("the statement lacks this stack") };
        let (start, height) = (line["start"].size(), self.memory.cards * line["total"].size());
        ensure!(stack.answers.len() == stack.z.len() * height, "the stack has another number of points or rows");
        let cosets = line.get("cosets").map(Json::size);
        let tree = Tree { root: stack.root, leaves: line["n"].size(), cosets, height, salt: stack.salt };
        let commitment = Commitment { tree, rows: start..start + line["rows"].size(), line };
        self.note(commitment, line["len"].size(), stack.z.chunks(16).map(F::decode), stack.answers);
    }

    pub fn open(&mut self, line: &Json, unread: bool) {
        let Some(Commitment { tree, rows, line: source }) = self.commitments.get(line["tree"].text()) else {
            reject!("the tree was not committed")
        };
        let (first, t) = (line["first"].size(), line["t"].size());
        let same = "n cosets salt keep stack start total".split(' ').all(|key| line.get(key) == source.get(key));
        let same = same && line["rows"].size() == rows.len() && line.or("woven", false) == source.or("woven", false);
        assert!(same && t > 0, "the opening does not fit its commitment");
        if let Some(len) = source.get("len") {
            let fits = line["tails"] == source["tails"] && part_sizes(line, "len").all(|own| own <= len.size());
            assert!(fits, "the opened rows are not of the given sizes");
        }

        let outs = row_runs(&self.memory, line, "cols", rows.len() * t);
        let opening = self.opening.take();
        let mut opening = opening.unwrap_or_else(|| Opening::read(&mut self.transcript, *tree, first, t, outs.len()));
        let earlier = (opening.tree, opening.first, opening.columns.len(), opening.end);
        assert!(earlier == (*tree, first, t, self.transcript.mark()), "a stack must be opened all at once");
        assert!(!opening.taken[rows.clone()].contains(&true), "a row is opened twice");
        opening.taken[rows.clone()].fill(true);

        let positions = opening.columns.iter().map(|&(i, _)| match tree.cosets.map(|c| tree.leaves / c) {
            Some(n) => F(3).pow((i / n) as u128) * F::point(i % n, n),
            None => F(i as u128),
        });
        self.memory.buffer(&line["pos"], tree.cosets.map_or("list", |_| "field")).shared().write(0, positions);
        (!unread).then(|| deal_rows(opening.columns.iter().map(|column| column.1), rows, &outs));
        let more = opening.taken.contains(&false);
        assert!(line.or("more", false) == more, "more must be {more}");
        self.opening = more.then_some(opening);
    }
}
