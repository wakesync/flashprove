// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lays cells out as records, and writes and runs tapes (MACHINE.md, section 17).

use super::cells::{Cell, Cells};
use crate::field::{Dot, F};
use crate::hash::number;
use crate::json::Json;
use crate::parallel::parallel;
use std::io::Write;

/// The blocks in the order of the address space. A step runs them backwards.
const FAN: [usize; 3] = [16, 2, 1];
const X: usize = 3;
const ONE: u32 = mark(X, 1);
const UNUSED: [u32; 2] = [mark(X, 0); 2];
/// Up to so many products a chain of small records takes fewer gates.
const CHAIN: usize = 6;

const fn mark(block: usize, record: usize) -> u32 {
    (block << 30 | record) as u32
}

fn split(x: u32) -> (usize, usize) {
    (x as usize >> 30, x as usize % (1 << 30))
}

#[derive(Default)]
pub struct Tape {
    gates: [Vec<[u32; 2]>; 3],
    /// A record reads only lower levels.
    levels: [Vec<u32>; 3],
    inputs: usize,
    pub depth: u32,
    /// For each line its products, its gates with the unused ones, and its records.
    pub bill: Vec<[u64; 3]>,
    line: usize,
}

impl Tape {
    fn level(&self, gate: &[u32; 2]) -> u32 {
        gate.map(split).iter().map(|&(block, r)| if block == X { 0 } else { self.levels[block][r] }).fold(0, u32::max)
    }

    fn record(&mut self, block: usize, gates: &[[u32; 2]]) -> u32 {
        let level = 1 + gates.iter().map(|x| self.level(x)).fold(0, u32::max);
        self.depth = self.depth.max(level);
        self.gates[block].extend(gates.iter().chain([UNUSED].iter().cycle()).take(FAN[block]));
        self.levels[block].push(level);
        self.bill[self.line].iter_mut().zip([gates.len(), FAN[block], 1]).for_each(|(x, y)| *x += y as u64);
        ensure!(self.levels[block].len() < 1 << 30, "the circuit is too long");
        mark(block, self.levels[block].len() - 1)
    }

    /// Leaves at most sixteen gates with the same sum.
    fn shorten(&mut self, gates: &mut Vec<[u32; 2]>) {
        let mut done = 0;
        if gates.len() > 2 {
            gates.sort_by_cached_key(|x| self.level(x));
        }
        while gates.len() - done > 16 {
            let over = gates.len() - done - 16;
            let n = if over < CHAIN - 1 { over + 1 } else { 16 };
            let part = self.sum(&mut gates[done..done + n].to_vec());
            let level = self.level(&[part, ONE]);
            let later = gates[done + n..].iter().rev().take(4096).take_while(|x| self.level(x) > level + 8).count();
            gates.insert(gates.len() - later % 4096, [part, ONE]);
            done += n;
        }
        gates.drain(..done);
    }

    fn sum(&mut self, gates: &mut Vec<[u32; 2]>) -> u32 {
        self.shorten(gates);
        match gates[..] {
            [] => UNUSED[0],
            [[x, ONE]] | [[ONE, x]] => x,
            [_] => self.record(2, gates),
            [a, b, ref rest @ ..] if rest.len() + 2 <= CHAIN => {
                let first = self.record(1, &[a, b]);
                rest.iter().fold(first, |sum, &x| self.record(1, &[[sum, ONE], x]))
            }
            _ => self.record(0, gates),
        }
    }

    /// Drops what no output needs, and folds sums that are only added once into their reader.
    pub fn lay(cells: &Cells, outputs: &[Cell], inputs: usize, lines: usize) -> Tape {
        // A use in a product counts twice.
        let mut uses = vec![0u8; cells.lines.len()];
        outputs.iter().filter_map(|x| x.sum()).for_each(|i| uses[i] = uses[i].saturating_add(1));
        for i in (0..uses.len()).rev() {
            for gate in if uses[i] > 0 { cells.gates(i) } else { &[] } {
                let weight = if gate[0] == Cell::ONE { 1 } else { 2 };
                gate.iter().filter_map(|x| x.sum()).for_each(|j| uses[j] = uses[j].saturating_add(weight));
            }
        }
        let mut tape = Tape { bill: vec![[0; 3]; lines], inputs, ..Tape::default() };
        tape.gates[0] = vec![UNUSED; 16 * outputs.len()];
        tape.levels[0] = vec![0; outputs.len()];
        let mut at = vec![UNUSED[0]; uses.len()];
        let flat = |at: &[u32], top: &[[Cell; 2]]| {
            let (mut gates, mut open) = (Vec::with_capacity(top.len()), vec![top]);
            while let Some(pairs) = open.pop() {
                for gate in pairs {
                    match gate[1].sum().filter(|&j| uses[j] == 1) {
                        Some(j) => open.push(cells.gates(j)),
                        None => gates.push(gate.map(|x| x.sum().map_or(mark(X, x.0 as usize), |j| at[j]))),
                    }
                }
            }
            gates.retain(|x| !x.contains(&UNUSED[0]));
            gates
        };
        for i in (0..uses.len()).filter(|&i| uses[i] > 1) {
            tape.line = cells.lines[i] as usize;
            at[i] = tape.sum(&mut flat(&at, cells.gates(i)));
        }
        for (r, &x) in outputs.iter().enumerate() {
            let mut gates = flat(&at, &[[Cell::ONE, x]]);
            tape.line = x.sum().map_or(0, |j| cells.lines[j] as usize);
            tape.shorten(&mut gates);
            tape.gates[0][16 * r..][..gates.len()].copy_from_slice(&gates);
            tape.bill[tape.line].iter_mut().zip([gates.len(), 16, 1]).for_each(|(x, y)| *x += y as u64);
        }
        tape
    }

    pub fn records(&self) -> [usize; 4] {
        [self.levels[0].len(), self.levels[1].len(), self.levels[2].len(), self.inputs]
    }

    pub fn write(&self, shape: &Shape, folder: &str) {
        let fits = self.records().iter().zip(shape.cells).all(|(&n, room)| n <= shape.cards * room)
            && self.inputs <= shape.cards * (shape.cells[X] - shape.words);
        ensure!(
            fits,
            "the circuit needs {:?} records, and has room for {} x {:?}",
            self.records(),
            shape.cards,
            shape.cells
        );
        // Records go in the order of their levels.
        let (mut ends, mut places, mut orders) = (vec![], vec![], vec![]);
        for levels in &self.levels {
            let (mut next, mut order) = (vec![0u32; self.depth as usize + 2], vec![0; levels.len()]);
            levels.iter().for_each(|&x| next[x as usize + 1] += 1);
            (1..next.len()).for_each(|i| next[i] += next[i - 1]);
            let place = Vec::from_iter(levels.iter().map(|&x| (next[x as usize], next[x as usize] += 1).0));
            place.iter().zip(0..).for_each(|(&x, i)| order[x as usize] = i);
            _ = (ends.push(next), places.push(place), orders.push(order));
        }
        let steps = Vec::from_iter(
            (1..=self.depth as usize)
                .map(|i| [(shape.cards * shape.cells[X]) as u32, ends[0][i], ends[1][i], ends[2][i]]),
        );
        let create = |name| crate::create(&format!("{folder}/{name}"));
        create("steps").write_all(&Vec::from_iter(steps.as_flattened().iter().flat_map(|x| x.to_le_bytes()))).unwrap();
        let address =
            |(block, r): (usize, usize)| shape.address(block, if block == X { r } else { places[block][r] as usize });
        let part = |card, side: usize, block: usize| {
            let gates = |r| {
                &orders[block].get(r).map_or(&[UNUSED; 16][..], |&i: &usize| &self.gates[block][FAN[block] * i..])
                    [..FAN[block]]
            };
            let gates = (card..).step_by(shape.cards).take(shape.cells[block]).flat_map(gates);
            Vec::from_iter(gates.flat_map(|x| (address(split(x[side])) as u32).to_le_bytes()))
        };
        let (mut file, parts) =
            (create("addresses"), parallel(6 * shape.cards, 1, |i| part(i.start / 6, i.start / 3 % 2, i.start % 3)));
        parts.iter().for_each(|x| file.write_all(x).unwrap());
    }
}

#[derive(Clone, Copy)]
pub struct Shape {
    pub cards: usize,
    /// A card's cells in each block.
    pub cells: [usize; 4],
    pub outputs: usize,
    pub words: usize,
}

impl Shape {
    pub fn new(json: &Json, cards: usize) -> Shape {
        let cells = Vec::from_iter(json["blocks"].list().iter().map(|x| x.size() << json["unit"].size()));
        Shape {
            cards,
            cells: cells.try_into().unwrap(),
            outputs: json["outputs"].size(),
            words: json.or("words", 0usize) << json["unit"].size(),
        }
    }

    /// A word's record in the last block.
    pub fn word(&self, r: usize) -> usize {
        ensure!(r < self.cards * self.words, "the circuit has no room for word {r}");
        self.cards * (self.cells[X] - self.words + r % self.words) + r / self.words
    }

    fn address(&self, block: usize, record: usize) -> usize {
        let room = self.cells.iter().sum::<usize>().next_power_of_two();
        record % self.cards * room + self.cells[..block].iter().sum::<usize>() + record / self.cards
    }

    /// The outputs by record. It refuses a tape that isn't well formed, or has a cell of formal degree 2^40 in x.
    pub fn run(&self, [addresses, steps]: [&[u8]; 2], x: &[F]) -> Vec<F> {
        let first = |block: usize| (0..block).map(|b| FAN[b] * self.cells[b]).sum::<usize>();
        let (total, outputs) = (first(3), self.cards * self.outputs);
        ensure!(addresses.len() == 8 * self.cards * total && steps.len() % 16 == 0, "the circuit is of a wrong size");
        let mut cells = vec![(F(0), u64::MAX); self.address(0, self.cards - 1) + self.cells.iter().sum::<usize>()];
        let gates = |block: usize, r: usize| {
            let at = 2 * (r % self.cards) * total + first(block) + FAN[block] * (r / self.cards);
            (at..at + FAN[block]).map(|i| [i, i + total].map(|i| number(&addresses[4 * i..][..4]) as usize))
        };
        let value = |cells: &[(F, u64)], block, r| {
            let (mut sum, mut degree) = (Dot::default(), 0);
            for [a, b] in gates(block, r).map(|x| x.map(|i| cells.get(i).copied().filter(|x| x.1 != u64::MAX))) {
                let Some((a, b)) = a.zip(b) else { reject!("a gate reads a cell that isn't computed yet") };
                sum.add(a.0, b.0);
                degree = degree.max(a.1 + b.1);
            }
            ensure!(degree >> 40 == 0, "a cell's degree is too high");
            (sum.value(), degree)
        };
        let words = self.cards * (self.cells[X] - self.words)..self.cards * self.cells[X];
        words.for_each(|r| cells[self.address(X, r)] = (x[r], 1));
        let mut done = [outputs, 0, 0, 0];
        let last = [self.cards * self.cells[X], 0, 0, 0];
        for (k, step) in steps.chunks(16).map(Some).chain([None]).enumerate() {
            for (block, column) in [(X, 0), (2, 3), (1, 2), (0, 1)] {
                let end = step.map_or(last[column].max(done[block]), |x| number(&x[4 * column..][..4]) as usize);
                ensure!((done[block]..=self.cards * self.cells[block]).contains(&end), "step {k} is malformed");
                for r in std::mem::replace(&mut done[block], end)..end {
                    cells[self.address(block, r)] =
                        if block == X { (*x.get(r).unwrap_or(&F(0)), 1) } else { value(&cells, block, r) };
                }
            }
        }
        for (block, r) in (0..3).flat_map(|b| (done[b]..self.cards * self.cells[b]).map(move |r| (b, r))) {
            ensure!(gates(block, r).all(|x| x == [self.address(X, 0); 2]), "a gate that no step computes is in use");
        }
        (0..outputs).map(|r| value(&cells, 0, r).0).collect()
    }
}
