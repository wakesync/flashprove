// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines over G, and those between the fields (LONG.md, section 1).

use crate::arithmetic::merge_shared;
use crate::closed::Axes;
use crate::field::{F, Field, eq_table};
use crate::g127::G;
use crate::hash::number;
use crate::json::{Json, is_among};
use crate::memory::{Memory, View};
use crate::parallel::{over_g, parallel, with_g};
use crate::residue::divide;
use crate::{Line, Machine};
use std::array::from_fn;

/// All powers advance a bit at a time, so that their products overlap in the processor.
fn raise_apart(bases: &[F], exponents: &[F], bits: u32) -> Vec<G> {
    let mut powers = vec![G::ONE; bases.len()];
    for bit in (0..bits).rev() {
        for ((x, &base), exponent) in powers.iter_mut().zip(bases).zip(exponents) {
            *x = x.square() * [G::ONE, base.into()][(exponent.0 >> bit & 1) as usize];
        }
    }
    powers
}

/// Powers of one base, a digit of the exponents at a time.
fn raise_one(mut base: G, exponents: &[F], bits: u32, width: u32) -> Vec<G> {
    let (mut powers, mut table) = (vec![G::ONE; exponents.len()], vec![G::ONE; 1 << width]);
    for shift in (0..bits).step_by(width as usize) {
        for i in 1..table.len() {
            table[i] = if i % 2 == 0 { table[i / 2].square() } else { table[i - 1] * base };
        }
        base = table[table.len() / 2].square();
        for (x, exponent) in powers.iter_mut().zip(exponents) {
            *x = *x * table[(exponent.0 >> shift) as usize & (table.len() - 1)];
        }
    }
    powers
}

fn raise(bases: &[F], exponents: &[F]) -> Vec<G> {
    let bits = |exponents: &[F]| 128 - exponents.iter().fold(0, |any, x| any | x.0).leading_zeros();
    if bases.chunk_by(F::eq).count() * 8 > bases.len() {
        return raise_apart(bases, exponents, bits(exponents));
    }
    let (mut powers, mut rest) = (Vec::with_capacity(bases.len()), exponents);
    for run in bases.chunk_by(F::eq) {
        let own = rest.split_off(..run.len()).unwrap();
        let width = (1..9).min_by_key(|&width| bits(own).div_ceil(width) as usize * ((1 << width) + own.len()));
        powers.extend(raise_one(run[0].into(), own, bits(own), width.unwrap()));
    }
    powers
}

/// Four squares of 32 x 32 bits, side by side.
fn transpose_squares(mut rows: [u128; 32]) -> [u128; 32] {
    for s in [16, 8, 4, 2, 1] {
        let mask = u128::MAX / ((1 << s) + 1);
        for k in (0..32).filter(|k| k & s == 0) {
            let change = (rows[k] >> s ^ rows[k + s]) & mask;
            (rows[k], rows[k + s]) = (rows[k] ^ change << s, rows[k + s] ^ change);
        }
    }
    rows
}

impl Memory {
    pub fn is_over_g(&self, line: &Line) -> bool {
        let spot = ["out", "phi", "in"].iter().find_map(|key| line.json.get(key));
        let ops = "const zero sum copy eq spread coins send check sumcheck";
        let kind = |spot: &Json| self.buffers.get(spot.get_or_self("b").text()).map(|buffer| buffer.kind);
        is_among(line.op, ops) && line.json.get("prime").is_none() && spot.and_then(kind) == Some("g127")
    }

    pub fn power(&self, line: &Json) {
        let view = |key, kind| self.view(&line[key], line["dims"].list().len(), kind);
        let (out, inputs) = (view("out", "g127"), [view("base", "g127"), view("in", "field")]);
        let shared = !out.depends_on(0) && inputs.iter().all(|input| !input.depends_on(0));
        ensure!(out.buffer.each || shared, "a view depends on the card, but out is shared");
        let (dims, tiling) = self.prepare(line, &out, &inputs);
        let [target, bases, exponents] = [&out, &inputs[0], &inputs[1]].map(|view| tiling.walker(view));
        out.visit(&dims, |card, i| out.buffer.on(card).set(i, G::ONE));
        tiling.for_each(|tile| {
            let powers = raise(&bases.read(tile, tile.len), &exponents.read(tile, tile.len));
            merge_shared(out.buffer.on(tile.start[0]), &target.entries(tile), powers, |x, y| x * y);
        });
    }

    /// The value of an operand that is a product, entry by entry, of views and powers.
    pub fn made<T: Field>(&self, factors: &Json, axes: Axes<T>, cards: &[T]) -> T {
        assert!(over_g() && axes.len() == 3, "only operands in G are made");
        let (powers, views): (Vec<_>, Vec<_>) = factors.list().iter().partition(|x| x.get("base").is_some());
        let (along, fixed): (Vec<_>, Vec<_>) = views.iter().map(|x| self.view(x, 3, "g127")).partition(|x| x.depends_on(3));
        let (late, early): (Vec<_>, Vec<_>) = along.iter().partition(|x| x.depends_on(0) || x.depends_on(2));
        let power = |x: &&Json| [("base", "g127"), ("in", "field")].map(|(key, kind)| self.view(&x[key], 3, kind));
        let powers = with_g(false, || Vec::from_iter(powers.iter().map(power)));
        let ([on_rows, on_runs, on_last], n) = ([0, 1, 2].map(|d| eq_table(axes[d].1)), axes[2].0);
        let times = |x: Vec<F>, y: Vec<F>| Vec::from_iter(x.into_iter().zip(y).map(|(x, y)| (G::from(x) * y.into()).into()));
        let row = |m: usize| {
            let runs = Vec::from_iter((0..axes[1].0).flat_map(|j| (0..cards.len()).map(move |card| [card, m, j])));
            let all = |x: &View| Vec::from_iter(runs.iter().map(|at| x.along(at, n))).concat();
            let raised = Vec::from_iter(powers.iter().map(|[base, by]| raise(&all(base), &all(by))));
            let w = early.iter().map(|x| x.along(&runs[0], n)).fold(on_last.iter().map(|&x| x.into()).collect(), times);
            let w = Vec::from_iter(w.into_iter().map(T::from));
            let run = |(i, at): (usize, &[usize; 3])| {
                let raised = raised.iter().map(|x| x[i * n..][..n].iter().map(|&x| x.into()).collect());
                let late = late.iter().map(|x| x.along(at, n)).chain(raised).reduce(times).unwrap_or_else(|| vec![F(1); n]);
                fixed.iter().fold(T::dot(&w, &late) * cards[at[0]] * on_runs[at[2]], |x, y| x * y.along(at, 1)[0].into())
            };
            runs.iter().enumerate().map(run).sum()
        };
        T::dot(&parallel(axes[0].0, 1, |m| row(m.start)), &on_rows)
    }

    pub fn to_bits(&self, line: &Json) {
        let (out, n) = (self.buffer(&line["out"], "bits list"), line["n"].size());
        let input = self.spot(&line["in"], "field g127");
        ensure!(out.kind == "bits" && n <= out.n, "{} has too few columns of bits", out.name);
        ensure!(!out.is_held(), "{} is tossed twice", out.name);
        out.expect(out.n);
        ensure!(out.each || !input.depends_on(0), "only in depends on the card");
        for card in 0..out.copies {
            let elements = input.run(card, n);
            let group = |g: usize| {
                let rows = transpose_squares(from_fn(|j| if 32 * g + j < n { elements.get(32 * g + j).0 } else { 0 }));
                let word = |k: usize| (rows[k % 32] >> (k / 32 * 32)) as u32 as u128;
                from_fn::<_, 32, _>(|i| F((0..4).fold(0, |x, h| x | word(4 * i + h) << (32 * h))))
            };
            parallel(out.n / 32, 64, |groups| {
                groups.for_each(|g| out.on(card).write(32 * g, group(g)))
            });
        }
    }
}

impl Machine {
    pub fn rank(&mut self, line: &Json) {
        let out = self.memory.buffer(&line["out"], "list").shared();
        let numbers =
            self.transcript.strings(line["first"].size(), out.len().div_ceil(4)).items(0..out.len(), 8, number);
        let mut pairs = Vec::from_iter(numbers.into_iter().zip(0..));
        pairs.sort_unstable();
        (0..).zip(pairs).for_each(|(rank, (_, i))| out.set(i, F(rank)));
    }

    pub fn exponents(&mut self, line: &Json) {
        let n = line["n"].size();
        let halves = self.transcript.strings(line["first"].size(), n).items(0..2 * n, 16, number);
        let t = halves.as_chunks().0.iter().map(|&halves| 1 + divide(halves, (1 << 127) - 2).1);
        self.memory.shared(&line["out"], 2 * n).write(0, t.flat_map(|t| [F(t as u64 as u128), F(t >> 64)]));
    }

    /// While such a line runs, the kind "field" means g127. None is put off.
    pub fn execute_over_g(&mut self, line @ Line { op, json, .. }: &'static Line) {
        match *op {
            "const" => self.memory.constant::<G>(json.only("out data")),
            "sum" => self.memory.sum::<G>(json.only("dims out in scale add sparse")),
            "eq" => self.memory.eq::<G>(json.only("out n r")),
            "spread" => self.memory.spread::<G>(json.only("out in n")),
            "coins" => self.coins::<G>(json.only("out first")),
            "send" => self.send::<G>(json.only("in n")),
            _ => self.compute(line),
        }
    }
}

#[test]
fn all_ways_give_the_same_powers() {
    let coins: Vec<G> = crate::hash::Strings { seed: [1; 32], first: 0, tag: crate::hash::Tag::String }.coins(0..600);
    for (run, shift) in [(1, 0), (20, 0), (300, 100), (300, 127)] {
        let bases = Vec::from_iter((0..600).map(|i| if i / run == 1 { F(0) } else { coins[i / run].into() }));
        let exponents = Vec::from_iter(coins.iter().map(|x| F((x.0 << 1 | 1) >> shift)));
        let plain = bases.iter().zip(&exponents).map(|(&x, e)| G::from(x).pow(e.0));
        assert_eq!(raise(&bases, &exponents), Vec::from_iter(plain));
    }
}
