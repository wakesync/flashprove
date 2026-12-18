// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines const, zero, sum, copy, index, eq, bitweights, powers and spread (MACHINE.md, section 3), and check (section 4).
//! They read buffers alone. check refuses an entry other than 0.

use crate::field::{ColumnSums, F, Field, bits_for, eq_table, transform};
use crate::json::Json;
use crate::memory::{Memory, Run, View};
use crate::parallel::{GRAIN, parallel};
use crate::product::Product;
use crate::tiles::{Tile, Tiling};
use crate::transcript::is_blind;
use std::iter::{once, successors};
use std::sync::Mutex;

/// Adds values to entries that other threads may be adding to as well.
fn add_shared<T: Field>(run: Run, entries: &[usize], values: Vec<T>) {
    merge_shared(run, entries, values, T::add)
}

pub fn merge_shared<T: Field>(run: Run, entries: &[usize], values: Vec<T>, merge: impl Fn(T, T) -> T) {
    static LOCKS: [Mutex<()>; 4093] = [const { Mutex::new(()) }; 4093];
    let mut values = values.into_iter();
    for neighbours in entries.chunk_by(|a, b| a / 64 == b / 64) {
        let _held = LOCKS[neighbours[0] / 64 % LOCKS.len()].lock();
        for equal in neighbours.chunk_by(|a, b| a == b) {
            run.set(equal[0], values.by_ref().take(equal.len()).fold(run.get(equal[0]).into(), &merge));
        }
    }
}

fn plus<T: Field>(mut a: Vec<T>, b: Vec<T>) -> Vec<T> {
    assert_eq!(a.len(), b.len());
    a.iter_mut().zip(b).for_each(|(x, y)| *x = *x + y);
    a
}

/// Divides numbers of 32 bits. (x + 1) / by is met from below, and more closely than 1 / by.
fn divider(by: u64) -> impl Fn(u32) -> u32 + Copy {
    let reciprocal = u64::MAX / by;
    move |x| (((x as u128 + 1) * reciprocal as u128) >> 64) as u32
}

/// Writes through a view. An entry that it names twice must get the same value twice.
fn assign(dims: &[usize], tiling: &Tiling, out: &View, values: impl Fn(&Tile) -> Vec<F> + Sync) {
    let target = tiling.walker(out);
    tiling.for_each(|tile| target.write(tile, values(tile)));
    if !out.is_one_to_one(dims) {
        tiling.for_each(|tile| ensure!(target.read(tile, tile.len) == values(tile), "an entry gets two values"));
    }
}

/// The products of the inputs and a scale, tile by tile.
pub fn products<'a, T: Field>(
    tiling: &Tiling,
    inputs: Vec<&'a View>,
    scale: T,
) -> impl Fn(&Tile) -> Vec<T> + use<'a, T> {
    let (scalars, vectors): (Vec<_>, Vec<_>) = inputs.into_iter().map(|x| tiling.walker(x)).partition(|x| x.constant);
    move |tile: &Tile| {
        let scale = scalars.iter().fold(scale, |x, scalar| x * scalar.read(tile, 1)[0].into());
        let mut values = vec![scale; tile.len];
        for (k, vector) in vectors.iter().enumerate() {
            if k == 0 && scale == T::ONE {
                vector.zip(tile, &mut values, |x, run, i| *x = run.get(i).into());
            } else {
                vector.zip(
                    tile,
                    &mut values,
                    #[inline(always)]
                    |x, run, i| *x = *x * run.get(i).into(),
                );
            }
        }
        values
    }
}

impl Memory {
    /// The dims, card first.
    pub fn dims(&self, line: &Json, views: &[&View]) -> Vec<usize> {
        let cards = if views.iter().any(|view| view.depends_on(0)) { self.cards } else { 1 };
        once(cards).chain(line["dims"].list().iter().map(Json::size)).collect()
    }

    /// The dims and their tiling. Refuses an output that overlaps what is read.
    pub fn prepare(&self, line: &Json, out: &View, inputs: &[View]) -> (Vec<usize>, Tiling) {
        let views: Vec<&View> = once(out).chain(inputs).collect();
        let dims = self.dims(line, &views);
        let with_lists = views.iter().flat_map(|&view| successors(Some(view), |view| Some(&view.list.as_ref()?.0)));
        for view in with_lists.skip(1).filter(|view| view.buffer.name == out.buffer.name) {
            let written = out.buffer.blank();
            out.visit(&dims, |card, i| written.on(card).set(i, F(0)));
            view.visit(&dims, |card, i| ensure!(written.on(card).peek(i).is_none(), "the output overlaps an input"));
        }
        if !line.or("add", false)
            && out.is_one_to_one(&dims)
            && !views[1..].iter().any(|x| x.buffer.name == out.buffer.name)
        {
            out.buffer.expect(dims[out.buffer.each as usize..].iter().product());
        }
        out.buffer.on(0); // Allocates it while all cores are free.
        let tiling = Tiling::new(&dims, &views, 1024);
        (dims, tiling)
    }

    /// An input at a spot. It may depend on the card only if the output does.
    pub fn source(&self, line: &Json, key: &str, kind: &str, card: usize, n: usize) -> Run<'_> {
        let spot = self.spot(&line[key], kind);
        ensure!(
            self.spot(&line["out"], "field").depends_on(0) || !spot.depends_on(0),
            "only {key} depends on the card"
        );
        spot.run(card, n)
    }

    pub fn constant<T: Field>(&self, line: &Json) {
        let (out, data) = (self.buffer(&line["out"], "field list"), line["data"].list());
        ensure!(data.len() == out.n, "the data must fill {}", out.name);
        let entry = |x: &Json| if out.kind == "list" { F(x.to::<u32>().into()) } else { x.element::<T>().into() };
        out.shared().write(0, data.iter().map(entry));
    }

    pub fn zero(&self, line: &Json) {
        self.buffer(&line["out"], "field list bits ext").zero();
    }

    pub fn sum<T: Field>(&self, line: &Json) {
        let view = |json| self.view(json, line["dims"].list().len(), "field");
        let (out, inputs) = (view(&line["out"]), Vec::from_iter(line["in"].list().iter().map(view)));
        let (scale, add) = (line.get("scale").map_or(T::ONE, Json::element), line.or("add", false));
        let (dims, tiling) = self.prepare(line, &out, &inputs);
        if let Some(product) = Product::find(&dims, &out, &inputs) {
            return product.run(&out, &inputs, scale, add);
        }
        let products = products(&tiling, inputs.iter().collect(), scale);
        let target = tiling.walker(&out);
        if out.is_one_to_one(&dims) {
            let store = move |x: &mut T, run: Run, i| run.set(i, if add { *x + run.get(i).into() } else { *x });
            return tiling.for_each(|tile| target.zip(tile, &mut products(tile), store));
        }
        if !add {
            out.visit(&dims, |card, i| out.buffer.on(card).set(i, F(0)));
        }
        if out.list.is_some() && 4 * out.buffer.n < dims.iter().product() {
            let same_run = |a: &Tile, b: &Tile| a.start[0] == b.start[0] || !out.buffer.each;
            return tiling.eighths(|tiles| {
                for tiles in tiles.chunk_by(same_run) {
                    let mut sums = vec![None; out.buffer.n];
                    for (i, x) in tiles.iter().flat_map(|tile| target.entries(tile).into_iter().zip(products(tile))) {
                        sums[i] = Some(x + sums[i].unwrap_or(T::ZERO));
                    }
                    let (entries, values): (Vec<_>, _) = (0..).zip(sums).filter_map(|(i, x)| Some((i, x?))).unzip();
                    add_shared(out.buffer.on(tiles[0].start[0]), &entries, values);
                }
            });
        }
        let same_entries = |a: &Tile, b: &Tile| {
            a.len == b.len && (0..dims.len()).all(|d| a.start[d] == b.start[d] || !out.depends_on(d))
        };
        tiling.batches(|tiles| {
            for group in tiles.chunk_by(same_entries) {
                let values = group.iter().map(&products).reduce(plus).unwrap();
                add_shared(out.buffer.on(group[0].start[0]), &target.entries(&group[0]), values);
            }
        });
    }

    pub fn copy(&self, line: &Json) {
        let out = self.view(&line["out"], line["dims"].list().len(), "field list");
        let input = [self.view(&line["in"], line["dims"].list().len(), out.buffer.kind)];
        let (dims, tiling) = self.prepare(line, &out, &input);
        let source = tiling.walker(&input[0]);
        assign(&dims, &tiling, &out, |tile| source.read(tile, tile.len));
    }

    pub fn index(&self, line: &Json) {
        let (rank, terms) = (line["dims"].list().len(), line.get("in").map_or(&[][..], Json::list));
        let out = self.view(&line["out"], rank, "list");
        let inputs: Vec<_> =
            terms.iter().map(|x| self.view(&x.only("view div mod mul")["view"], rank, "list")).collect();
        let (dims, tiling) = self.prepare(line, &out, &inputs);
        // The affine part is the entry number of a view that is never read.
        let strides = line.get("s").map_or(vec![0; rank], |s| s.list().iter().map(Json::to).collect());
        ensure!(strides.len() == rank, "s needs one stride for each dim");
        let affine =
            View { buffer: out.buffer, offset: line.or("o", 0), strides: [vec![0], strides].concat(), list: None };
        let (affine, sources) = (tiling.walker(&affine), Vec::from_iter(inputs.iter().map(|x| tiling.walker(x))));
        assign(&dims, &tiling, &out, |tile| {
            let mut sums: Vec<i64> = affine.entries(tile).into_iter().map(|x| x as i64).collect();
            for (term, source) in terms.iter().zip(&sources) {
                let (div, modulus, mul) = (term.or("div", 1u64), term.or("mod", 0u64), term.or("mul", 1i64));
                let (over_div, over_modulus) = (divider(div), divider(modulus.max(1)));
                source.zip(tile, &mut sums, move |sum, run, i| {
                    let quotient = over_div(run.get(i).0 as u32);
                    *sum += mul * (quotient as i64 - over_modulus(quotient) as i64 * modulus as i64);
                });
            }
            ensure!(sums.iter().all(|x| x >> 32 == 0), "an index does not fit a list");
            sums.into_iter().map(|x| F(x as u128)).collect()
        });
    }

    pub fn eq<T: Field>(&self, line: &Json) {
        let n = line["n"].size();
        let half = bits_for(n) / 2;
        self.spot(&line["r"], "field").buffer.on(0);
        self.spot(&line["out"], "field").buffer.expect(n);
        for (card, out) in self.runs(&line["out"], n).into_iter().enumerate() {
            let r = Vec::from_iter(self.source(line, "r", "field", card, bits_for(n)).read().into_iter().map(T::from));
            let (low, high) = (eq_table(&r[..half]), eq_table(&r[half..]));
            out.fill(1, |range| range.map(|i| low[i & (low.len() - 1)] * high[i >> half]));
        }
    }

    pub fn bit_weights(&self, line: &Json) {
        let n = line["n"].size();
        self.spot(&line["w"], "field").buffer.on(0);
        self.spot(&line["out"], "field").buffer.expect(n);
        let (outs, bits) = (self.runs(&line["out"], n), self.spot(&line["bits"], "bits"));
        ensure!(self.spot(&line["out"], "field").depends_on(0) || !bits.depends_on(0), "only bits depends on the card");
        ensure!(bits.offset % 32 == 0 && bits.strides[0] % 32 == 0, "bits must start at a multiple of 32");
        let apart = self.spot(&line["w"], "field").depends_on(0) || line["w"]["b"] == line["out"]["b"];
        let (groups, pieces) = (n.div_ceil(32), n.div_ceil(1024).max(1));
        for (first, outs) in outs.chunks(if apart { 1 } else { self.cards }).enumerate() {
            let sums = ColumnSums::new(&self.source(line, "w", "field", first, 128).read());
            parallel(outs.len() * pieces, 1, |i| {
                let (out, card, piece) = (outs[i.start / pieces], first + i.start / pieces, i.start % pieces);
                let start = usize::try_from(bits.first(&[card]) / 32).unwrap();
                let take = |group, cells: &_| {
                    let at = 32 * (group - start);
                    sums.of(cells, |j, x| {
                        if at + j < out.len() {
                            out.set(at + j, x)
                        }
                    });
                };
                unsafe { bits.buffer.groups(card, start + 32 * piece..start + groups.min(32 * piece + 32), take) }
            });
        }
    }

    /// With positions, the m entries i, i + stride, i + 2 stride, ... are one small transform of the terms w x^i.
    pub fn powers(&self, line: &Json) {
        let (len, t, add) = (line["len"].size(), line["t"].size(), line.or("add", false));
        let woven = line.or("woven", false);
        let outs = if woven { self.own_runs(&line["out"], len) } else { self.runs(&line["out"], len) };
        for (card, out) in outs.into_iter().enumerate() {
            // Entry i has the exponent step * i + offset.
            let (step, offset) = if woven { (self.cards, card) } else { (1, 0) };
            let read = |key, kind| self.source(line, key, kind, card, t).read().into_iter();
            let (m, stride, points): (_, _, Vec<(usize, F)>) = match (line.get("x"), line.get("pos")) {
                (Some(_), None) => (1, len.max(1), read("x", "field").map(|x| (0, x)).collect()),
                (None, Some(_)) => {
                    let n = line["n"].size();
                    let m = (n / step).min(t.next_power_of_two());
                    let positions = read("pos", "list").map(|position| position.0 as usize);
                    (m, n / step / m, positions.map(|position| (position / (n / m), F::point(position, n))).collect())
                }
                _ => reject!("either x or pos is needed"),
            };
            let w = Vec::from_iter(read("w", "field").zip(&points).map(|(w, point)| w * point.1.pow(offset as u128)));
            let points = Vec::from_iter(points.iter().map(|&(bucket, x)| (bucket, x.pow(step as u128))));
            let root = F::point(m / 2, m);
            let roots = Vec::from_iter(successors(Some(F(1)), |&x| Some(x * root)).take(m / 2).map(F::times));
            let steps = Vec::from_iter(points.iter().map(|&(bucket, x)| (bucket, x.times())));
            parallel(len.min(stride), GRAIN.div_ceil(t + 1), |range| {
                let mut terms: Vec<F> =
                    points.iter().zip(&w).map(|(point, &w)| w * point.1.pow(range.start as u128)).collect();
                let mut values = vec![F(0); range.len() * m];
                for sums in values.chunks_mut(m) {
                    for (term, &(bucket, step)) in terms.iter_mut().zip(&steps) {
                        (sums[bucket], *term) = (sums[bucket] + *term, step(*term));
                    }
                    transform(sums, &roots, len.div_ceil(stride));
                }
                for (j, first) in (range.start..len).step_by(stride).enumerate() {
                    for (i, &x) in (first..len).zip(values[j % m..].iter().step_by(m)) {
                        out.set(i, if add { out.get(i) + x } else { x });
                    }
                }
            });
        }
    }

    pub fn spread<T: Field>(&self, line: &Json) {
        let n = line["n"].size();
        let inputs = self.own_runs(&line["in"], self.cards * n);
        for (card, out) in self.own_runs(&line["out"], n).into_iter().enumerate() {
            out.fill(1, |range| range.map(|i| inputs.iter().map(|input| T::from(input.get(card * n + i))).sum::<T>()));
        }
    }

    pub fn check(&self, line: &Json) {
        all_zero(&self.runs(&line["in"], line["n"].size()), line)
    }
}

pub fn all_zero(runs: &[Run], line: &Json) {
    if is_blind() {
        let values = Vec::from_iter(runs.iter().flat_map(|run| run.read()).map(|x| x.0));
        return println!("check {values:?}{}", line.or("shows", String::new()));
    }
    for (card, run) in runs.iter().enumerate() {
        (0..run.len()).for_each(|i| ensure!(run.get(i) == F(0), "the check fails at entry {i} on card {card}"));
    }
}
