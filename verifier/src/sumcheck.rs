// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines sumcheck, lanes and at (MACHINE.md, sections 6 and 12).
//! From the proof: mu, unless the line is bare, each round's coefficients and the operands' values. It refuses nothing but malformed lines:
//! it writes the new phi, r, coef and the masks' weights, and a later check tests the equation.

use crate::Machine;
use crate::address::{Address, Affine, BITS};
use crate::contract::{Factor, Kind, Sum};
use crate::expand::with_bits;
use crate::field::{Field, bits_for, eq_table};
use crate::json::Json;
use crate::lazy::{Block, Late, ROOM, Weight};
use crate::memory::{Memory, View};
use crate::parallel::{over_g, parallel};
use crate::tiles::{Tile, Tiling};
use crate::transcript::is_blind;
use std::any::Any;
use std::collections::{HashMap, HashSet};
use std::iter::once;
use std::ops::Range;
use std::sync::OnceLock;

/// A dim's size, and the rounds that bind its bits.
type Dim = (usize, Range<usize>);

pub struct Operand<'a> {
    pub json: &'a Json,
    /// A closed form has that of a secret operand, which nothing reads.
    view: View<'a>,
    /// The summand's dims, card first. Those that the operand doesn't have are of size 1.
    pub dims: Vec<Dim>,
    secret: bool,
    pow: usize,
}

impl Operand<'_> {
    fn has(&self, round: usize) -> bool {
        self.dims.iter().any(|(_, rounds)| rounds.contains(&round))
    }

    /// Operands with equal keys have equal values.
    fn key(&self) -> (&str, i64, &[i64], &[Dim]) {
        if self.json.get("has").is_some() {
            return ("", self.json as *const Json as i64, &[], &[]);
        }
        (self.view.buffer.name, self.view.offset, &self.view.strides, &self.dims)
    }

    /// The weights eq(r) within a tile, and a tile's own.
    fn weights<T: Field>(&self, r: &[T], room: usize) -> (Tiling, Vec<T>, impl Fn(&Tile) -> T + use<T>) {
        let tiling = Tiling::new(&Vec::from_iter(self.dims.iter().map(|dim| dim.0)), &[&self.view], room);
        let split = |(dim, extent): (&Dim, &usize)| r[dim.1.clone()].split_at(bits_for(*extent));
        let halves = self.dims.iter().zip(&tiling.extent).map(split);
        let (low, high): (Vec<_>, Vec<_>) = halves.map(|(low, high)| (eq_table(low), eq_table(high))).unzip();
        let (inside, extent) = (tiling.table(T::ONE, |x, d, i| x * low[d][i]), tiling.extent.clone());
        (tiling, inside, move |tile| (0..high.len()).map(|d| high[d][tile.start[d] / extent[d]]).product())
    }

    /// The value of its multilinear extension.
    fn at<T: Field>(&self, r: &[T]) -> T {
        let (tiling, inside, outside) = self.weights(r, 1024);
        let walker = tiling.walker(&self.view);
        let share = |tile: &Tile| T::dot(&inside, &walker.read(tile, tile.len)) * outside(tile);
        tiling.batches(|tiles| tiles.iter().map(share).sum::<T>()).into_iter().sum()
    }

    /// The same as a weight on its buffer, of which it takes a run.
    fn weight<T: Field>(&self, r: &[T], room: usize) -> Vec<Weight<T>> {
        let one = Operand { view: self.view.clone(), dims: [&[(1, 0..0)], &self.dims[1..]].concat(), ..*self };
        let ((tiling, inside, outside), cards) = (one.weights(r, room), eq_table(&r[self.dims[0].1.clone()]));
        let block = |tile: &Tile| (self.view.first(&tile.start) as usize, tile.len, outside(tile));
        let all = tiling.batches(|tiles| Vec::from_iter(tiles.iter().map(block))).concat();
        let blocks = all.iter().map(|&(start, len, _)| Block { start, end: start + len, at: 0 });
        let scales = all.iter().flat_map(|x| cards.iter().copied().map(x.2.times()));
        Weight::layers(blocks.collect(), scales.collect(), inside.into())
    }
}

struct Summand<'a> {
    operands: Vec<Operand<'a>>,
    linear: bool,
}

impl<'a> Summand<'a> {
    fn new(memory: &'a Memory, json: &'a Json, k: usize) -> Self {
        let (listed, inputs) = (json.only("dims in slopes")["dims"].list(), json["in"].list());
        let kinds = |input: &Json| if input.or("secret", false) { "field int" } else { "field" };
        let viewed = |x: &'a Json| x.get("has").and(inputs.iter().find(|x| x.or("secret", false))).unwrap_or(x);
        let views: Vec<_> = inputs.iter().map(viewed).map(|x| memory.view(x, listed.len(), kinds(x))).collect();
        let has = |view: &View, input: &Json, d: usize| match input.get("has") {
            Some(_) if d == 0 => input.only("has each terms made").or("each", false),
            Some(dims) => dims.list().iter().any(|x| x.size() + 1 == d),
            None => view.depends_on(d),
        };
        assert!(views.iter().all(|view| view.list.is_none()), "an operand has a list");
        let had = |d| views.iter().zip(inputs).any(|(view, input)| has(view, input, d));
        let cards = if had(0) { memory.cards } else { 1 };
        assert!(bits_for(cards) <= k, "there are no rounds for the cards");
        let mut free = k - bits_for(cards);
        let mut dims = vec![(cards, free..k)];
        for dim in listed {
            // A model's program (HIDING.md, section 6) only runs blind.
            let n = dim.only(if is_blind() { "n at bits" } else { "n at" })["n"].size();
            let bits = dim.or("bits", bits_for(n));
            let at = if bits == 0 { free } else { dim["at"].size() };
            assert!(n > 0 && at + bits <= free, "the dims are empty, out of order or share rounds");
            ensure!(n == 1 || had(dims.len()), "no operand has the dim at round {at}");
            dims.push((n, at..at + bits));
            free = at;
        }
        let operand = |(view, input): (View<'a>, &'a Json)| {
            let dims = (0..dims.len()).map(|d| if has(&view, input, d) { dims[d].clone() } else { (1, 0..0) }).collect();
            Operand { json: input, view, dims, secret: input.or("secret", false), pow: input.or("pow", 1) }
        };
        let operands: Vec<_> = views.into_iter().zip(inputs).map(operand).collect();
        assert!(operands.iter().all(|x| x.pow == 1 || x.pow == 2), "pow must be 1 or 2");
        let secrets: usize = operands.iter().filter(|x| x.secret).map(|x| x.pow).sum();
        Summand { operands, linear: secrets == 1 }
    }

    fn secrets(&self) -> impl Iterator<Item = &Operand<'a>> {
        self.operands.iter().filter(|x| x.secret)
    }

    fn lacks(&self, round: usize) -> bool {
        !self.operands.iter().any(|x| x.has(round))
    }

    fn degree(&self, round: usize, last: bool) -> usize {
        let degree = |x: &Operand| if last && x.secret && !self.linear { 2 } else { x.has(round) as usize };
        self.operands.iter().map(|x| degree(x) * x.pow).sum::<usize>() + self.lacks(round) as usize
    }
}

/// What the rounds leave. The target and the weights of summands and sigmas are already divided by eps pi, unless the line is late.
pub struct Ending<T> {
    pub r: Vec<T>,
    /// What the messages add to phi, and what the public operands take away.
    phi: T,
    less: OnceLock<T>,
    /// The masked operands' values and coins.
    masked: Vec<(T, T)>,
    /// The weight of the summands at r, and those of the masks.
    weight: T,
    pub mask_weights: Vec<T>,
    /// In a late line, eps pi.
    factor: Option<T>,
    /// What was sent along with the rounds.
    pub told: Vec<T>,
}

/// An ending, in either field.
pub type Heard = Box<dyn Any + Send + Sync>;

/// So many first rounds may have a higher degree.
const STEEP: usize = 5;

fn round_degrees(line: &Json, k: usize, degree: usize) -> Vec<usize> {
    let mut degrees = vec![degree; k];
    if let Some(steep) = line.get("steep").map(Json::size) {
        ensure!(degree < steep && steep <= 17 && k > STEEP, "the first rounds cannot have degree {steep}");
        degrees[..STEEP].fill(steep);
    }
    degrees[k - 1] = line.or("last", degree);
    degrees
}

pub fn only_operand<'a>(memory: &'a Memory, line: &'a Json) -> Operand<'a> {
    let [summand] = line["summands"].list() else { reject!("one summand was expected") };
    let Ok([x]) = <[_; 1]>::try_from(Summand::new(memory, summand, line["rounds"].size()).operands) else {
        reject!("one operand was expected")
    };
    x
}

/// Its operands are public, and nothing is masked.
fn is_bare(line: &Json) -> bool {
    line.get("maskw").is_none()
}

/// The number of rounds, their usual degree, and the number of masked operands.
pub fn outline(memory: &Memory, op: &str, line: &Json) -> [usize; 3] {
    if op != "sumcheck" {
        let (cards, sides) = (memory.cards, line.or("sides", 1));
        ensure!(!is_bare(line), "lanes have masks");
        ensure!(sides == 1 || sides == 2 && cards > 1, "{cards} cards cannot have {sides} sides");
        return [5 + bits_for(cards / sides), 2, 0];
    }
    let k = line["rounds"].size();
    assert!(k > 0, "a sum-check needs a round");
    let summands: Vec<_> = line["summands"].list().iter().map(|json| Summand::new(memory, json, k)).collect();
    assert!(summands.iter().all(|x| x.secrets().count() > 0), "a summand has no secret operand");
    let bare = is_bare(line);
    assert!(
        !bare || ["masks", "last", "steep", "prime", "fills"].iter().all(|key| line.get(key).is_none()) && !over_g(),
        "a bare sum-check has no such key"
    );
    let degree = |rounds: Range<usize>| {
        rounds.flat_map(|a| summands.iter().map(move |x| x.degree(a, a == k - 1 && !bare))).fold(1, usize::max)
    };
    let (usual, last) = (degree(0..k - line.get("last").is_some() as usize), degree(k - 1..k));
    let told = line.get("degree").is_some();
    ensure!(is_blind() || !told, "this is a prover's program");
    assert!(
        told || line.get("last").is_none_or(|x| x.size() == last && last > usual),
        "the last round has degree {last}"
    );
    [k, line.or("degree", usual), summands.iter().filter(|x| !x.linear).flat_map(Summand::secrets).count()]
}

/// It asks for messages of so many elements, and so many coins after each.
pub fn rounds<T: Field>(
    line: &Json,
    [k, degree, count]: [usize; 3],
    mut exchange: impl FnMut(usize, usize) -> (Vec<T>, Vec<T>),
) -> Ending<T> {
    let (mu, eps) = if is_bare(line) { (vec![T::ZERO], vec![]) } else { exchange(1, 1) };
    // The target is linear in phi, whose share is multiplied by each coin.
    let mut target = mu[0];
    let (degrees, mut r) = (round_degrees(line, k, degree), Vec::new());
    let (along, mut told) = (line.or("along", 0), Vec::new());
    for &degree in &degrees {
        let (mut h, coins) = exchange(degree + along, 1);
        told.extend(h.split_off(degree));
        h.insert(1, target - h[0] - h.iter().copied().sum());
        target = h.iter().rfold(T::ZERO, |value, &coefficient| value * coins[0] + coefficient);
        r.push(coins[0]);
    }
    let (coins, eps) = ([&eps[..], &r[..]].concat(), eps.first().map_or(T::ONE, |&x| x));
    let factor = line.get("prime").map(|_| coins.iter().copied().product::<T>());
    let unit = if factor.is_some() { T::ONE } else { T::over(&coins) };
    let power_sum = |e: usize| r[..if e < degree { k } else { STEEP }].iter().map(|x| x.pow(e as u128)).sum();
    let steep = line.or("steep", degree);
    let power_sums: Vec<T> = once(T::ONE).chain((1..steep).map(power_sum)).collect();
    let mut mask_weights = Vec::new();
    let mut suffixes = vec![unit; k + 1];
    (0..k).rev().for_each(|i| suffixes[i] = suffixes[i + 1] * r[i]);
    for (i, suffix) in suffixes.into_iter().enumerate() {
        mask_weights.extend(power_sums[..if i <= STEEP { steep } else { degree }].iter().map(|&x| suffix * x));
    }
    mask_weights.extend((degree..degrees[k - 1]).map(|e| unit * r[k - 1].pow(e as u128 + 1)));
    let (values, etas) = (count > 0).then(|| exchange(count, count)).unwrap_or_default();
    mask_weights.extend(etas.iter().map(|&eta| eta * (r[k - 1] * r[k - 1] - r[k - 1])));
    let (phi, masked) = (target * unit + T::dot(&etas, &values), values.into_iter().zip(etas).collect());
    Ending { r, phi, less: OnceLock::new(), masked, weight: eps * unit, mask_weights, factor, told }
}

/// The size of the turns for each message in order, given its length.
pub fn fills(line: &Json) -> impl FnMut(usize) -> usize {
    let mut own = line.get("fills").map(|x| x.list().iter());
    move |n| own.as_mut().and_then(Iterator::next).map_or(n, Json::size)
}

impl Machine {
    /// Part 1 needs only the messages, part 2 the public operands, and part 3 follows it with phi. Part 0 is all.
    pub fn conclude<T: Field>(&self, line: &Json, heard: &Heard, part: usize) {
        let end = heard.downcast_ref::<Ending<T>>().unwrap();
        let write = |key, values: &[T]| self.memory.shared(&line[key], values.len()).write(0, values.iter().copied());
        let old = (part % 3 == 0).then(|| T::from(self.memory.shared(&line["phi"], 1).get(0)));
        let values = |x: &[&Operand]| parallel(x.len(), 1, |i| self.value(x[i.start], &end.r));
        let coef = (part % 2 == 0).then(|| end.coefficients(&self.memory, line, values));
        (part < 2).then(|| write("r", &end.r));
        old.map(|old| write("phi", &[end.phi(old)]));
        coef.map(|coef| write("coef", &coef));
        (part < 2 && !is_bare(line)).then(|| write("maskw", &end.mask_weights));
        (part < 2 && !end.told.is_empty()).then(|| write("told", &end.told));
    }

    /// The value of a public operand's multilinear extension.
    fn value<T: Field>(&self, x: &Operand, r: &[T]) -> T {
        if let Some(has) = x.json.get("has") {
            let axes = Vec::from_iter(has.list().iter().map(|d| &x.dims[d.size() + 1]).map(|d| (d.0, &r[d.1.clone()])));
            let cards = eq_table(&r[x.dims[0].1.clone()]);
            #[cfg(feature = "chain")]
            if let Some(factors) = x.json.get("made") {
                return self.memory.made(factors, axes, &cards);
            }
            let terms = x.json["terms"].list();
            return parallel(terms.len(), 1, |i| self.memory.term_at(&terms[i.start], axes.clone(), &cards)).into_iter().sum();
        }
        let (name, sizes) = (x.view.buffer.name, Vec::from_iter(x.dims.iter().map(|dim| dim.0)));
        let late = self.is_late(name);
        if over_g() || !late && sizes.iter().product::<usize>() < self.few(4096) {
            return x.at(r);
        }
        self.check_inputs::<T>(&sizes, std::slice::from_ref(&x.view), |_| late);
        let dims = with_bits(&sizes);
        let along = |strides| Address::plain(Affine { offset: 0, strides });
        // Neighbouring dims share an eq, if the lower fills its bits.
        let (mut had, mut listed) = (vec![], vec![]);
        for (d, (n, rounds)) in x.dims.iter().enumerate().rev().filter(|x| !x.1.1.is_empty()) {
            listed.insert(0, (d, (*n, had.len()..had.len() + rounds.len())));
            had.extend(&r[rounds.clone()]);
        }
        let eq = |run: &[(usize, Dim)]| {
            let (mut strides, rounds) = (vec![0; dims.len()], run[run.len() - 1].1.1.start..run[0].1.1.end);
            for &(d, (_, ref own)) in run {
                let range = if d == 0 { 0..own.len() } else { d + BITS - 1..d + BITS };
                range.zip(own.start - rounds.start..).for_each(|(e, bit)| strides[e] = 1 << bit);
            }
            Factor { kind: Kind::Eq(&had[rounds]), address: along(strides) }
        };
        let runs = listed.chunk_by(|a, b| a.0 > 0 && b.1.0 == 1 << b.1.1.len());
        let factors = once(self.factor(&x.view, &dims, late, false)).chain(runs.map(eq)).collect();
        let (mut sum, mut sums) = (Sum { out: along(vec![0; dims.len()]), dims, factors, scale: T::ONE }, vec![]);
        if !late || x.view.strides[0] != 0 || !x.view.is_dense(&sizes) || self.has_eq(name) {
            self.expand(sum, true, &mut sums).unwrap();
            return self.total(sums);
        }
        let (terms, weights) = (Vec::from_iter(self.met(&sum, 0, name)), [OnceLock::new(), OnceLock::new()]);
        sum.tidy();
        // To weigh a term costs as much as to lay it out, and small operands come in thousands.
        let (buffer, plain) = (x.view.buffer, |late: &Late| ["sum", "copy", "zero"].contains(&late.line.op));
        let all = buffer.copies * buffer.n;
        if all >> 28 == 0 && 64 * sizes.iter().product::<usize>() <= all && self.terms[name].iter().all(plain) {
            if terms.iter().all(|late| self.expand_by(&sum, 0, late, &mut sums).is_some()) {
                return self.total(sums);
            }
            self.lay::<T>(buffer);
            return x.at(r);
        }
        let share = |late: &Late| {
            let (_s, mut sums) = (crate::bill::enter(late.line.number), vec![]);
            if self.expand_by(&sum, 0, late, &mut sums).is_some() {
                return self.total(sums);
            }
            let weight = |k: usize| weights[k].get_or_init(|| x.weight(r, [ROOM, 16 * ROOM][k]));
            self.weigh_term(late, weight((late.line.op == "transpose") as usize), weight(1))
        };
        parallel(terms.len(), 1, |i| share(terms[i.start])).into_iter().sum()
    }

    pub fn at<T: Field>(&self, line: &Json) {
        let r = Vec::from_iter(self.memory.shared(&line["r"], line["rounds"].size()).read().into_iter().map(T::from));
        self.memory.shared(&line["out"], 1).set(0, self.value(&only_operand(&self.memory, line), &r));
    }

    pub fn sumcheck<T: Field>(&mut self, op: &str, line: &Json) -> Heard {
        let (outline, transcript) = (outline(&self.memory, op, line), &mut self.transcript);
        let mut fill = fills(line);
        let exchange = |n, coins| (transcript.turns(n, fill(n), line["work"].size()), transcript.coins(coins));
        Box::new(rounds::<T>(line, outline, exchange))
    }
}

impl<T: Field> Ending<T> {
    /// Only after the coefficients.
    pub fn phi(&self, old: T) -> T {
        old * self.factor.unwrap_or(T::ONE) + self.phi - *self.less.get().unwrap()
    }

    pub fn coefficients<'a>(
        &self,
        memory: &'a Memory,
        line: &'a Json,
        values: impl FnOnce(&[&Operand<'a>]) -> Vec<T>,
    ) -> Vec<T> {
        let (r, k, mut coef, mut less, mut masked) = (&self.r, self.r.len(), Vec::new(), T::ZERO, self.masked.iter());
        let Some(summands) = line.get("summands") else {
            _ = self.less.set(less);
            return vec![self.weight];
        };
        let summands: Vec<_> = summands.list().iter().map(|json| Summand::new(memory, json, k)).collect();
        let (all, mut seen) = (summands.iter().flat_map(|summand| &summand.operands), HashSet::new());
        let public = Vec::from_iter(all.filter(|x| !x.secret && seen.insert(x.key())));
        let known = HashMap::<_, _>::from_iter(public.iter().map(|x| x.key()).zip(values(&public)));
        for summand in &summands {
            let mut c = self.weight * (0..k).filter(|&a| summand.lacks(a)).map(|a| r[a]).product();
            for x in summand.operands.iter().filter(|x| !x.secret) {
                c = c * known[&x.key()].pow(x.pow as u128);
            }
            if summand.linear {
                coef.push(c);
                continue;
            }
            for (x, &(value, eta)) in summand.secrets().zip(&mut masked) {
                c = c * value.pow(x.pow as u128);
                coef.push(eta);
            }
            less = less + c;
        }
        _ = self.less.set(less);
        coef.extend(self.factor);
        coef
    }
}
