// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines prime and spell, and all late lines, which work modulo the drawn prime (MACHINE.md, section 14).
//! The prime comes from coins alone. Checks: spelled numbers are defined and small enough.

use crate::arithmetic::all_zero;
use crate::field::{F, Field};
use crate::hash::{Tag, hash, hex, number};
use crate::json::Json;
use crate::memory::{Buffer, Memory, Run};
use crate::parallel::{GRAIN, parallel};
use crate::residue::{R, divide, work_modulo};
use crate::{Line, Machine, read_file};
use std::array::from_fn;
use std::iter::successors;
use std::ops::{Add, Range};
use std::sync::Arc;

const CANDIDATES: usize = 16384;
const BASES: usize = 208;
const POWERS: usize = 4096;
const LEAST: u128 = (1 << 125) + 1;

/// The strong test.
fn passes(c: u128, mut bases: impl Iterator<Item = u128>) -> bool {
    work_modulo(c);
    let s = (c - 1).trailing_zeros() as usize;
    bases.all(|base| {
        let x = R::from(F(base)).pow((c - 1) >> s);
        x == R::ONE || successors(Some(x), |&x| Some(x * x)).take(s).any(|x| x + R::ONE == R::ZERO)
    })
}

/// For each x, the sum of w[j] x digit j of x, which has N >= 4 digits, and a constant. No sum comes near 2^128.
fn spell<T: Field, const N: usize>(w: [T; N], constant: T, x: impl Iterator<Item = u128>, set: impl Fn(usize, T)) {
    let halves = |w: T| [w.into().0 as u64, (w.into().0 >> 64) as u64];
    let (w, constant) = (w.map(halves), halves(constant));
    for (i, x) in x.enumerate() {
        let [mut low, mut high] = constant.map(u128::from);
        for (j, [a, b]) in w.into_iter().enumerate() {
            let digit = (x >> (128 / N * j)) % (1 << (128 / N));
            (low, high) = (low.wrapping_add(digit * a as u128), high.wrapping_add(digit * b as u128));
        }
        let high = high.wrapping_add(low >> 64);
        set(i, T::from_words(high << 64 | low as u64 as u128, (high >> 64) as u64));
    }
}

#[cfg(not(target_feature = "avx2"))]
use spell as spell_bytes;

/// Here each w has eight signed digits of 16 bits, the even ones first. A sum over one digit is under 2^27 in size.
#[cfg(target_feature = "avx2")]
fn spell_bytes<T: Field>(w: [T; 16], constant: T, mut x: impl Iterator<Item = u128>, set: impl Fn(usize, T)) {
    use std::arch::x86_64::*;
    use std::{iter::zip, mem::transmute};
    let (ones, digit) = (u128::MAX / 0xffff, |x: T, l: usize| (x.into().0 >> (l % 4 * 32 + l / 4 * 16)) as u16);
    let [half, lift] = [15, 27].map(|bits| T::from_halves(ones << bits, ones >> (128 - bits)));
    let w: [[u16; 16]; 8] = from_fn(|j| from_fn(|i| digit(w[2 * j + i % 2] + half, i / 2) ^ 1 << 15));
    let start: [u32; 8] = from_fn(|l| (1 << 27) + digit(constant - lift, l) as u32);
    // Short passes keep the processor busier than one long chain.
    let (mut some, mut sums) = ([0; 64], [[0u128; 2]; 64]);
    for at in (0..).step_by(64) {
        let n = zip(&mut some, &mut x).map(|(y, x)| *y = x).count();
        for (sum, x) in zip(&mut sums, &some[..n]) {
            // SAFETY: the processor has these instructions, the types are plain bits, and a u128 is aligned to 16.
            unsafe {
                let (x, w) = (_mm256_broadcastsi128_si256(*(x as *const u128).cast()), transmute::<_, [__m256i; 8]>(w));
                let pair = |j| _mm256_shuffle_epi8(x, _mm256_set1_epi32(0x8001_8000u32 as i32 + 0x2_0002 * j as i32));
                let (term, add) = (|j: usize| _mm256_madd_epi16(pair(j), w[j]), |a, b| _mm256_add_epi32(a, b));
                let four = |j| add(add(term(j), term(j + 1)), add(term(j + 2), term(j + 3)));
                *sum = transmute(add(add(four(0), four(4)), transmute(start)));
            }
        }
        for (i, &[even, odd]) in zip(at.., &sums[..n]) {
            let (low, carry) = even.overflowing_add(odd << 16);
            set(i, T::from_words(low, (odd >> 112) as u64 + carry as u64));
        }
        if n < 64 {
            break;
        }
    }
}

impl Memory {
    pub fn spell<T: Field>(&self, line: &Json) {
        let (n, width) = (line["n"].size(), line["width"].size());
        ensure!([8, 16, 32, 64].contains(&width), "digits cannot have {width} bits");
        // A signed digit is that of a larger number, less half the base.
        let (count, half) = (128 / width, (line.or("signed", false) as u128) << (width - 1));
        let offset: u128 = (0..count).map(|j| half << (width * j)).sum();
        let may_overlap = ["in", "w"].iter().any(|key| line[key]["b"] == line["out"]["b"]);
        if !may_overlap {
            self.spot(&line["out"], "field").buffer.expect(n);
        }
        let outs = self.runs(&line["out"], n);
        let on_card = |card: usize| {
            let w = Vec::from_iter(self.source(line, "w", "field", card, count).read().into_iter().map(T::from));
            let less = T::ZERO - w.iter().copied().sum::<T>() * F(half).into();
            let from = |bit: usize| w[bit / width] * F(1 << (bit % width)).into();
            let input = unsafe { self.source(line, "in", "field", card, n).bytes() };
            let copy = may_overlap.then(|| input.to_vec());
            let input = copy.as_deref().unwrap_or(input);
            parallel(n, GRAIN, |range| {
                let (out, at) = (outs[card], range.start);
                let x = input[range].iter().map(|&x| {
                    ensure!(x[15] >> 6 == 0, "a number is undefined, or too large to be spelled");
                    u128::from_le_bytes(x).wrapping_add(offset)
                });
                match width {
                    8 | 16 => spell_bytes(from_fn::<_, 16, _>(|j| from(8 * j)), less, x, |i, x| out.set(at + i, x)),
                    _ => spell(from_fn::<_, 4, _>(|j| from(32 * j)), less, x, |i, x| out.set(at + i, x)),
                }
            });
        };
        parallel(outs.len(), if may_overlap || 4 * n < GRAIN { 8 } else { 1 }, |cards| cards.for_each(on_card));
    }
}

/// The numbers of the latest routine, the file's bytes for the others, and the messages and coins of this prime's sum-checks.
#[derive(Clone, Default)]
pub struct Routines {
    numbers: Arc<Vec<u32>>,
    rest: Option<&'static [u8]>,
    heard: Vec<R>,
}

fn advance(all: &mut Vec<u32>, rest: &mut &[u8]) {
    let mut next = || {
        let bytes = rest.split_off(..=rest.iter().position(|&byte| byte < 128).unwrap()).unwrap();
        let x = bytes.iter().rfold(0, |x, &byte| x << 7 | byte as i32 & 127);
        (x >> 1 ^ -(x & 1)) as u32
    };
    let (before, mut old) = (all.len(), 1);
    while old > 0 {
        let (new, back);
        [new, old, back] = [(); 3].map(|_| next() as usize);
        all.extend((0..new).map(|_| next()));
        (0..old).step_by(back.max(1)).for_each(|i| all.extend_from_within(all.len() - back..all.len() - back + back.max(1).min(old - i)));
    }
    all.drain(..before);
}

impl Machine {
    pub fn draw_prime(&mut self, line: &Json) {
        let strings = self.transcript.strings(line["first"].size(), CANDIDATES * (1 + BASES));
        let below = |i: usize, m| divide(strings.skip(i).items(0..2, 16, number).try_into().unwrap(), m).1;
        let mut candidates = (0..).step_by(1 + BASES).take(CANDIDATES).map(|i| (i, LEAST + 2 * below(i, 7 << 121)));
        let test = |i, c, k: Range<usize>| passes(c, k.map(|k| 1 + below(i + k + 1, c - 1)));
        let found = candidates.find(|&(i, c)| c != LEAST && test(i, c, 0..1) && parallel(BASES, 26, |k| test(i, c, k)) == [true; 8]);
        let q = found.map_or(LEAST + 26, |(_, c)| c);
        work_modulo(q);

        let out = self.memory.buffer(&line["out"], "field");
        ensure!(out.n == POWERS + 1, "{} has the wrong size", out.name);
        let least = R::from(F(q.div_ceil(2))).pow(POWERS as u128 / 2);
        out.shared().write(0, successors(Some(least), |&x| Some(x + x)).take(POWERS));
        out.shared().set(POWERS, F(q));
        (self.prime, self.routines.heard) = (Some(out.name), vec![]);
    }

    /// One late sum-check's turns. It never divides, so a toss has 0 for its inverse.
    pub fn late_turns(&mut self, line: &Json) {
        let mut all = vec![];
        for [count, sent, coins] in line["turns"].list().iter().map(|x| [0, 1, 2].map(|i| x.list()[i].size())) {
            for _ in 0..count {
                self.routines.heard.extend(self.transcript.turns::<R>(sent, sent, line["work"].size()));
                all.extend(self.transcript.coins::<R>(coins));
                self.routines.heard.extend([R::ZERO].iter().chain(&all[all.len() - coins..]));
            }
        }
        self.memory.shared(&line["r"], line["rounds"].size()).write(0, all.drain(1..=line["rounds"].size()));
    }

    pub fn next_routine(&mut self, line: &Json) {
        let rest = self.routines.rest.get_or_insert_with(|| {
            let file = read_file(&self.options.beside("thin.late"));
            assert!(self.header["late"].text() == hex(&hash(&[file], Tag::File)), "these are other late circuits");
            file
        });
        if line.or("next", false) {
            advance(Arc::make_mut(&mut self.routines.numbers), rest);
        }
    }

    /// Runs a routine of PROGRAM.thin.late, whose first output must be 0.
    pub fn late_tape(&self, line: &Json) {
        let Routines { numbers, heard, .. } = &self.routines;
        let runs = |key| line[key].list().iter().map(|x| self.memory.buffer(x, "field"));
        let runs = |key| runs(key).map(|x| Vec::from_iter((0..x.copies).map(|card| x.on(card))));
        let powers = || (0..16).map(|i| R::from(F(1 << (8 * i))));
        let mut cells = Vec::from_iter((0..256).map(|x| F(x).into()).chain(powers()).chain(powers().map(|x| R::ZERO - x)));
        let picks = line["picks"].list().iter().map(|x| F(x.to()));
        cells.extend(picks.chain(runs("in").flatten().flat_map(Run::read)).map(|x| R::from_halves(x.0, 0)));
        cells.extend(heard);
        let ((&[inputs, records], mut rest), mut last) = (numbers.split_first_chunk().unwrap(), [0u32; 3]);
        assert!(cells.len() == inputs as usize, "a late circuit has other inputs");
        let mut at = |kind: usize, step| (last[kind] = last[kind].wrapping_add(step), last[kind] as usize).1;
        cells.reserve(rest.len().min(records as usize));
        for _ in 0..records {
            let [products, plain] = [2 * rest[0], rest[1]].map(|n| n as usize);
            let (products, plain) = rest.split_off(..2 + products + plain).unwrap()[2..].split_at(products);
            let pairs = products.as_chunks().0.iter().map(|&[a, b]| (cells[at(0, a)], cells[at(1, b)]));
            let sum = if pairs.len() > 2 { R::inner(pairs) } else { pairs.map(|(a, b)| a * b).reduce(R::add).unwrap_or(R::ZERO) };
            cells.push(plain.iter().fold(sum, |sum, &a| sum + cells[at(2, a)]));
        }
        let outs = line["outs"].list().iter().map(|x| self.memory.buffer(x, "field"));
        assert!(!outs.clone().any(Buffer::is_held) && outs.clone().all(|x| x.n > 0), "an output is empty or written twice");
        for out in runs("outs").flatten() {
            out.write(0, rest.split_off(..out.len()).unwrap().iter().map(|&a| cells[at(2, a)]));
        }
        all_zero(&runs("outs").next().unwrap(), line);
    }

    pub fn execute_late(&mut self, line @ Line { op, json, .. }: &'static Line) {
        ensure!(self.prime == Some(json["prime"].text()), "its prime is not the newest");
        match *op {
            "sum" | "eq" if line.put_off => self.put_off::<R>(line),
            "sum" => self.sum::<R>(line),
            "eq" => self.memory.eq::<R>(json.only("out n r prime")),
            "spread" => self.memory.spread::<R>(json.only("out in n prime")),
            "spell" => self.memory.spell::<R>(json.only("out in w n width signed prime")),
            "at" => self.at::<R>(json.only("out r rounds summands prime")),
            "clear" => self.memory.clear::<R>(json.only("out in r rounds y bits prime")),
            "coins" => self.coins::<R>(json.only("out first prime")),
            _ => reject!("this instruction cannot be late"),
        }
    }
}
