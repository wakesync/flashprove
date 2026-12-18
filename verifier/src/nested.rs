// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The weights of all binary roots at one point, for bitweigh (MACHINE.md, section 11, Nested roots).

use crate::ext::{E, point, steps};
use std::collections::HashMap;
use std::iter::zip;
use std::sync::{Arc, Mutex, OnceLock};

/// eq(r, i) for all i.
pub fn eq_table(r: &[E]) -> Vec<E> {
    let mut table = vec![E::ONE];
    for &x in r {
        for i in 0..table.len() {
            let high = table[i] * x;
            table[i] = table[i] + high;
            table.push(high);
        }
    }
    table
}

pub fn eq_at(r: &[E], i: usize) -> E {
    let fits = i.checked_shr(r.len() as u32).unwrap_or(0) == 0;
    if fits { (0..r.len()).map(|l| if i >> l & 1 == 1 { r[l] } else { r[l] + E::ONE }).product() } else { E::ZERO }
}

/// The sum over i < n of eq(r, i) times the product of s[l] over the bits l of i.
fn cut(r: &[E], s: impl Iterator<Item = E>, n: usize) -> E {
    let (mut full, mut part) = (E::ONE, E::ZERO);
    for (l, (&r, s)) in zip(r, s).enumerate() {
        let (low, high) = (r + E::ONE, r * s);
        part = if n >> l & 1 == 1 { low * full + high * part } else { low * part };
        full = full * (low + high);
    }
    if n >> r.len() > 0 { full } else { part }
}

/// An opening's weights, where v runs over the points of its positions and then z.
pub fn opening(positions: &[usize], z: &[E], eta: &[E], on_card: &[E], r: &[E], len: usize) -> E {
    let value = |v: E| {
        let s = Vec::from_iter(steps(v).take(on_card.len() + r.len()));
        let (card, column) = s.split_at(on_card.len());
        cut(on_card, card.iter().copied(), 1 << on_card.len()) * cut(r, column.iter().copied(), len)
    };
    zip(eta, positions.iter().map(|&p| point(p)).chain(z.iter().copied())).map(|(&w, v)| w * value(v)).sum()
}

/// A root's point r for the bits of a word's address. The stream of tables flows round the rooms.
pub struct Words {
    r: Vec<E>,
    /// First word and length, in order.
    rooms: Vec<(usize, usize)>,
    low: [[OnceLock<Vec<E>>; 13]; 18],
    high: [OnceLock<Vec<E>>; 2],
    folds: Mutex<HashMap<(&'static str, usize, usize), Arc<Vec<Vec<E>>>>>,
}

impl Words {
    pub fn new(point: &[E], mut rooms: Vec<(usize, usize)>) -> Words {
        rooms.sort();
        let r = [point, &[E::ZERO; 18]].concat();
        Words { r, rooms, low: Default::default(), high: Default::default(), folds: Default::default() }
    }

    /// eq on i bits from bit u.
    pub fn low(&self, u: usize, i: usize) -> &[E] {
        self.low[u][i].get_or_init(|| eq_table(&self.r[u..u + i]))
    }

    /// eq on all but the lowest i bits, for the block of 2^i words from this one of the stream.
    pub fn block(&self, i: usize, word: usize) -> E {
        let at = self.rooms.iter().fold(word, |at, &(first, n)| if at >= first { at + n } else { at });
        ensure!(
            at % (1 << i) == 0 && self.rooms.iter().all(|x| x.0 <= at || at + (1 << i) <= x.0),
            "a block is out of line"
        );
        let ends = [18, (self.r.len() - 18).clamp(18, 24), (self.r.len() - 18).max(18)];
        let entry = |k: usize, j: usize| {
            self.high[k].get_or_init(|| eq_table(&self.r[ends[k]..ends[k + 1]])).get(j).copied().unwrap_or(E::ZERO)
        };
        let sixes = (i / 6..3).map(|k| (i.max(6 * k), 6 * k + 6)).map(|(u, end)| self.low(u, end - u)[at % (1 << end) >> u]);
        sixes.fold(entry(0, at >> 18 & 63) * entry(1, at >> 24), |x, y| x * y)
    }

    /// For each i up to "bits", the sums of w under eq from bit u on, over aligned runs of 2^i.
    pub fn folds(&self, name: &'static str, w: &[[u64; 2]], u: usize, bits: usize) -> Arc<Vec<Vec<E>>> {
        let fold = |w: &Vec<E>, r: E| Vec::from_iter(w.chunks_exact(2).map(|x| x[0] + (x[0] + x[1]) * r));
        let all = || {
            let mut all = vec![Vec::from_iter(w.iter().map(|&x| E(x)))];
            (0..bits).for_each(|i| all.push(fold(&all[i], self.r[u + i])));
            Arc::new(all)
        };
        self.folds.lock().unwrap().entry((name, u, bits)).or_insert_with(all).clone()
    }
}
