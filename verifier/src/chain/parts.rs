// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Weights on a binary root's columns, of which only sums are needed.

use crate::ext::E;
use std::ops::Range;
use std::sync::Mutex;

/// One part of the weights w. Given m and the cards' weights g, it adds g[k] m[r] w[i |m| + r] of each card k to entry i of the sums.
pub type Part = Box<dyn Fn(&[E], &[E], &Sums) + Send + Sync>;
pub type Sums = Mutex<Vec<E>>;

/// What n weights from column "at" on give to the sums under m, whose length is a power of two.
/// For each sum it asks for the dot of a part of m with a range of them.
pub fn under<T>(
    m: &[E],
    at: usize,
    n: usize,
    dot: impl Fn(&[E], Range<usize>) -> T,
) -> impl Iterator<Item = (usize, T)> {
    let sums = if n == 0 { 0..0 } else { at >> m.len().ilog2()..((at + n - 1) >> m.len().ilog2()) + 1 };
    sums.map(move |i| {
        let (start, end) = (at.max(i * m.len()), (at + n).min((i + 1) * m.len()));
        (i, dot(&m[start - i * m.len()..], start - at..end - at))
    })
}

pub fn add_to(out: &Sums, gains: impl Iterator<Item = (usize, E)>) {
    let (gains, mut out) = (Vec::from_iter(gains), out.lock().unwrap());
    gains.into_iter().for_each(|(i, x)| out[i] = out[i] + x);
}
