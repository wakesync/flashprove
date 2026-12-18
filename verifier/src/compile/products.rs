// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An array as a polynomial: the entry at index (i, j, ...) is the coefficient of X^i Y^j ...
//!
//! Long public arrays are then products of short polynomials. A table eq is the product of the 1 - r_b + r_b X^(2^b),
//! and a stride or an offset only changes exponents. Every step here is an identity of polynomials, whichever
//! factors it picks. The picks decide only the number of gates (MACHINE.md, section 18).

use super::cells::{Cell, Gate};
use std::array::from_fn;
use std::cmp::Reverse;
use std::collections::{HashMap, HashSet};
use std::mem::replace;
use std::ops::Range;
use std::sync::Arc;

pub const AXES: usize = 25;
pub type Index = [i32; AXES];
pub type Entries = Vec<(Index, Cell)>;

/// At least two entries. On each axis they lie from 0 to span, on multiples of step.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Factor {
    pub entries: Entries,
    pub span: Index,
    pub step: Index,
}

/// One monomial times the factors.
#[derive(Clone)]
pub struct Term {
    pub scale: Cell,
    pub offset: Index,
    pub factors: Vec<Arc<Factor>>,
}

fn gcd(a: i32, b: i32) -> i32 {
    if a == 0 { b } else { gcd(b % a, a) }
}

pub fn along(axis: usize, i: i32) -> Index {
    from_fn(|k| if k == axis { i } else { 0 })
}

pub fn plus(a: &Index, b: &Index) -> Index {
    let sum: Index = from_fn(|k| a[k].wrapping_add(b[k]));
    assert!((0..AXES).fold(0, |over, k| over | (a[k] ^ sum[k]) & (b[k] ^ sum[k])) >= 0);
    sum
}

fn monomial(axis: usize, i: i32) -> Entries {
    vec![(along(axis, i), Cell::ONE)]
}

/// Adds up the gates of each index.
pub fn collect(gates: impl IntoIterator<Item = (Index, Gate)>) -> Entries {
    let gates = Vec::from_iter(gates);
    let wider = |[low, high]: [Index; 2], x: &(Index, Gate)| {
        [from_fn(|k| low[k].min(x.0[k])), from_fn(|k| high[k].max(x.0[k]))]
    };
    let [low, high] = gates.iter().fold([[i32::MAX; AXES], [i32::MIN; AXES]], wider);
    let axes =
        Vec::from_iter((0..AXES).filter(|&k| low[k] < high[k]).map(|k| (k, high[k].abs_diff(low[k]).ilog2() + 1)));
    let mut sorted = Vec::from_iter(&gates);
    if axes.iter().map(|x| x.1).sum::<u32>() < 64 {
        sorted.sort_by_cached_key(|x| {
            axes.iter().fold(0, |key, &(k, bits)| key << bits | x.0[k].abs_diff(low[k]) as u64)
        });
    } else {
        sorted.sort_by_key(|x| &x.0);
    }
    let sum =
        |run: &[&(Index, Gate)]| if let [(_, [x, y])] = run { *x * *y } else { Cell::dot(run.iter().map(|x| x.1)) };
    sorted.chunk_by(|a, b| a.0 == b.0).map(|run| (run[0].0, sum(run))).collect()
}

fn multiply(a: &Entries, b: &Entries) -> Entries {
    collect(a.iter().flat_map(|(i, x)| b.iter().map(|(j, y)| (plus(i, j), [*x, *y]))))
}

pub fn size(factors: &[Arc<Factor>]) -> usize {
    factors.iter().fold(1, |n, f| n.saturating_mul(f.entries.len()))
}

pub fn expand(factors: &[Arc<Factor>]) -> Entries {
    match factors.len() {
        0 => monomial(0, 0),
        1 => factors[0].entries.clone(),
        n => multiply(&expand(&factors[..n / 2]), &expand(&factors[n / 2..])),
    }
}

fn is_level(entries: &Entries, axis: usize) -> bool {
    entries.iter().all(|x| x.0[axis] == entries[0].0[axis])
}

/// Each bit of i picks one of its two weights.
fn weight(bits: &[[Cell; 2]], i: i32) -> Cell {
    bits.iter().enumerate().rev().map(|(b, pair)| pair[i as usize >> b & 1]).product()
}

impl Factor {
    /// The shift that makes its largest remainder least, and that remainder.
    pub fn remainders(&self, axis: usize, n: i32) -> (i32, i32) {
        if self.span[axis] < n {
            return (0, self.span[axis]);
        }
        let mut all = Vec::from_iter(self.entries.iter().map(|x| x.0[axis] % n).chain([n]));
        all.sort();
        all.windows(2).rev().map(|x| (n - x[1], n - x[1] + x[0])).min_by_key(|x| x.1).unwrap()
    }
}

impl Term {
    pub fn new(scale: Cell) -> Term {
        Term { scale, offset: [0; AXES], factors: vec![] }
    }

    pub fn times(mut self, mut entries: Entries) -> Term {
        entries.retain(|x| x.1 != Cell::ZERO);
        let Some(least) = entries.iter().map(|x| x.0).reduce(|a, b| from_fn(|k| a[k].min(b[k]))) else {
            return Term::new(Cell::ZERO);
        };
        self.offset = plus(&self.offset, &least);
        if let [(_, only)] = entries[..] {
            self.scale = self.scale * only;
            return self;
        }
        let (mut span, back) = ([0; AXES], least.map(|x| -x));
        for (index, _) in &mut entries {
            *index = plus(index, &back);
            span = from_fn(|k| span[k].max(index[k]));
        }
        let step = from_fn(|k| {
            if span[k] > 0 {
                entries.iter().fold(span[k], |g, x| if (g | x.0[k]) & (g - 1) == 0 { g } else { gcd(g, x.0[k]) })
            } else {
                0
            }
        });
        self.factors.push(Arc::new(Factor { entries, span, step }));
        self
    }

    /// Times the first n entries of a product over bits, on an axis that it doesn't have yet.
    pub fn times_bits(mut self, axis: usize, n: i32, bits: &[[Cell; 2]]) -> Vec<Term> {
        let short = n >> n.trailing_zeros() < 48;
        if let [low @ .., [x, y]] = bits
            && low.len() == 30
            && !short
        {
            // The range of all 31 bits has no end among the indices.
            let part = |term: Term, n, by| term.times(vec![([0; AXES], by)]).times_bits(axis, n, low);
            let high = if n > 1 << 30 { part(self.clone(), n - (1 << 30), *y) } else { vec![] };
            let high = high.into_iter().map(|t| t.shifted(axis, 1 << 30));
            return part(self, n.min(1 << 30), *x).into_iter().chain(high).collect();
        }
        let low = if short { n.trailing_zeros() as usize } else { bits.len() };
        for (b, &[x, y]) in bits[..low].iter().enumerate() {
            self = self.times(vec![([0; AXES], x), (along(axis, 1 << b), y)]);
        }
        if !short {
            return self.cut(axis, 0..n);
        }
        vec![self.times((0..n >> low).map(|i| (along(axis, i << low), weight(&bits[low..], i))).collect())]
    }

    pub fn range(&self, axis: usize) -> Range<i32> {
        self.offset[axis]..self.offset[axis] + self.factors.iter().map(|f| f.span[axis]).sum::<i32>() + 1
    }

    /// Takes out the factors that have this axis.
    fn take(&mut self, axis: usize) -> Vec<Arc<Factor>> {
        self.factors.extract_if(.., |f| f.span[axis] > 0).collect()
    }

    /// The numbers that a step leaves are multiplied before they meet the scale, so that terms share these gates.
    fn unscaled(mut self, step: impl FnOnce(Term) -> Term) -> Term {
        let scale = replace(&mut self.scale, Cell::ONE);
        let term = step(self);
        Term { scale: scale * term.scale, ..term }
    }

    /// Times these entries, with to(i) in place of each i on the axis.
    fn times_moved(self, entries: &Entries, axis: usize, to: impl Fn(i32) -> Index) -> Term {
        self.times(collect(entries.iter().map(|&(mut index, x)| {
            let i = replace(&mut index[axis], 0);
            (plus(&index, &to(i)), [Cell::ONE, x])
        })))
    }

    /// Puts monomials for some variables: a step along axis k becomes step(k).
    pub fn map(mut self, axes: impl IntoIterator<Item = usize>, step: impl Fn(usize) -> Index) -> Term {
        let change = |k| plus(&step(k), &along(k, -1)).into_iter().enumerate().map(move |(to, by)| (k, to, by));
        let changes = Vec::from_iter(axes.into_iter().flat_map(change).filter(|x| x.2 != 0));
        let moved = |old: &Index| {
            let mut new = *old;
            changes.iter().for_each(|&(k, to, by)| new[to] += by * old[k]);
            new
        };
        let changed = Vec::from_iter(self.factors.extract_if(.., |f| changes.iter().any(|x| f.span[x.0] > 0)));
        let changed = changed.iter().map(|f| collect(f.entries.iter().map(|(i, x)| (moved(i), [Cell::ONE, *x]))));
        self.offset = moved(&self.offset);
        self.unscaled(|term| changed.fold(term, Term::times))
    }

    pub fn shifted(mut self, axis: usize, by: i32) -> Term {
        self.offset[axis] += by;
        self
    }

    /// Moves index i to list(i). A factor stays apart if its steps change the list's value alike everywhere.
    pub fn look_up(mut self, axis: usize, list: impl Fn(i32) -> i32) -> Term {
        let (mut rest, first) = (self.take(axis), replace(&mut self.offset[axis], 0));
        for i in (0..rest.len()).rev() {
            let f = rest.remove(i);
            let spread = |at: Vec<i32>, g: &Arc<Factor>| {
                at.iter().flat_map(|a| g.entries.iter().map(move |x| a + x.0[axis])).collect()
            };
            let change = |at: i32, i: i32| list(at + i) - list(at);
            let alike = |at| f.entries.iter().all(|x| change(at, x.0[axis]) == change(first, x.0[axis]));
            if rest.iter().fold(vec![first], spread).into_iter().all(alike) {
                self = self.times_moved(&f.entries, axis, |i| along(axis, change(first, i)));
            } else {
                rest.insert(i, f);
            }
        }
        self.times_moved(&expand(&rest), axis, |i| along(axis, list(first + i)))
    }

    /// The part within a range: about one term for each factor and end.
    pub fn cut(&self, axis: usize, range: Range<i32>) -> Vec<Term> {
        let own = self.range(axis);
        if self.scale == Cell::ZERO || own.end <= range.start || range.end <= own.start {
            return vec![];
        }
        let mut rest = self.clone();
        if range.start <= own.start && own.end <= range.end {
            return vec![rest];
        }
        rest.factors.sort_by_key(|f| f.span[axis]);
        let (top, below) = (rest.factors.pop().unwrap(), rest.range(axis));
        let meets = |i| range.start < i + below.end && i + below.start < range.end;
        let fits = |i| range.start <= i + below.start && i + below.end <= range.end;
        let (inside, mut across): (Entries, Entries) =
            top.entries.iter().filter(|x| meets(x.0[axis])).partition(|x| fits(x.0[axis]));
        across.sort_by_key(|x| x.0[axis]);
        let ends = Vec::from_iter(across.chunk_by(|a, b| a.0[axis] == b.0[axis]));
        let mut parts = vec![rest.clone().times(inside)];
        if ends.len() <= 2 {
            parts.extend(ends.iter().map(|end| rest.clone().times(end.to_vec())));
        } else {
            let next = rest.factors.pop().unwrap();
            parts.push(rest.times(multiply(&across, &next.entries)));
        }
        parts.iter().flat_map(|part| part.cut(axis, range.clone())).collect()
    }

    /// Leaves i mod n on the axis, and adds i div n to another. No index is negative.
    pub fn divide(mut self, axis: usize, n: i32, other: usize) -> Vec<Term> {
        let parted = |i: i32| plus(&along(axis, i.rem_euclid(n)), &along(other, i.div_euclid(n)));
        let (whole, mut rest): (Vec<_>, Vec<_>) = self.take(axis).into_iter().partition(|f| f.step[axis] % n == 0);
        self = whole.iter().fold(self, |term, f| term.times_moved(&f.entries, axis, parted));
        // The top factors lie on multiples of a grain that divides n, and the others' remainders stay below it.
        rest.sort_by_key(|f| Reverse(gcd(f.step[axis], n)));
        let (leads, most): (Vec<_>, Vec<_>) = rest.iter().map(|f| f.remainders(axis, n)).unzip();
        let (first, mut top, mut grain) = (self.offset[axis], 0, n);
        let base = |top: usize| first - leads[top..].iter().sum::<i32>();
        while base(top).rem_euclid(grain) + most[top..].iter().sum::<i32>() >= grain {
            (top, grain) = (top + 1, gcd(rest[top].step[axis], grain));
        }
        let last = first + rest.iter().map(|f| f.span[axis]).sum::<i32>();
        let long = Vec::from_iter(rest.iter().filter(|f| f.span[axis] >= n).cloned());
        let borders = (2 * size(&long)).min((last / n - first / n) as usize);
        if size(&rest[..top]) > 1 + 200 * borders {
            self.factors.extend(rest);
            let middle = (first / n + last / n + 1) / 2 * n;
            let halves = [first..middle, middle..last + 1].into_iter().flat_map(|half| self.cut(axis, half));
            return halves.flat_map(|half| half.divide(axis, n, other)).collect();
        }
        let low = base(top).rem_euclid(grain);
        self =
            self.shifted(axis, low - first).times_moved(&expand(&rest[..top]), axis, |i| parted(base(top) - low + i));
        vec![(top..rest.len()).fold(self, |term, j| term.times_moved(&rest[j].entries, axis, |i| parted(leads[j] + i)))]
    }

    /// The part at index 0. Factors are multiplied from the finest on, less what the others can't bring to 0.
    pub fn meet(mut self, axis: usize) -> Term {
        if !self.range(axis).contains(&0) {
            return Term::new(Cell::ZERO);
        }
        let mut rest = self.take(axis);
        rest.sort_by_key(|f| (Reverse((f.step[axis].trailing_zeros(), f.step[axis])), f.entries.len()));
        self.unscaled(|mut term| {
            let mut head = monomial(axis, replace(&mut term.offset[axis], 0));
            while !rest.is_empty() && term.scale != Cell::ZERO {
                // A long head meets several short factors at once.
                let at = head.iter().map(|x| x.0[axis]);
                let span = at.clone().max().unwrap() - at.min().unwrap();
                let joins = |i: &usize| size(&rest[*i..]) <= head.len() && rest[*i].step[axis] <= span;
                let from = (0..rest.len()).rev().take_while(joins).last().unwrap_or(rest.len() - 1);
                let mut next = expand(&rest.split_off(from));
                let grain = rest.iter().fold(0, |g, f| gcd(g, f.step[axis])).max(1);
                let reach: i32 = rest.iter().map(|f| f.span[axis]).sum();
                let key = |i: i32| (i.rem_euclid(grain), i);
                next.sort_by_key(|x| key(x.0[axis]));
                // Among very many pairs it pays to list what the others can add.
                let many = reach > 0 && head.len() * next.len() / grain as usize > size(&rest).max(1 << 14);
                let added = |at: HashSet<i32>, f: &Arc<Factor>| {
                    at.iter().flat_map(|a| f.entries.iter().map(move |x| a + x.0[axis])).collect()
                };
                let sums = many.then(|| rest.iter().fold([0].into(), added));
                head = collect(head.iter().flat_map(|(i, x)| {
                    let from = next.partition_point(|y| key(y.0[axis]) < key(-i[axis] - reach));
                    let to = next.partition_point(|y| key(y.0[axis]) <= key(-i[axis]));
                    let counts = |y: &&(Index, Cell)| sums.iter().all(|sums| sums.contains(&(-i[axis] - y.0[axis])));
                    next[from..to].iter().filter(counts).map(|(j, y)| (plus(i, j), [*x, *y]))
                }));
                if is_level(&head, axis) {
                    term = term.times(head);
                    head = monomial(axis, replace(&mut term.offset[axis], 0));
                }
            }
            term
        })
    }

    /// The sum along an axis, under weights that are a product over its bits. Only the factors with an odd step
    /// have a say in the lowest bit, so the head is never much longer than the odd part of a stride.
    /// (The halving is that of Bostan and Mori, SOSA 2021.)
    pub fn bind(mut self, axis: usize, bits: &[[Cell; 2]]) -> Term {
        let (mut rest, lowest) = (self.take(axis), |f: &Arc<Factor>| f.step[axis].trailing_zeros() as usize);
        rest.sort_by_key(|f| Reverse((lowest(f), f.entries.len())));
        self.unscaled(|mut term| {
            let (mut head, mut done) = (monomial(axis, replace(&mut term.offset[axis], 0)), 0);
            while done < bits.len() {
                let mut last = monomial(axis, 0);
                while let Some(f) = rest.pop_if(|f| lowest(f) == done) {
                    // A long last factor is bound once for each shift, which terms that share it have in common.
                    if rest.is_empty() && head.len() > 1 && f.entries.len() >= 8 && f.span == along(axis, f.span[axis])
                    {
                        let (cut, mut known, mut shifts) = (bits.len().min(done + 5), HashMap::new(), HashMap::new());
                        let mut part = |from: usize, to: usize, i: i32| {
                            let i = (i >> from) % (1 << (to - from).min(30));
                            *known.entry((from, i)).or_insert_with(|| weight(&bits[from..to], i))
                        };
                        let mut weight = |i| part(done, cut, i) * part(cut, bits.len(), i);
                        return term.times(collect(head.into_iter().map(|(mut index, x)| {
                            let i = replace(&mut index[axis], 0);
                            let bound = || Cell::dot(f.entries.iter().map(|y| [y.1, weight(i + y.0[axis])]));
                            (index, [x, *shifts.entry(i).or_insert_with(bound)])
                        })));
                    }
                    // A long head takes a bit's last factor and its weights in one gate.
                    if head.len() > 16 && rest.last().is_none_or(|f| lowest(f) > done) {
                        last = f.entries.clone();
                    } else {
                        head = multiply(&head, &f.entries);
                    }
                }
                let next = rest.last().map_or(bits.len(), lowest).min(if head.len() > 16 { done + 4 } else { 31 });
                let mut known = [None; 16];
                let pairs = head.iter().flat_map(|(i, x)| last.iter().map(|(j, y)| (plus(i, j), *x, *y)));
                head = collect(pairs.map(|(mut index, x, y)| {
                    let (i, new) = ((index[axis] >> done) % (1 << (next - done).min(30)), || {
                        weight(&bits[done..next], index[axis] >> done)
                    });
                    let gate = [x, y * known.get_mut(i as usize).map_or_else(new, |x| *x.get_or_insert_with(new))];
                    index[axis] &= -1 << next;
                    (index, gate)
                }));
                if is_level(&head, axis) {
                    term = term.times(head);
                    head = monomial(axis, replace(&mut term.offset[axis], 0));
                }
                done = next;
            }
            term
        })
    }
}
