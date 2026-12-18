// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Addresses of views (MACHINE.md, section 2): affine in some dims, plus what lists add.

use crate::field::F;
use crate::memory::View;
use crate::parallel::{GRAIN, parallel};
use std::sync::Arc;

/// The card's three bits are the first dims of an instruction's addresses.
pub const BITS: usize = 3;

pub type Set = u64;

pub fn members(set: Set) -> impl Iterator<Item = usize> + Clone {
    (0..64 - set.leading_zeros() as usize).filter(move |d| set >> d & 1 == 1)
}

pub fn size(dims: &[usize], set: Set) -> usize {
    members(set).fold(1usize, |x, d| x.saturating_mul(dims[d]))
}

#[derive(Clone)]
pub struct Affine {
    pub offset: i64,
    pub strides: Vec<i64>,
}

impl Affine {
    pub fn dims(&self) -> Set {
        self.strides.iter().enumerate().fold(0, |set, (d, &s)| set | ((s != 0) as Set) << d)
    }

    pub fn at(&self, index: &[usize]) -> i64 {
        self.strides.iter().zip(index).fold(self.offset, |x, (s, &i)| x + s * i as i64)
    }

    /// Entry after entry along these dims, fastest first.
    pub fn packed(dims: &[usize], order: impl Iterator<Item = usize>) -> (Affine, usize) {
        let (mut strides, mut n) = (vec![0; dims.len()], 1);
        order.for_each(|d| (strides[d], n) = (n as i64, n * dims[d]));
        (Affine { offset: 0, strides }, n)
    }

    pub fn reach(&self, dims: &[usize]) -> [i64; 2] {
        [i64::min, i64::max].map(|side| {
            self.offset + self.strides.iter().zip(dims).map(|(&s, &n)| side(s, 0) * (n as i64 - 1)).sum::<i64>()
        })
    }

    fn pattern(&self, tile: &[(usize, usize)]) -> Pattern {
        let (mut n, mut step) = (1, None);
        for &(d, extent) in tile.iter().filter(|x| x.1 > 1) {
            if *step.get_or_insert(self.strides[d]) * n != self.strides[d] {
                return Pattern::Table(tile.iter().fold(vec![0], |table, &(d, extent)| {
                    let mut longer = Vec::with_capacity(table.len() * extent);
                    (0..extent as i64).for_each(|i| longer.extend(table.iter().map(|x| x + i * self.strides[d])));
                    longer
                }));
            }
            n *= extent as i64;
        }
        Pattern::Step(step.unwrap_or(0))
    }
}

#[derive(Clone)]
pub enum Numbers<'a> {
    Cells(&'a [F]),
    Own(Arc<Vec<u32>>),
}

/// It adds step x (((entry div over) mod modulus) >> shift & mask). range, if known, bounds the factor of step.
#[derive(Clone)]
pub struct List<'a> {
    pub numbers: Numbers<'a>,
    pub at: Affine,
    pub step: i64,
    pub over: u64,
    pub modulus: u64,
    pub shift: u32,
    pub mask: u32,
    pub range: Option<[i64; 2]>,
}

impl<'a> List<'a> {
    pub fn new(numbers: Numbers<'a>, at: Affine, step: i64, range: Option<[i64; 2]>) -> List<'a> {
        List { numbers, at, step, over: 1, modulus: 0, shift: 0, mask: u32::MAX, range }
    }

    pub fn same_numbers(&self, other: &List) -> bool {
        let key = |x: &List| {
            let first = match &x.numbers {
                Numbers::Cells(x) => x.as_ptr() as usize,
                Numbers::Own(x) => x.as_ptr() as usize,
            };
            (first, x.over, x.modulus, x.shift, x.mask, x.at.offset)
        };
        key(self) == key(other) && self.at.strides == other.at.strides
    }

    fn read(&self, first: i64, pattern: &Pattern, out: &mut [u32]) {
        #[inline(always)]
        fn gather<X: Copy>(from: &[X], first: i64, pattern: &Pattern, out: &mut [u32], f: impl Fn(X) -> u32) {
            match pattern {
                Pattern::Step(1) => {
                    let from = &from[first as usize..][..out.len()];
                    out.iter_mut().zip(from).for_each(|(x, &y)| *x = f(y))
                }
                Pattern::Step(s) => out.iter_mut().zip(0..).for_each(|(x, i)| *x = f(from[(first + s * i) as usize])),
                Pattern::Table(t) => out.iter_mut().zip(t).for_each(|(x, i)| *x = f(from[(first + i) as usize])),
            }
        }
        match &self.numbers {
            Numbers::Cells(cells) => gather(cells, first, pattern, out, |x| x.0 as u32),
            Numbers::Own(own) => gather(own, first, pattern, out, |x| x),
        }
        // (x + 1) / by is met from below, and more closely than 1 / by.
        let divide = |x: u32, reciprocal: u64| (((x as u128 + 1) * reciprocal as u128) >> 64) as u32;
        match self.over {
            1 => {}
            by if by.is_power_of_two() => out.iter_mut().for_each(|x| *x = x.unbounded_shr(by.ilog2())),
            by => out.iter_mut().for_each(|x| *x = divide(*x, u64::MAX / by)),
        }
        match self.modulus {
            0 => {}
            by if by >> 32 > 0 => {}
            by if by.is_power_of_two() => out.iter_mut().for_each(|x| *x &= (by - 1) as u32),
            by => out.iter_mut().for_each(|x| *x = x.wrapping_sub(divide(*x, u64::MAX / by).wrapping_mul(by as u32))),
        }
        if (self.shift, self.mask) != (0, u32::MAX) {
            out.iter_mut().for_each(|x| *x = *x >> self.shift & self.mask);
        }
    }
}

#[derive(Clone)]
pub struct Address<'a> {
    pub at: Affine,
    pub lists: Vec<List<'a>>,
}

enum Pattern {
    Step(i64),
    Table(Vec<i64>),
}

/// An address, prepared for tiles of one shape.
pub struct Walk<'b, 'a> {
    address: &'b Address<'a>,
    pattern: Pattern,
    lists: Vec<Pattern>,
}

impl Walk<'_, '_> {
    /// The first entry and the step, if a tile's entries are evenly spaced.
    pub fn run(&self, start: &[usize]) -> Option<(i64, i64)> {
        let Pattern::Step(step) = self.pattern else { return None };
        let mut first = self.address.at.at(start);
        for (list, pattern) in self.address.lists.iter().zip(&self.lists) {
            let (Pattern::Step(0), mut x) = (pattern, [0]) else { return None };
            list.read(list.at.at(start), pattern, &mut x);
            first += list.step * x[0] as i64;
        }
        Some((first, step))
    }

    pub fn entries(&self, start: &[usize], len: usize, out: &mut Vec<i64>, room: &mut Vec<u32>) {
        let first = self.address.at.at(start);
        out.clear();
        match &self.pattern {
            Pattern::Step(s) => out.extend((0..len as i64).map(|i| first.wrapping_add(s.wrapping_mul(i)))),
            Pattern::Table(t) => out.extend(t[..len].iter().map(|x| first.wrapping_add(*x))),
        }
        room.resize(len, 0);
        for (list, pattern) in self.address.lists.iter().zip(&self.lists) {
            list.read(list.at.at(start), pattern, room);
            let step = list.step;
            ensure!(step.abs() < 1 << 31, "a list's stride is too large");
            out.iter_mut().zip(&*room).for_each(|(x, &y)| *x = x.wrapping_add(step.wrapping_mul(y as i64)));
        }
    }
}

/// The dims within a tile with their extents, and the tiles' order, fastest first. Only a tile's last dim may be cut.
pub struct Tiles {
    pub inner: Vec<(usize, usize)>,
    pub outer: Vec<(usize, usize, usize)>,
    pub dims: Vec<usize>,
}

impl Tiles {
    pub fn new(dims: &[usize], order: impl Iterator<Item = usize>, mut room: usize) -> Tiles {
        let mut tiles = Tiles { inner: vec![], outer: vec![], dims: dims.to_vec() };
        for d in order {
            let extent = dims[d].min(room);
            room = if extent < dims[d] { 1 } else { room / extent };
            tiles.inner.extend((extent > 1).then_some((d, extent)));
            tiles.outer.extend((extent < dims[d]).then_some((d, extent, dims[d].div_ceil(extent))));
        }
        tiles
    }

    pub fn count(&self) -> usize {
        self.outer.iter().map(|x| x.2).product()
    }

    pub fn room(&self) -> usize {
        self.inner.iter().map(|x| x.1).product()
    }

    /// Sets a tile's first index, and returns its length.
    pub fn start(&self, mut number: usize, start: &mut [usize]) -> usize {
        for &(d, extent, count) in &self.outer {
            (start[d], number) = (number % count * extent, number / count);
        }
        self.inner.iter().map(|&(d, extent)| extent.min(self.dims[d] - start[d])).product()
    }
}

impl<'a> Address<'a> {
    pub fn plain(at: Affine) -> Address<'a> {
        Address { at, lists: vec![] }
    }

    /// A view's entries among all cells of its buffer. The dims begin with the card's bits.
    pub fn of(view: &View<'a>, dims: &[usize], cards: [i64; BITS]) -> Address<'a> {
        let bits = (0..BITS).map(|b| (view.strides[0] << b) + cards[b]);
        let strides = bits.chain(view.strides[1..].iter().copied()).zip(dims).map(|(s, &n)| if n > 1 { s } else { 0 });
        let mut address = Address::plain(Affine { offset: view.offset, strides: strides.collect() });
        let Some((list, step)) = &view.list else { return address };
        let (cells, cards) = unsafe { list.buffer.flat() };
        let (inner, range) = (Address::of(list, dims, cards), list.buffer.range().map(|x| x.map(|x| x as i64)));
        if inner.lists.is_empty() && size(dims, inner.dims()) > 512 {
            address.lists.push(List::new(Numbers::Cells(cells), inner.at, *step, range));
            return address;
        }
        let (at, table) = inner.table(dims, |i| cells[i as usize].0 as u32);
        address.add_table(dims, at, table, *step);
        address
    }

    /// Adds a list. A short one may be affine in some dims.
    pub fn add_table(&mut self, dims: &[usize], mut at: Affine, table: Vec<u32>, step: i64) {
        for d in members(at.dims()).filter(|&d| table.len() <= 512 && dims[d] > 1) {
            let (s, n) = (at.strides[d] as usize, dims[d]);
            let rise = |i: usize| table[i + s] as i64 - table[i] as i64;
            if (0..table.len()).all(|i| i / s % n == n - 1 || rise(i) == rise(0)) {
                (self.at.strides[d], at.strides[d]) = (self.at.strides[d] + step * rise(0), 0);
            }
        }
        let range =
            Address::plain(at.clone()).each(dims, |out, x| out.extend(x.iter().map(|&i| table[i as usize] as i64)));
        let range = Some([*range.iter().flatten().min().unwrap(), *range.iter().flatten().max().unwrap()]);
        match at.dims() {
            0 => self.at.offset += step * table[0] as i64,
            _ => self.lists.push(List::new(Numbers::Own(table.into()), at, step, range)),
        }
    }

    /// Looks at short lists again, after dims were split.
    pub fn review(&mut self, dims: &[usize]) {
        for list in Vec::from_iter(self.lists.extract_if(.., |x| size(dims, x.at.dims()) <= 512)) {
            let (zero, step) = (Affine { offset: 0, strides: vec![0; dims.len()] }, list.step);
            let (at, table) = Address { at: zero, lists: vec![List { step: 1, ..list }] }.table(dims, |x| x as u32);
            self.add_table(dims, at, table, step);
        }
    }

    pub fn listed(&self) -> Set {
        self.lists.iter().fold(0, |set, list| set | list.at.dims())
    }

    pub fn dims(&self) -> Set {
        self.at.dims() | self.listed()
    }

    pub fn change(&mut self, change: &impl Fn(&mut Affine)) {
        change(&mut self.at);
        self.lists.iter_mut().for_each(|list| change(&mut list.at));
    }

    /// Roughly how far in memory a step in this dim goes.
    pub fn step(&self, d: usize) -> i64 {
        self.at.strides[d].abs() + self.lists.iter().map(|x| x.at.strides[d].abs()).sum::<i64>()
    }

    pub fn order(&self, set: Set) -> Vec<usize> {
        let mut order = Vec::from_iter(members(set));
        order.sort_by_key(|&d| (self.step(d) == 0, self.step(d)));
        order
    }

    pub fn walk(&self, tile: &[(usize, usize)]) -> Walk<'_, 'a> {
        Walk {
            address: self,
            pattern: self.at.pattern(tile),
            lists: self.lists.iter().map(|x| x.at.pattern(tile)).collect(),
        }
    }

    /// Hands all entries to a job, tile by tile in the order of its own dims.
    pub fn each<X: Send + Sync>(&self, dims: &[usize], job: impl Fn(&mut Vec<X>, &[i64]) + Sync) -> Vec<Vec<X>> {
        let tiles = Tiles::new(dims, self.order(self.dims()).into_iter(), 1024);
        let walk = self.walk(&tiles.inner);
        parallel(tiles.count(), 2 * GRAIN / 1024, |numbers| {
            let (mut start, mut entries, mut room, mut out) = (vec![0; dims.len()], vec![], vec![], vec![]);
            for number in numbers {
                let len = tiles.start(number, &mut start);
                walk.entries(&start, len, &mut entries, &mut room);
                job(&mut out, &entries);
            }
            out
        })
    }

    pub fn table(&self, dims: &[usize], f: impl Fn(i64) -> u32 + Sync) -> (Affine, Vec<u32>) {
        let table = self.each(dims, |out, entries| out.extend(entries.iter().map(|&i| f(i)))).concat();
        (Affine::packed(dims, self.order(self.dims()).into_iter()).0, table)
    }

    /// The least and the largest entry, or bounds on them if the lists have such.
    pub fn reach(&self, dims: &[usize], exact: bool) -> [i64; 2] {
        let widen = |[low, high]: [i64; 2], list: &List| {
            let [a, b] = list.range?.map(|x| x * list.step);
            Some([low + a.min(b), high + a.max(b)])
        };
        self.lists.iter().try_fold(self.at.reach(dims), widen).filter(|_| !exact).unwrap_or_else(|| {
            let ends =
                self.each(dims, |out, x| out.extend([*x.iter().min().unwrap(), *x.iter().max().unwrap()])).concat();
            [*ends.iter().min().unwrap(), *ends.iter().max().unwrap()]
        })
    }

    /// Whether the strides alone show that different indices of its dims give different entries.
    pub fn is_one_to_one(&self, dims: &[usize]) -> bool {
        let mut order = self.order(self.dims()).into_iter().map(|d| (self.at.strides[d].abs(), dims[d] as i64));
        self.lists.is_empty() && order.try_fold(0, |reach, (s, n)| (s > reach).then(|| reach + s * (n - 1))).is_some()
    }
}
