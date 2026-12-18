// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Walks over all indices of an instruction, in tiles of up to about a thousand.

use crate::field::F;
use crate::memory::{Run, View};
use crate::parallel::{GRAIN, parallel};

pub struct Tiling {
    dims: Vec<usize>,
    /// A tile's extent in each dim, a power of two. At most one dim is neither whole nor 1.
    pub extent: Vec<usize>,
    /// The order of the dims within a tile and among the tiles, fastest first.
    inner: Vec<usize>,
    outer: Vec<usize>,
}

pub struct Tile {
    /// Its first index, beginning with its card.
    pub start: Vec<usize>,
    pub len: usize,
}

impl Tiling {
    /// A tile follows the layout of the largest view. Tiles on the same entries of the first view come together.
    pub fn new(dims: &[usize], views: &[&View], mut room: usize) -> Tiling {
        let largest = views.iter().max_by_key(|view| view.own_dims(dims).iter().product::<usize>()).unwrap();
        let mut inner: Vec<usize> = (1..dims.len()).rev().collect();
        inner.sort_by_key(|&d| largest.step(d));
        let mut extent = vec![1; dims.len()];
        for &d in &inner {
            extent[d] = dims[d].next_power_of_two().min(1 << room.ilog2());
            room /= dims[d].clamp(1, extent[d]);
        }
        let mut outer = [&inner[..], &[0]].concat();
        outer.sort_by_key(|&d| views[0].depends_on(d));
        Tiling { dims: dims.to_vec(), extent, inner, outer }
    }

    /// A value for each index of the first tile, made by applying step(value, dim, index in it) for every dim.
    pub fn table<T: Copy>(&self, first: T, step: impl Fn(T, usize, usize) -> T + Copy) -> Vec<T> {
        self.inner.iter().fold(vec![first], |table, &d| {
            let mut longer = Vec::with_capacity(table.len() * self.extent[d]);
            (0..self.extent[d].min(self.dims[d])).for_each(|i| longer.extend(table.iter().map(|&x| step(x, d, i))));
            longer
        })
    }

    fn tile(&self, mut number: usize) -> Tile {
        let mut tile = Tile { start: vec![0; self.dims.len()], len: 1 };
        for &d in &self.outer {
            let count = self.dims[d].div_ceil(self.extent[d]);
            tile.start[d] = number % count * self.extent[d];
            tile.len *= self.extent[d].min(self.dims[d] - tile.start[d]);
            number /= count;
        }
        tile
    }

    /// Hands the tiles to all cores, in batches.
    pub fn batches<T: Send + Sync>(&self, job: impl Fn(Vec<Tile>) -> T + Sync) -> Vec<T> {
        parallel(self.count(), GRAIN / 1024, |numbers| job(numbers.map(|number| self.tile(number)).collect()))
    }

    /// The same in eight batches.
    pub fn eighths(&self, job: impl Fn(Vec<Tile>) + Sync) {
        parallel(self.count(), self.count().div_ceil(8), |numbers| {
            job(numbers.map(|number| self.tile(number)).collect())
        });
    }

    fn count(&self) -> usize {
        self.dims.iter().zip(&self.extent).map(|(n, &extent)| n.div_ceil(extent)).product()
    }

    pub fn for_each(&self, job: impl Fn(&Tile) + Sync) {
        self.batches(|tiles| tiles.iter().for_each(&job));
    }

    pub fn walker<'a>(&self, view: &'a View) -> Walker<'a> {
        let pattern = self.table(0, |x, d, i| x + view.strides[d] * i as i64);
        let list = view.list.as_ref().map(|(list, stride)| (Box::new(self.walker(list)), *stride));
        let constant = self.inner.iter().all(|&d| self.extent[d] == 1 || !view.depends_on(d));
        Walker { view, pattern, list, constant }
    }
}

/// A view, prepared for one tiling.
pub struct Walker<'a> {
    view: &'a View<'a>,
    pattern: Vec<i64>,
    list: Option<(Box<Walker<'a>>, i64)>,
    /// Whether it names just one entry in each tile.
    pub constant: bool,
}

impl Walker<'_> {
    /// Pairs items with the entries that a tile's indices name. Negative numbers come out huge.
    #[inline(never)]
    fn name<T>(&self, tile: &Tile, items: &mut [T], f: impl Fn(&mut T, usize)) {
        let (first, len) = (self.view.first(&tile.start), items.len());
        let pairs = items.iter_mut().zip(&self.pattern[..len]);
        if let Some((list, stride)) = &self.list {
            for ((item, x), entry) in pairs.zip(list.read(tile, len)) {
                f(item, (first + x + stride * entry.0 as i64) as usize);
            }
        } else {
            for (item, x) in pairs {
                f(item, (first + x) as usize);
            }
        }
    }

    pub fn zip<T>(&self, tile: &Tile, items: &mut [T], f: impl Fn(&mut T, Run, usize)) {
        let run = self.view.buffer.on(tile.start[0]);
        self.name(
            tile,
            items,
            #[inline(always)]
            move |item, i| f(item, run, i),
        );
    }

    pub fn entries(&self, tile: &Tile) -> Vec<usize> {
        let mut entries = vec![0; tile.len];
        self.name(tile, &mut entries, |entry, i| *entry = i);
        entries
    }

    pub fn read(&self, tile: &Tile, len: usize) -> Vec<F> {
        let mut values = vec![F(0); len];
        self.zip(tile, &mut values, |x, run, i| *x = run.get(i));
        values
    }

    pub fn write(&self, tile: &Tile, mut values: Vec<F>) {
        self.zip(tile, &mut values, |x, run, i| run.set(i, *x));
    }
}

impl View<'_> {
    /// Roughly how far in memory one step in a dim goes.
    fn step(&self, d: usize) -> i64 {
        self.strides[d].abs() + self.list.as_ref().map_or(0, |(list, stride)| list.step(d) * stride.abs())
    }

    pub fn own_dims(&self, dims: &[usize]) -> Vec<usize> {
        (0..dims.len()).map(|d| if self.depends_on(d) { dims[d] } else { dims[d].min(1) }).collect()
    }

    /// Calls visit(card, entry) for every entry that the view names.
    pub fn visit(&self, dims: &[usize], visit: impl Fn(usize, usize) + Sync) {
        let tiling = Tiling::new(&self.own_dims(dims), &[self], 1024);
        let walker = tiling.walker(self);
        tiling.for_each(|tile| walker.entries(tile).into_iter().for_each(|i| visit(tile.start[0], i)));
    }

    /// Whether the strides alone show that no entry is named twice.
    pub fn is_one_to_one(&self, dims: &[usize]) -> bool {
        let moving = (self.buffer.each as usize..dims.len()).filter(|&d| dims[d] > 1);
        let mut steps: Vec<_> = moving.map(|d| (self.strides[d].abs(), dims[d] as i64)).collect();
        steps.sort();
        let reach = steps.iter().try_fold(0, |reach, &(stride, n)| (stride > reach).then(|| reach + stride * (n - 1)));
        self.list.is_none() && reach.is_some()
    }
}
