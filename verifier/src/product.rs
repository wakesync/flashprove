// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A sum that multiplies many rows by one small matrix. Each entry of its output is then one inner product.

use crate::field::{F, Field, dots};
use crate::memory::View;
use crate::parallel::{GRAIN, parallel};

/// The sum's dims in three groups, fastest first. The card is among the rows.
pub struct Product<'a> {
    dims: &'a [usize],
    summed: Vec<usize>,
    columns: Vec<usize>,
    rows: Vec<usize>,
}

fn has_any(view: &View, group: &[usize]) -> bool {
    group.iter().any(|&d| view.depends_on(d))
}

impl<'a> Product<'a> {
    /// Takes as many columns as it can. No input may have both rows and columns.
    pub fn find(dims: &'a [usize], out: &View, inputs: &[View]) -> Option<Product<'a>> {
        if dims.iter().product::<usize>() < 1024 || inputs.iter().any(|x| x.list.is_some()) {
            return None;
        }
        let (mut kept, summed): (Vec<_>, Vec<_>) = (1..dims.len()).rev().partition(|&d| out.depends_on(d));
        kept.sort_by_key(|&d| out.strides[d].abs());
        let own = Vec::from_iter((0..dims.len()).map(|d| if summed.contains(&d) { 1 } else { dims[d] }));
        let cut =
            |n| Product { dims, summed: summed.clone(), columns: kept[..n].into(), rows: [&kept[n..], &[0]].concat() };
        (0..=kept.len()).map(cut).rfind(|it| {
            out.is_one_to_one(&own)
                && (16..=8192).contains(&(it.size(&it.summed) * it.size(&it.columns)))
                && !inputs.iter().any(|x| has_any(x, &it.rows) && has_any(x, &it.columns))
        })
    }

    fn size(&self, group: &[usize]) -> usize {
        group.iter().map(|&d| self.dims[d]).product()
    }

    /// Given an index, the factors' products along a group of dims.
    fn along<T: Field>(&self, group: &[usize], factors: &[&View]) -> impl Fn(&[usize]) -> Vec<T> + Sync {
        let patterns = Vec::from_iter(factors.iter().map(|x| x.pattern(self.dims, group)));
        move |index| {
            let mut values = vec![T::ONE; self.size(group)];
            for (k, (factor, pattern)) in factors.iter().zip(&patterns).enumerate() {
                let (run, first) = (factor.buffer.on(index[0]), factor.first(index));
                for (value, step) in values.iter_mut().zip(pattern) {
                    let x = run.get((first + step) as usize).into();
                    *value = if k == 0 { x } else { *value * x };
                }
            }
            values
        }
    }

    pub fn run<T: Field>(&self, out: &View, inputs: &[View], scale: T, add: bool) {
        let (left, right): (Vec<_>, Vec<_>) = inputs.iter().partition(|x| has_any(x, &self.rows));
        let (origin, inner) = (vec![0; self.dims.len()], [&self.summed[..], &self.columns].concat());
        let matrix: Vec<T> = self.along::<T>(&inner, &right)(&origin).into_iter().map(|x| scale * x).collect();
        let (row_at, pattern) = (self.along::<T>(&self.summed, &left), out.pattern(self.dims, &self.columns));
        parallel(self.size(&self.rows), 2 * GRAIN / matrix.len(), |numbers| {
            let (mut index, mut values) = (origin.clone(), Vec::new());
            for mut number in numbers {
                self.rows.iter().for_each(|&d| (index[d], number) = (number % self.dims[d], number / self.dims[d]));
                let (row, run, first) = (row_at(&index), out.buffer.on(index[0]), out.first(&index));
                match row[..] {
                    [x] => values.extend(matrix.iter().copied().map(x.times())),
                    _ => dots(&matrix, &row, &mut values),
                }
                for (x, step) in values.drain(..).zip(&pattern) {
                    let i = (first + step) as usize;
                    run.set(i, if add { x + run.get(i).into() } else { x });
                }
            }
        });
    }
}

impl View<'_> {
    /// The entry at an index, but for what a list adds.
    pub fn first(&self, index: &[usize]) -> i64 {
        self.strides.iter().zip(index).fold(self.offset, |x, (s, &i)| x + s * i as i64)
    }

    /// n entries along the dim that follows those of the index.
    pub fn along(&self, index: &[usize], n: usize) -> Vec<F> {
        let (run, first, step) = (self.buffer.on(index[0]), self.first(index), self.strides[index.len()]);
        let Some((list, by)) = &self.list else { return (0..n as i64).map(|i| run.get((first + step * i) as usize)).collect() };
        list.along(index, n).into_iter().zip(0..).map(|(x, i)| run.get((first + step * i + by * x.0 as i64) as usize)).collect()
    }

    /// How far its strides lead from there, at each index of some dims, fastest first.
    pub fn pattern(&self, dims: &[usize], group: &[usize]) -> Vec<i64> {
        group.iter().fold(vec![0], |table, &d| {
            let mut longer = Vec::with_capacity(table.len() * dims[d]);
            (0..dims[d] as i64).for_each(|i| longer.extend(table.iter().map(|x| x + i * self.strides[d])));
            longer
        })
    }
}
