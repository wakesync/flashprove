// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A tape in the making. A cell is an input, or a sum of products of two earlier cells.
//! Until all is compiled a sum is named by a hash of its gates, so equal sums share a cell whichever thread makes them.

use crate::field::{F, Field};
use crate::parallel::parallel;
use std::cell::RefCell;
use std::iter::{Product, Sum};
use std::ops::{Add, Mul, Range, Sub};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Cell(pub u64);

pub type Gate = [Cell; 2];

/// Inputs have the numbers below this one.
const SUMS: u64 = 1 << 28;
const MINUS_ONE: Cell = Cell(272);
const RECENT_BITS: u32 = 18;

#[derive(Default)]
pub struct Cells {
    gates: Vec<Gate>,
    ends: Vec<u32>,
    names: Vec<Cell>,
    /// For each sum, the first line that made it.
    pub lines: Vec<u32>,
}

/// The sums of the job at hand, and the latest with each hash, disguised by the job's number.
struct Desk {
    made: Cells,
    job: u64,
    recent: Vec<u64>,
}

thread_local!(static DESK: RefCell<Desk> = Desk { made: Cells::default(), job: 0, recent: vec![0; 1 << RECENT_BITS] }.into());

fn name(gates: &[Gate]) -> Cell {
    let mix = |h: u64, x: &Cell| {
        let wide = (h ^ x.0).wrapping_add(0x2545_f491_4f6c_dd1d) as u128 * 0x9e37_79b9_7f4a_7c15;
        wide as u64 ^ (wide >> 64) as u64
    };
    Cell(gates.as_flattened().iter().chain(&[Cell(gates.len() as u64)]).fold(0, mix) | 1 << 63)
}

fn find(gates: &[Gate]) -> Cell {
    let rest = |x| name(&[[Cell::ONE; 2], [MINUS_ONE, x]]);
    match *gates {
        [] => return Cell::ZERO,
        [[Cell::ONE, x]] => return x,
        [[Cell::ONE, x], [Cell::ONE, y]] if y == rest(x) || x == rest(y) => return Cell::ONE,
        _ => {}
    }
    let name = name(gates);
    DESK.with_borrow_mut(|Desk { made, job, recent }| {
        if std::mem::replace(&mut recent[name.0 as usize % (1 << RECENT_BITS)], name.0 ^ *job) != name.0 ^ *job {
            made.push(name, gates);
        }
    });
    name
}

/// The sums that this thread made since it was last asked. What it makes next doesn't depend on them.
pub fn made() -> Cells {
    DESK.with_borrow_mut(|desk| {
        desk.job += 1;
        std::mem::take(&mut desk.made)
    })
}

/// Work on pieces side by side, as if in turn.
pub fn abreast<T: Send + Sync>(n: usize, grain: usize, piece: impl Fn(Range<usize>) -> T + Sync) -> Vec<T> {
    let (mut all, pieces) = (made(), parallel(n, grain, |range| (piece(range), made())));
    let results = Vec::from_iter(pieces.into_iter().map(|(x, more)| {
        all.ends.extend(more.ends.iter().map(|end| end + all.gates.len() as u32));
        (x, all.gates.extend(more.gates), all.names.extend(more.names)).0
    }));
    made();
    DESK.with_borrow_mut(|desk| desk.made = all);
    results
}

impl Cells {
    fn push(&mut self, name: Cell, gates: &[Gate]) {
        self.gates.extend(gates);
        self.ends.push(self.gates.len().try_into().unwrap());
        self.names.push(name);
    }

    pub fn gates(&self, sum: usize) -> &[Gate] {
        &self.gates[if sum == 0 { 0 } else { self.ends[sum - 1] as usize }..self.ends[sum] as usize]
    }

    /// Numbers the sums that the outputs need, in the order of the jobs, each of which comes with its line.
    pub fn gather(mut jobs: Vec<(usize, Cells)>, outputs: &mut [Cell]) -> Cells {
        let names = Vec::from_iter(jobs.iter_mut().flat_map(|x| std::mem::take(&mut x.1.names)));
        let room = (2 * names.len() + 1).next_power_of_two();
        let table = Vec::from_iter((0..room).map(|_| AtomicU32::new(u32::MAX)));
        let slots = |name: Cell| ((name.0 >> 20) as usize..).map(|i| &table[i % room]);
        parallel(names.len(), 1 << 16, |range| {
            for i in range {
                let fits = |x: &&AtomicU32| {
                    x.compare_exchange(u32::MAX, i as u32, Relaxed, Relaxed)
                        .map_or_else(|j| names[j as usize] == names[i], |_| true)
                };
                slots(names[i]).find(fits).unwrap().fetch_min(i as u32, Relaxed);
            }
        });
        let first = |x: &mut Cell| {
            if x.0 >= SUMS {
                *x = Cell::of_sum(slots(*x).map(|i| i.load(Relaxed) as usize).find(|&i| names[i] == *x).unwrap());
            }
        };
        let pieces =
            Vec::from_iter(jobs.iter_mut().flat_map(|x| x.1.gates.chunks_mut(1 << 14)).map(std::sync::Mutex::new));
        parallel(pieces.len(), 16, |i| {
            pieces[i].iter().for_each(|x| x.lock().unwrap().as_flattened_mut().iter_mut().for_each(first))
        });
        outputs.iter_mut().for_each(first);
        let (mut number, mut i, mut all) = (vec![0u32; names.len()], names.len(), Cells::default());
        drop((table, names));
        outputs.iter().filter_map(|x| x.sum()).for_each(|j| number[j] = 1);
        for gates in jobs.iter().rev().flat_map(|(_, x)| (0..x.ends.len()).rev().map(|j| x.gates(j))) {
            i -= 1;
            if number[i] > 0 {
                gates.as_flattened().iter().filter_map(|x| x.sum()).for_each(|j| number[j] = 1);
            }
        }
        for (line, job) in jobs {
            for j in 0..job.ends.len() {
                if std::mem::replace(&mut number[i], all.ends.len() as u32) > 0 {
                    let (at, new) =
                        (all.gates.len(), |x: Cell| x.sum().map_or(x, |j| Cell::of_sum(number[j] as usize)));
                    all.gates.extend(job.gates(j).iter().map(|&[a, b]| [new(a.min(b)), new(a.max(b))]));
                    all.gates[at..].sort_unstable();
                    _ = (all.ends.push(all.gates.len().try_into().unwrap()), all.lines.push(line as u32));
                }
                i += 1;
            }
        }
        outputs.iter_mut().for_each(|x| *x = x.sum().map_or(*x, |j| Cell::of_sum(number[j] as usize)));
        all
    }
}

impl Cell {
    pub const ZERO: Cell = Cell(0);
    pub const ONE: Cell = Cell(1);

    pub fn input(i: usize) -> Cell {
        ensure!(i < SUMS as usize, "too many inputs");
        Cell(i as u64)
    }

    pub fn of_sum(i: usize) -> Cell {
        Cell(SUMS + i as u64)
    }

    /// Its number among gathered sums, unless it is an input.
    pub fn sum(self) -> Option<usize> {
        self.0.checked_sub(SUMS).map(|i| i as usize)
    }

    /// A name for a value that a job will find, so that others needn't wait.
    pub fn promised(job: usize) -> Cell {
        name(&[[Cell::ZERO, Cell(job as u64)]])
    }

    pub fn keep(self, value: Cell) {
        DESK.with_borrow_mut(|desk| desk.made.push(self, &[[Cell::ONE, value]]));
    }

    /// From the first inputs: the bytes, then 256^i and -256^i.
    pub fn constant(x: F) -> Cell {
        let (size, powers) = (x.0, 256).min(((F::ZERO - x).0, MINUS_ONE.0));
        let power = |i| if i == 256 { Cell::ONE } else { Cell(i) };
        Cell::dot(size.to_le_bytes().iter().zip(powers..).map(|(&byte, i)| [Cell(byte.into()), power(i)]))
    }

    pub fn dot(gates: impl IntoIterator<Item = Gate>) -> Cell {
        let mut gates = Vec::from_iter(gates.into_iter().map(|[a, b]| [a.min(b), a.max(b)]));
        gates.retain(|gate| gate[0] != Cell::ZERO);
        gates.sort_unstable();
        find(&gates)
    }
}

impl Add for Cell {
    type Output = Cell;
    fn add(self, other: Cell) -> Cell {
        Cell::dot([[Cell::ONE, self], [Cell::ONE, other]])
    }
}

impl Sub for Cell {
    type Output = Cell;
    fn sub(self, other: Cell) -> Cell {
        Cell::dot([[Cell::ONE, self], [MINUS_ONE, other]])
    }
}

impl Mul for Cell {
    type Output = Cell;
    fn mul(self, other: Cell) -> Cell {
        if self.min(other) == Cell::ZERO { Cell::ZERO } else { find(&[[self.min(other), self.max(other)]]) }
    }
}

impl Sum for Cell {
    fn sum<I: Iterator<Item = Cell>>(cells: I) -> Cell {
        Cell::dot(cells.map(|x| [Cell::ONE, x]))
    }
}

impl Product for Cell {
    fn product<I: Iterator<Item = Cell>>(cells: I) -> Cell {
        cells.fold(Cell::ONE, Mul::mul)
    }
}
