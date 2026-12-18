// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines matrix and transpose: the check matrix from its name, and its transpose on a vector (MATRIX.md, part I).

mod lanes;
mod rows;

use crate::Machine;
use crate::field::{Dot, F, Field, bits_for};
use crate::hash::{Strings, Tag, number};
use crate::json::Json;
use crate::lazy::{Block, Weight};
use crate::parallel::{GRAIN, parallel};
use lanes::{Digits, Halves, Long, SHOWN, Sixteen, TERMS, Table, Wide, long_dot, small_dot};
use std::array::from_fn;
use std::hint::select_unpredictable;
use std::iter::{once, repeat};
use std::num::Wrapping;
use std::ops::{Add, Range};

/// Places go in chunks, and slots in groups of about so many cubes, so that what both look up stays in the cache.
const CHUNK: usize = 1 << 13;
const CUBES: usize = 160;
const MOST_CUBES: usize = 256;

fn words(stream: Strings, range: Range<usize>) -> Vec<u64> {
    stream.items(range, 8, |x| number(x) as u64)
}

/// Where the items of each bin start, if they go by bin.
#[inline(always)]
fn bin_starts(bins: impl Iterator<Item = usize>, starts: &mut [u32]) {
    starts.fill(0);
    bins.for_each(|bin| starts[bin] = starts[bin].wrapping_add(1));
    starts.iter_mut().fold(0u32, |sum, x| sum.wrapping_add(std::mem::replace(x, sum)));
}

#[inline(always)]
fn put_in_bins(items: impl Iterator<Item = (usize, u64)>, next: &mut [u32], out: &mut [u64]) {
    items.for_each(|(bin, x)| (out[next[bin] as usize], next[bin]) = (x, next[bin].wrapping_add(1)));
}

/// The first step in sorting indices by keys, given numbers that ascend with the keys but for their lowest bit.
/// An entry has the number above 2 x the index + that bit. They are parted by their top bits.
#[inline(always)]
fn part(tops: impl ExactSizeIterator<Item = u32> + Clone) -> (Vec<u64>, Vec<u32>) {
    let (n, bits) = (tops.len(), bits_for(tops.len() / 3072).max(1));
    assert!(n < 1 << 31);
    let (mut parted, mut ends, bin) = (vec![0; n], vec![0; 1 << bits], |x| (x >> (32 - bits)) as usize);
    bin_starts(tops.clone().map(bin), &mut ends);
    let entry = |(x, i): (u32, u64)| (bin(x), x as u64 >> 1 << 33 | i << 1 | x as u64 % 2);
    put_in_bins(tops.zip(0..n as u64).map(entry), &mut ends, &mut parted);
    (parted, ends)
}

fn index(entry: u64) -> usize {
    entry as u32 as usize / 2
}

/// Lists the entries by ascending key, a part at a time. Keys are uniform, so a few more bits nearly sort them.
#[inline(always)]
fn sort((parted, ends): (Vec<u64>, Vec<u32>), key: impl Fn(usize) -> u64, mut visit: impl FnMut(&[u64])) {
    let first = bits_for(ends.len());
    let after = |a: u64, b: u64| (a >> 32).cmp(&(b >> 32)).then_with(|| key(index(a)).cmp(&key(index(b)))).is_gt();
    let (mut next, mut order, bin) = ([0; 1 << 12], vec![], |x: u64| (x << first >> (64 - 12)) as usize);
    for (&start, &end) in once(&0).chain(&ends).zip(&ends) {
        let part = &parted[start as usize..end as usize];
        order.resize(part.len() + 1, 0);
        bin_starts(part.iter().map(|&x| bin(x)), &mut next);
        put_in_bins(part.iter().map(|&x| (bin(x), x)), &mut next, &mut order[1..]);
        // Most pairs that are out of order are neighbours.
        let (mut most, mut done) = (0, 1);
        for i in 1..order.len() {
            (order[i - 1], most) = select_unpredictable(order[i] < most, (order[i], most), (most, order[i]));
        }
        order[part.len()] = most;
        while let Some(i) = order[done..].windows(2).position(|x| x[0] | u32::MAX as u64 >= x[1]) {
            done += i + 1;
            let i = (1..done).rev().take_while(|&i| after(order[i], order[done])).count();
            order[done - i..=done].rotate_right(1);
        }
        visit(&order[1..]);
    }
}

/// Adds to sums[q] the values whose index has bit q set, and returns the sum of all.
#[inline(always)]
fn fold<T: Copy + Add<Output = T>>(values: &mut [T], sums: &mut [T]) -> T {
    for q in (0..sums.len()).rev() {
        let (low, high) = values[..2 << q].split_at_mut(1 << q);
        sums[q] = high.iter().fold(sums[q], |x, &y| x + y);
        low.iter_mut().zip(high).for_each(|(x, y)| *x = *x + *y);
    }
    values[0]
}

/// The sum of t over the halves that hold an address is an entry for its five low bits, plus one for the others.
#[inline(always)]
fn cube_halves<T: Copy + From<F> + Add<Output = T>>(t: &[F], halves: &mut [T]) {
    let k = t.len() - 1;
    (halves[0], halves[1], halves[32]) = (t[k].into(), t[0].into(), F(0).into());
    for q in 1..k {
        let high = (q / 5).min(1);
        let (t, (without, with)) = (t[q].into(), halves[high * 32..].split_at_mut(1 << (q - 5 * high)));
        with.iter_mut().zip(without).for_each(|(x, y)| *x = *y + t);
    }
}

/// log2 of a cube's entries among the halves.
fn room_bits(k: usize) -> usize {
    6 + k / 11
}

/// A run of slots.
struct Group {
    cubes: Range<usize>,
    /// In order, each as 4 x its number in its chunk + 2 x its flip.
    places: Vec<u16>,
    /// For each, 4 x the numbers of its two entries among the halves, which have 64 or 128 for each cube.
    seats: Vec<[u16; 2]>,
    /// Where the places of each chunk start.
    starts: Vec<u32>,
    /// Only in dealing 1.
    crowds: Vec<(u32, usize, u32)>,
}

struct Dealing {
    k: usize,
    /// A shuffled dealing has groups, and the other keeps its flips.
    groups: Vec<Group>,
    flips: Vec<bool>,
    /// For each first sum, its block and its 16 coefficients.
    mix: Vec<(u32, [i16; 16])>,
    /// The check sums of a row of zeros, less 2^(W-1).
    zero_row: Vec<[i64; 16]>,
}

/// A dealing's k and the size of its blocks.
fn read_shape(json: &Json, slots: usize) -> (usize, usize) {
    let (k, block) = (json.only("k block")["k"].size(), json["block"].size());
    ensure!((5..=11).contains(&k) && slots.is_multiple_of(1 << k), "the cubes are of a wrong size");
    ensure!(block > 0 && block.is_multiple_of(4), "the blocks are of a wrong size");
    (k, block)
}

impl Group {
    /// How many of its places come before this one.
    #[inline(always)]
    fn before(&self, x: usize) -> usize {
        let run = &self.places[self.starts[x / CHUNK] as usize..self.starts[x.div_ceil(CHUNK)] as usize];
        self.starts[x / CHUNK] as usize + run.partition_point(|&place| (place as usize) < x % CHUNK * 4)
    }

    /// A cube of dealing 0 and one of these which share four places, or one if another group may have more of it.
    fn crowds(&self, k: usize, own: usize) -> Vec<(u32, usize, u32)> {
        let (mut found, mut counts, mut report) = (vec![], [(0, 0); 256], [4; 256]);
        (report[0], report[self.cubes.len().max(1) - 1]) = (1, 1);
        for (chunk, run) in (0u32..).zip(self.starts.windows(2).map(|x| x[0] as usize..x[1] as usize)) {
            let mut run = self.places[run.clone()].iter().zip(&self.seats[run]);
            let mut count = |(&x, seat): (&u16, &[u16; 2])| {
                let (first, second) =
                    ((chunk << CHUNK.ilog2() | x as u32 / 4) >> (k % 32), seat[0] as usize / 4 >> room_bits(own));
                let (last, count) = counts[second];
                counts[second] = (first, select_unpredictable(last == first, count, 0u32).wrapping_add(1));
                (counts[second].1 >= report[second]).then_some((first, second))
            };
            while let Some((first, second)) = run.find_map(&mut count) {
                found.push((first, self.cubes.start + second, report[second]));
            }
        }
        found
    }

    /// Adds to each block's sum its table x this dealing's share of K zeta.
    fn weigh(&self, halves: &Halves<Digits>, blocks: &[(Block, F)], table: &[F], sums: &mut [Long]) {
        let (mut last, mut ends, mut places) = ((0, 0), [0; 16], [0; SHOWN]);
        for (blocks, sums) in blocks.chunks(16).zip(sums.chunks_mut(16)) {
            ends.iter_mut().zip(blocks).for_each(|(end, x)| *end = self.before(x.0.end));
            for ((&(Block { start, end, at }, _), to), sum) in blocks.iter().zip(ends).zip(sums) {
                let table: &Table = table[2 * at..].first_chunk().unwrap();
                let from = if last.0 == start { last.1 } else { self.before(start) };
                for from in (from..to).step_by(TERMS) {
                    // A block is no longer than a chunk, so a place's distance from its start can be taken modulo that.
                    let distance = |x: &u16| x.wrapping_sub((4 * start) as u16) % (4 * CHUNK) as u16;
                    places.iter_mut().zip(&self.places[from..][..SHOWN]).for_each(|(x, y)| *x = distance(y));
                    *sum =
                        *sum + long_dot(to - from, table, halves, &places, self.seats[from..].first_chunk().unwrap());
                }
                last = (end, to);
            }
        }
    }
}

/// Runs through the groups of all dealings, each with its halves. A few at a time share a result.
fn with_halves<'a, H: Copy + From<F> + Add<Output = H>, T: Send + Sync>(
    dealings: &'a [Dealing],
    t: &[Vec<F>],
    fresh: impl Fn(&[&Group]) -> T + Sync,
    job: impl Fn(&'a Group, &Halves<H>, &mut T) + Sync,
) -> Vec<T> {
    let groups =
        Vec::from_iter(dealings.iter().zip(t).flat_map(|(x, t)| x.groups.iter().map(move |y| (y, x.k + 1, t))));
    parallel(groups.len(), 12, |few| {
        let mut room = vec![F(0).into(); 64 * MOST_CUBES + 1];
        let mut result = fresh(&Vec::from_iter(groups[few.clone()].iter().map(|x| x.0)));
        for &(group, n, t) in &groups[few] {
            let t = t[n * group.cubes.start..n * group.cubes.end].chunks(n);
            t.zip(room.chunks_mut(1 << room_bits(n - 1))).for_each(|(t, halves)| cube_halves(t, halves));
            job(group, room.first_chunk().unwrap(), &mut result);
        }
        result
    })
}

/// The sum over the blocks of scale x table x K zeta.
fn weigh(dealings: &[Dealing], t: &[Vec<F>], blocks: &[(Block, F)], table: &[[F; 2]]) -> F {
    // A sum takes at most 12 + 2 CHUNK / TERMS long_dots.
    let fresh = |_: &[&Group]| vec![Long::from(F(0)); blocks.len()];
    let sums = with_halves(dealings, t, fresh, |x, halves, sums| x.weigh(halves, blocks, table.as_flattened(), sums));
    let share = |b: usize| dealings[0].weigh(&t[0], blocks[b].0, table) + sums.iter().map(|x| F::from(x[b])).sum();
    parallel(blocks.len(), 32, |b| b.map(|b| blocks[b].1 * share(b)).sum()).into_iter().sum()
}

/// K zeta on some runs of places, each within a chunk.
fn entries(dealings: &[Dealing], t: &[Vec<F>], runs: &[Range<usize>], write: impl Fn(usize, &[F]) + Sync) {
    let signed = |flip, x| select_unpredictable(flip, F(0) - x, x);
    // A few groups' places and shares by run, and where those of each run end.
    let fresh = |groups: &[&Group]| {
        let count = |run: &Range<_>| groups.iter().map(|x| x.before(run.end) - x.before(run.start)).sum::<usize>();
        let mut n = 0;
        let starts = Vec::from_iter(runs.iter().map(|run| (n, n += count(run)).0));
        (vec![0; n], vec![F(0); n], starts)
    };
    let shares = with_halves(dealings, t, fresh, |group, halves: &Halves<F>, (places, shares, next)| {
        for (run, next) in runs.iter().zip(next) {
            let run = group.before(run.start)..group.before(run.end);
            places[*next..][..run.len()].copy_from_slice(&group.places[run.clone()]);
            for ((share, x), &[a, b]) in shares[*next..].iter_mut().zip(&places[*next..]).zip(&group.seats[run.clone()])
            {
                *share = signed(x & 2 != 0, halves[a as usize / 4] + halves[b as usize / 4]);
            }
            *next += run.len();
        }
    });
    parallel(runs.len(), 1, |Range { start: i, .. }| {
        let (k, mut halves, mut sums) = (dealings[0].k, [[F(0); 64]; 2], vec![F(0); CHUNK]);
        let sums: &mut [F; CHUNK] = sums.first_chunk_mut().unwrap();
        for row in runs[i].start / 32..runs[i].end.div_ceil(32) {
            let (cube, high) = (row >> (k - 5), row % (1 << (k - 5)));
            if row == runs[i].start / 32 || high == 0 {
                cube_halves(&t[0][(k + 1) * cube..][..k + 1], &mut halves[0]);
                halves[1] = halves[0].map(|x| F(0) - x);
            }
            let row = sums[32 * row % CHUNK..].iter_mut().zip(&dealings[0].flips[32 * row..]).zip(0..32);
            row.for_each(|((x, &flip), low)| *x = halves[flip as usize][low] + halves[flip as usize][32 + high % 32]);
        }
        for (places, shares, ends) in &shares {
            let run = if i == 0 { 0 } else { ends[i - 1] }..ends[i];
            for (&x, &share) in places[run.clone()].iter().zip(&shares[run]) {
                sums[x as usize / 4 % CHUNK] = sums[x as usize / 4 % CHUNK] + share;
            }
        }
        write(i, &sums[runs[i].start % CHUNK..][..runs[i].len()]);
    });
}

/// The groups, and the flips by slot.
fn shuffle(stream: Strings, slots: usize, k: usize, watched: Option<usize>) -> (Vec<Group>, Vec<Vec<bool>>) {
    let count = slots.div_ceil(CUBES << k.min(10));
    // Each run of places is parted by group. Below its group a key's multiple has what orders it there.
    let parts = parallel(slots, 4 * CHUNK, |places| {
        let (keys, times) = (words(stream, places), |key| key as u128 * count as u128);
        let (mut next, mut parted, mut starts) = (vec![0; count], vec![0; keys.len()], vec![]);
        bin_starts(keys.iter().map(|&key| (times(key) >> 64) as usize), &mut next);
        for keys in keys.chunks(CHUNK) {
            starts.extend(&next);
            let mark = |(x, &key): (usize, _)| times(key) as u64 >> 16 << 16 | (x as u64) << 2 | key % 2 * 2;
            put_in_bins(
                keys.iter().enumerate().map(|x| ((times(*x.1) >> 64) as usize, mark(x))),
                &mut next,
                &mut parted,
            );
        }
        (parted, starts, next)
    });
    let mut firsts = vec![0];
    (0..count).for_each(|g| firsts.push(firsts[g] + parts.iter().map(|x| (x.2[g] - x.1[g]) as usize).sum::<usize>()));
    let groups = parallel(count, 1, |Range { start: g, .. }| {
        let (first, n) = (firsts[g], firsts[g + 1] - firsts[g]);
        let cubes = first >> k..(first + n).div_ceil(1 << k);
        ensure!(cubes.len() << room_bits(k) <= 64 * MOST_CUBES, "the keys are not uniform");
        // The seats first hold what orders the places.
        let (mut places, mut seats) = (Vec::with_capacity(n + SHOWN), Vec::with_capacity(n + SHOWN));
        let (mut starts, mut flips) = (Vec::with_capacity(slots / CHUNK + 2), Vec::with_capacity(n));
        for (parted, chunks, ends) in &parts {
            starts.extend(chunks[g..].iter().step_by(count).map(|start| places.len() as u32 + start - chunks[g]));
            let run = &parted[chunks[g] as usize..ends[g] as usize];
            places.extend(run.iter().map(|&x| x as u16));
            seats.extend(run.iter().map(|&x| [(x >> 33 << 1 | x / 2 % 2) as u16, (x >> 48) as u16]));
        }
        let parted = part(seats.iter().map(|x| x[0] as u32 | (x[1] as u32) << 16));
        starts.push(n as u32);
        places.extend([0; SHOWN]);
        seats.extend([[0; 2]; SHOWN]);
        let place = |i| (starts.partition_point(|&x| x as usize <= i) - 1) * CHUNK + places[i] as usize / 4;
        let seat = |order: &[u64]| {
            let (k, slot) = (k % 32, (first % (1 << k) + flips.len()) as u32);
            for (&x, slot) in order.iter().zip(slot..slot + order.len() as u32) {
                let (cube, address) = (slot >> k << (2 + room_bits(k as usize)), slot & !(!0 << k));
                seats[index(x)] = [cube | address % 32 * 4, cube + 128 + address / 32 * 4].map(|x| x as u16);
            }
            flips.extend(order.iter().map(|x| x % 2 == 1));
        };
        sort(parted, |i| words(stream, place(i)..place(i) + 1)[0], seat);
        let group = Group { cubes, places, seats, starts, crowds: vec![] };
        (Group { crowds: watched.map_or(vec![], |first| group.crowds(first, k)), ..group }, flips)
    });
    groups.into_iter().unzip()
}

impl Dealing {
    fn new(stream: Strings, slots: usize, range: usize, shapes: [(usize, usize); 3], j: usize) -> Dealing {
        let (k, block) = shapes[j];
        let (groups, flips) = if j > 0 {
            shuffle(stream, slots, k, (j == 1).then_some(shapes[0].0))
        } else {
            (vec![], parallel(slots, GRAIN, |places| stream.items(places, 8, |key| key[0] % 2 == 1)))
        };
        let first_sums = |cube: &[bool]| {
            let (mut counts, mut sums) = ([Wrapping(0); 1 << 11], [Wrapping(0); 12]);
            counts.iter_mut().zip(cube).for_each(|(x, &flip)| x.0 = flip as i16);
            sums[k] = fold(&mut counts, &mut sums[..k]) - sums[0];
            sums.into_iter().take(k + 1).map(|x| x.0 - (1 << (k - 2)))
        };
        let flips = flips.concat();
        let first_sums = Vec::from_iter(flips.chunks(1 << k).flat_map(first_sums));
        let blocks = first_sums.len().div_ceil(block);
        let (mut mix, mut zero_row) = (vec![(0, [0; 16]); first_sums.len()], vec![[0i64; 16]; blocks]);
        // For 16-bit numbers this reciprocal gives the exact quotient.
        let (padded, range, reciprocal) = (blocks * block, range as u64, (1u64 << 24).div_ceil(range as u64));
        let coefficient = |x: &[u8; 2]| {
            let x = u16::from_le_bytes(*x) as u64;
            x.wrapping_sub((x.wrapping_mul(reciprocal) >> 24).wrapping_mul(range)).wrapping_sub(range / 2) as i16
        };
        let sixteen = |x: &[u8]| x.as_chunks().0.first_chunk().unwrap().each_ref().map(coefficient);
        let a = stream.skip((slots + padded) / 4).items(0..padded, 32, sixteen);
        let (keys, mut a) = (words(stream, slots..slots + padded), a.iter().enumerate());
        let put = |order: &[u64]| {
            for (&f, (i, &a)) in order.iter().zip(&mut a).filter(|x| index(*x.0) < first_sums.len()) {
                mix[index(f)] = ((i / block) as u32, a);
                let share = |l: usize| a[l] as i64 * first_sums[index(f)] as i64;
                zero_row[i / block] = from_fn(|l| zero_row[i / block][l].wrapping_add(share(l)));
            }
        };
        sort(part(keys.iter().map(|x| (x >> 32) as u32)), |f| keys[f], put);
        Dealing { k, groups, flips: if j > 0 { vec![] } else { flips }, mix, zero_row }
    }

    /// Some places of a chunk, by their numbers there, and their cubes.
    fn cubes(&self, places: &Range<usize>) -> impl Iterator<Item = (u16, usize)> {
        let run = |x: &Group| x.before(places.start)..x.before(places.end);
        self.groups.iter().flat_map(move |x| {
            run(x).map(|i| (x.places[i] / 4, x.cubes.start + (x.seats[i][0] as usize / 4 >> room_bits(self.k))))
        })
    }

    /// The values t.
    fn unmix(&self, zeta: &[F]) -> Vec<F> {
        let zeta = Vec::from_iter(zeta.as_chunks().0.iter().map(|&x| Sixteen::from(x)));
        self.mix.iter().map(|(block, a)| small_dot(a, &zeta[*block as usize])).collect()
    }

    /// The sum over a block of its table x this dealing's share of K zeta, if it isn't shuffled.
    fn weigh(&self, t: &[F], Block { start, end, at }: Block, table: &[[F; 2]]) -> F {
        let (k, mut sum, zero) = (self.k, Dot::default(), Wide::from(F(0)));
        for cube in start >> k..end.div_ceil(1 << k) {
            let (from, to) = (start.max(cube << k), end.min(cube + 1 << k));
            let (mut eights, mut low, mut high) = ([zero; 128], [zero; 3], [zero; 7]);
            let (pairs, flips) = (table[at + from / 8 * 8 - start..].as_chunks::<8>().0, self.flips.as_chunks::<8>().0);
            for (x, pairs) in (from / 8..to.div_ceil(8)).zip(pairs) {
                let mut values: [Wide; 8] = from_fn(|i| pairs[i][flips[x][i] as usize].into());
                if 8 * x < from || 8 * x + 8 > to {
                    values = from_fn(|i| if (from..to).contains(&(8 * x + i)) { values[i] } else { zero });
                }
                eights[x % (1 << (k - 3)) % 128] = fold(&mut values, &mut low);
            }
            let clear = F::from(fold(&mut eights, &mut high[..k - 3])) - low[0].into();
            let halves = low.into_iter().chain(high).take(k).map(F::from).chain([clear]);
            halves.zip(&t[(k + 1) * cube..]).for_each(|(x, &t)| sum.add(x, t));
        }
        sum.value()
    }
}

/// Whether four places share their cube in all dealings. Few cubes of the first have four in one of the second.
fn is_crowded(dealings: &[Dealing]) -> bool {
    let mut found = Vec::from_iter(dealings[1].groups.iter().flat_map(|x| &x.crowds).copied());
    found.sort_unstable();
    let pairs = found.chunk_by(|a, b| a == b).filter(|same| same.len() as u32 * same[0].2 >= 4);
    pairs.map(|same| same[0]).any(|(first, second, _)| {
        let places = (first as usize) << dealings[0].k..first as usize + 1 << dealings[0].k;
        let shared = Vec::from_iter(dealings[1].cubes(&places).filter(|x| x.1 == second).map(|x| x.0));
        let mut third = Vec::from_iter(dealings[2].cubes(&places).filter(|x| shared.contains(&x.0)).map(|x| x.1));
        third.sort_unstable();
        third.windows(4).any(|four| four[0] == four[3])
    })
}

pub struct Matrix {
    dealings: Vec<Dealing>,
    width: usize,
}

impl Machine {
    pub fn matrix(&mut self, line: &Json) {
        let (slots, range, width) = (line["slots"].size(), line["range"].size(), line["width"].size());
        let fits = (1..=1 << 26).contains(&slots) && (2..=256).contains(&range) && (1..=31).contains(&width);
        ensure!(fits && line["dealings"].list().len() == 3, "the matrix is of a wrong size");
        let shapes = [0, 1, 2].map(|j| read_shape(&line["dealings"].list()[j], slots));
        ensure!(shapes[0].0 <= 10, "the first cubes are too large");
        let lengths = shapes.map(|(k, block)| (8 * slots + 40 * ((k + 1) * (slots >> k)).next_multiple_of(block)) / 32);
        let before = |dealings| lengths.iter().cycle().take(dealings).sum();
        let side = line["fixed"].size();
        ensure!(side < 2 && shapes.iter().all(|x| x.1 < 1 << 32), "the matrix has no name");
        let words = [(slots, range)].into_iter().chain(shapes).flat_map(|(a, b)| [a as u32, b as u32]);
        let name = Vec::from_iter(words.flat_map(u32::to_le_bytes));
        let strings = Strings { seed: name.try_into().unwrap(), first: side * before(3 * 8), tag: Tag::Matrix };
        let deal = |a: usize| {
            parallel(3, 1, |Range { start: j, .. }| {
                Dealing::new(strings.skip(before(3 * a + j)), slots, range, shapes, j)
            })
        };
        let dealings = (0..7).map(deal).find(|dealings| !is_crowded(dealings)).unwrap_or_else(|| deal(7));
        unsafe { self.matrices.insert(self.memory.buffer(&line["out"], "matrix").name, Matrix { dealings, width }) };
    }

    /// A card, a range of its entries, and the first place that goes there.
    fn shards(&self, line: &Json) -> Vec<(usize, Range<usize>, usize)> {
        let (cards, out, mut before) = (self.memory.cards, self.memory.spot(&line["out"], "field"), 0);
        let tables = pieces(line).into_iter().map(|n| {
            before += n;
            (n / cards, before - n)
        });
        let start = |card, before| (out.offset + out.strides[0] * card as i64) as usize + before / cards;
        let shard = |card, (n, before)| (card, start(card, before)..start(card, before) + n, before + card * n);
        tables.flat_map(|table| (0..cards).map(move |card| shard(card, table))).collect()
    }

    /// Sets the constant, and returns each dealing's t.
    pub fn untangle(&self, line: &Json) -> Vec<Vec<F>> {
        let Some(matrix) = self.matrices.get(line["matrix"].text()) else { reject!("the matrix was not drawn") };
        let tables = pieces(line);
        let divide = tables.iter().all(|n| n.is_multiple_of(self.memory.cards));
        ensure!(divide, "a table's places don't divide among the cards");
        ensure!(
            tables.iter().sum::<usize>() <= matrix.dealings[0].flips.len(),
            "the tables have more places than the matrix"
        );
        let d = matrix.dealings.iter().flat_map(|x| x.zero_row.as_flattened());
        let d = Vec::from_iter(d.map(|x| F::signed(x + (1 << (matrix.width - 1)))));
        let zeta = self.memory.shared(&line["zeta"], d.len()).read();
        self.memory.shared(&line["constant"], 1).set(0, F::dot(&d, &zeta));
        let mut rest = &zeta[..];
        let parts = Vec::from_iter(matrix.dealings.iter().map(|x| rest.split_off(..16 * x.zero_row.len()).unwrap()));
        parallel(3, 1, |j| matrix.dealings[j.start].unmix(parts[j.start]))
    }

    /// Writes those entries of K zeta that lie in some ranges, which don't overlap.
    pub fn lay_out(&self, line: &Json, t: &[Vec<F>], wanted: &[Range<usize>]) {
        let (dealings, out) = (&self.matrices[line["matrix"].text()].dealings, self.memory.spot(&line["out"], "field"));
        let mut pieces = Vec::new();
        for ((card, Range { start, end }, first), wanted) in
            self.shards(line).into_iter().flat_map(|x| repeat(x).zip(wanted))
        {
            let [from, to] = [wanted.start, wanted.end].map(|i| first + i.clamp(start, end) - start);
            let piece = |chunk| from.max(chunk * CHUNK)..to.min((chunk + 1) * CHUNK);
            let some = (from / CHUNK..to.div_ceil(CHUNK)).map(piece).filter(|piece| !piece.is_empty());
            pieces.extend(some.map(|piece| ((out.buffer.on(card), start + piece.start - first), piece)));
        }
        for pieces in pieces.chunks(256) {
            let (outs, pieces): (Vec<_>, Vec<_>) = pieces.iter().cloned().unzip();
            entries(dealings, t, &pieces, |i, values| outs[i].0.write(outs[i].1, values.iter().copied()));
        }
    }

    pub fn transpose(&self, line: &Json) {
        let places = line["places"].list().iter().map(Json::size).sum::<usize>();
        self.memory.own_runs(&line["out"], places / self.memory.cards);
        self.lay_out(line, &self.untangle(line), &[0..usize::MAX]);
    }

    /// The sum of K zeta's entries under a weight.
    pub fn weigh_transpose(&self, line: &Json, t: &[Vec<F>], weight: &Weight<impl Field>) -> F {
        // The table has both signs, and room on both sides.
        let (mut blocks, mut table) = (Vec::new(), vec![[F(0); 2]; 8]);
        table.extend(weight.table.iter().map(|&x| [x.into(), F(0) - x.into()]));
        table.resize(table.len() + size_of::<Table>() / 32 + 1, [F(0); 2]);
        for (card, entries, first) in self.shards(line) {
            for (b, Block { start, end, at }) in weight.within(entries.clone()) {
                assert!(end - start <= CHUNK);
                let scale = weight.scales(b)[card % weight.scales(b).len()];
                blocks.push((Block { start: first + start, end: first + end, at: at + 8 }, scale.into()));
            }
        }
        let dealings = &self.matrices[line["matrix"].text()].dealings;
        blocks.chunks(1 << 13).map(|blocks| weigh(dealings, t, blocks, &table)).sum()
    }
}

/// The pieces of a transpose's places, of which each card gets an equal run.
fn pieces(line: &Json) -> Vec<usize> {
    let cut = |n: usize| {
        let block = line["block"].size();
        ensure!(block > 0 && n.is_multiple_of(block), "the places are no whole blocks");
        std::iter::repeat_n(block, n / block)
    };
    line["places"].list().iter().map(Json::size).flat_map(cut).collect()
}

/// Against MATRIX.md read plainly.
#[test]
fn plain() {
    let mut seen = [0; 2];
    for (seed, (slots, ks)) in (0..).zip(
        [(1024, [6, 5, 5]), (1 << 16, [8, 5, 10]), (50176, [10, 6, 9]), (10240, [9, 5, 10]), (1 << 18, [7, 11, 11])]
            .repeat(6),
    ) {
        let stream = |j: usize| Strings { seed: [seed; 32], first: j << 20, tag: Tag::String };
        let (range, block, element) = (2 + 127 * seed as usize % 255, 12, |i| stream(3).coins::<F>(i..i + 1)[0]);
        let dealings = [0, 1, 2].map(|j| Dealing::new(stream(j), slots, range, ks.map(|k| (k, block)), j));
        let (mut t, mut cubes, mut whole) = (vec![], vec![[0; 3]; slots], vec![F(0); slots]);
        for (j, k) in ks.into_iter().enumerate() {
            let padded = ((k + 1) * slots >> k).next_multiple_of(block);
            let keys = words(stream(j), 0..slots + padded);
            let [mut places, mut sums] = [0..slots, slots..slots + padded].map(Vec::from_iter);
            places.sort_by_key(|&x| keys[x] * (j > 0) as u64);
            sums.sort_by_key(|&f| keys[f]);
            let (zeta, mut own) = (stream(4 + j).coins(0..padded / block * 16), vec![F(0); padded]);
            let a = |x: &[u8]| F::signed(number(x) as i64 % range as i64 - range as i64 / 2);
            let a = stream(j).items(4 * keys.len()..4 * keys.len() + 16 * padded, 2, a);
            (0..padded).for_each(|i| own[sums[i] - slots] = F::dot(&a[16 * i..][..16], &zeta[i / block * 16..]));
            own.truncate((k + 1) * slots >> k);
            let mut constant = F(0) - F(1 << (k - 2)) * own.iter().copied().sum();
            for (slot, x) in places.into_iter().enumerate() {
                let halves = (0..=k).filter(|&q| if q < k { slot >> q & 1 == 1 } else { slot % 2 == 0 });
                let (sum, flip) = (halves.map(|q| own[(slot >> k) * (k + 1) + q]).sum(), F(keys[x] as u128 % 2));
                (whole[x], constant, cubes[x][j]) =
                    (whole[x] + (F(1) - flip - flip) * sum, constant + flip * sum, slot >> k);
            }
            let d = Vec::from_iter(dealings[j].zero_row.as_flattened().iter().map(|&x| F::signed(x)));
            assert!(dealings[j].unmix(&zeta) == own && F::dot(&d, &zeta) == constant);
            t.push(own);
        }
        cubes.sort();
        assert_eq!(is_crowded(&dealings), cubes.windows(4).any(|x| x[0] == x[3]));
        seen[is_crowded(&dealings) as usize] += 1;
        let runs = [3..4, 37..1000, slots - 1000..slots, 0..slots.min(CHUNK)];
        entries(&dealings, &t, &runs, |i, values| assert!(values == &whole[runs[i].clone()]));
        let table = Vec::from_iter((0..3 * CHUNK).map(|i| [element(i % 9001), F(0) - element(i % 9001)]));
        let block = |(start, end, at)| (Block { start, end, at }, element(at + 9001));
        let blocks = [(1, 2, 8), (2, 333, 77), (333, slots.min(333 + CHUNK), 9), (slots - 5, slots, 500)].map(block);
        let share = |x: Block| (x.start..x.end).map(|i| whole[i] * table[x.at + i - x.start][0]).sum();
        assert!(weigh(&dealings, &t, &blocks, &table) == blocks.iter().map(|x| x.1 * share(x.0)).sum());
    }
    assert!(seen[0] > 1 && seen[1] > 1, "{seen:?}");
}
