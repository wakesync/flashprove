// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The line weighindex: the index's true rows at two points, from a matrix or a file (MACHINE.md, sections 13 and 17).

use super::{CHUNK, Dealing, room_bits};
use crate::Machine;
use crate::field::{F, Field, bits_for};
use crate::json::Json;
use crate::parallel::parallel;
use std::ops::Range;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// Entries go in pieces, each with sums of its own.
const PIECE: usize = 1 << 16;

/// Where a tensor lies in a card's runs of the rows.
struct Tensor<'a> {
    powers: &'a [[F; 2]],
    row: usize,
    first: usize,
    len: usize,
    pitch: usize,
}

type Sums = [[F; 2]];

impl Tensor<'_> {
    #[inline(always)]
    fn add(&self, sums: &mut Sums, i: usize, j: usize, times: impl Fn(F) -> F) {
        let x = self.first + i * self.pitch + j;
        let (sum, [a, b]) = (&mut sums[self.row + x / self.len], self.powers[x % self.len]);
        *sum = [sum[0] + times(a), sum[1] + times(b)];
    }

    /// One plane for each digit of the number, from this row on. With several parts the last digit is the part.
    #[inline(always)]
    fn spell(&self, sums: &mut Sums, mut row: usize, j: usize, mut number: usize, part: Option<usize>, bits: &[usize]) {
        for (d, &n) in bits.iter().enumerate() {
            number = part.filter(|_| d + 1 == bits.len()).unwrap_or(number);
            self.add(sums, row + number % (1 << n), j, |w| w);
            (number, row) = (number >> n, row + (1 << n));
        }
    }
}

fn sizes(json: &Json) -> Vec<usize> {
    json.list().iter().map(Json::size).collect()
}

fn planes(bits: &[usize]) -> usize {
    bits.iter().map(|n| 1 << n).sum()
}

impl Dealing {
    /// For each place, 2 x its slot + its flip.
    fn slots(&self, places: usize) -> Vec<AtomicU32> {
        let all = Vec::from_iter((0..places).map(|_| AtomicU32::new(0)));
        parallel(self.groups.len(), 1, |g| {
            let (group, bits) = (&self.groups[g.start], room_bits(self.k));
            for (chunk, run) in group.starts.windows(2).enumerate() {
                for i in run[0] as usize..run[1] as usize {
                    let (x, [low, high]) = (group.places[i] as usize, group.seats[i].map(|x| x as usize / 4));
                    let address = low % 32 + 32 * (high % (1 << bits) - 32);
                    let slot = (group.cubes.start + (low >> bits)) << self.k | address;
                    all[chunk * CHUNK + x / 4].store((2 * slot + x / 2 % 2) as u32, Relaxed);
                }
            }
        });
        all
    }
}

impl Machine {
    pub fn weigh_index(&self, line: &Json) {
        let (cards, rows, len) = (self.memory.cards, line["rows"].size(), line["len"].size());
        let (outs, z) = (self.memory.own_runs(&line["out"], 2 * rows), self.memory.shared(&line["z"], 2).read());
        ensure!(len <= 1 << 27, "the rows are too long");
        let powers = parallel(len, PIECE, |i| {
            let next = |x: &[F; 2]| Some([x[0] * z[0], x[1] * z[1]]);
            let first = [z[0].pow(i.start as u128), z[1].pow(i.start as u128)];
            Vec::from_iter(std::iter::successors(Some(first), next).take(i.len()))
        })
        .concat();
        // Tensor t has so many rows and columns on each card. The work takes a card and some columns.
        let weigh = |t: usize,
                     height: usize,
                     columns: usize,
                     work: &(dyn Fn(&Tensor, &mut Sums, usize, Range<usize>) + Sync)| {
            let json = line["tensors"].list()[t].only("row first len pitch");
            let [row, first, own, pitch] = ["row", "first", "len", "pitch"].map(|key| json[key].size());
            let fits = (1..=len).contains(&own) && columns <= pitch;
            ensure!(fits && row + (first + height * pitch).div_ceil(own) <= cards * rows, "a tensor leaves the rows");
            let (tensor, pieces) = (Tensor { powers: &powers, row, first, len: own, pitch }, columns.div_ceil(PIECE));
            let found = parallel(cards * pieces, 1, |Range { start: i, .. }| {
                let (mut sums, from) = (vec![[F(0); 2]; cards * rows], i % pieces * PIECE);
                work(&tensor, &mut sums, i / pieces, from..columns.min(from + PIECE));
                sums
            });
            for (card, found) in found.chunks(pieces.max(1)).enumerate() {
                for (point, r) in (0..2).flat_map(|point| (0..cards * rows).map(move |r| (point, r))) {
                    let (out, at) = (outs[r / rows], 2 * (r % rows) + point);
                    let sum = found.iter().map(|x| x[r][point]).sum::<F>();
                    out.set(at, out.get(at) + sum * z[point].pow((card * len) as u128));
                }
            }
        };
        if let Some(name) = line.get("file") {
            let (gates, bits) = (line["gates"].size(), sizes(&line["bits"]));
            ensure!(
                self.header["taped"].list()[0]["files"].list() == std::slice::from_ref(name),
                "the index has another circuit"
            );
            ensure!(line["tensors"].list().len() == 1, "a circuit has one tensor");
            let file = self.tape_file(name, gates).as_chunks().0;
            return weigh(0, planes(&bits), 2 * gates, &|digits, sums, card, own| {
                own.for_each(|j| {
                    digits.spell(sums, 0, j, u32::from_le_bytes(file[2 * gates * card + j]) as usize, None, &bits)
                })
            });
        }
        if let Some(name) = line.get("bytes") {
            let (height, width) = (line["height"].size(), line["width"].size());
            let whole = line["tensors"].list().len() == 1 && (height * width).is_multiple_of(8);
            ensure!(whole, "a file has one tensor");
            let named = |x: &Json| x.list()[1] == *name && [x.list()[2].size(), x.list()[3].size()] == [height, width];
            ensure!(self.header["taped"].list()[0]["listed"].list().iter().any(named), "the description names another file");
            let file = self.tape_file(name, height * width / 8);
            return weigh(0, height, width, &|bytes, sums, card, own| {
                for (i, j) in (0..height).flat_map(|i| own.clone().map(move |j| (i, j))) {
                    let x = file[(card * height + i) * width + j] as i8;
                    let size = F(x.unsigned_abs() as u128);
                    bytes.add(sums, i, j, |w| if x < 0 { F(0) - size * w } else { size * w });
                }
            });
        }
        let Some(matrix) = self.matrices.get(line["matrix"].text()) else { reject!("the matrix was not drawn") };
        let (dealings, block) = (&matrix.dealings, line["block"].size());
        let (places, run) = (dealings[0].flips.len(), block / cards);
        let bits = Vec::from_iter(line["bits"].list().iter().map(|x| [0, 1].map(|stage| sizes(&x.list()[stage]))));
        ensure!(run > 0 && run * cards == block && places.is_multiple_of(block), "the places are no whole blocks");
        ensure!(line["tensors"].list().len() == 4 && bits.len() == 3, "a matrix has four tensors");
        for (d, [cube, mix]) in dealings.iter().zip(&bits) {
            let (cubes, blocks, sum) = (places >> d.k, d.zero_row.len(), |x: &[usize]| x.iter().sum::<usize>());
            let (own, part) = cube.split_at(cube.len().saturating_sub((cards > 1) as usize));
            let divide = cubes.is_multiple_of(cards) && blocks.is_multiple_of(2) && mix.last() == Some(&1);
            let spelled = sum(own) == bits_for(cubes / cards) && sum(part) == bits_for(cards);
            ensure!(divide && spelled && sum(mix) == bits_for(blocks / 2) + 1, "the digits don't fit");
        }
        let slots = [1, 2].map(|j| dealings[j].slots(places));
        let signed = |flip: bool| move |w: F| if flip { F(0) - w } else { w };
        let heights = [1, 2].map(|j| dealings[j].k + 1 + planes(&bits[j][0]));
        weigh(0, 2 + heights[0] + heights[1], places / cards, &|by_place, sums, card, own| {
            for entry in own {
                let x = entry / run * block + card * run + entry % run;
                by_place.add(sums, 1, entry, signed(dealings[0].flips[x]));
                for (j, row) in [(1, 2), (2, 2 + heights[0])] {
                    let (seat, k) = (slots[j - 1][x].load(Relaxed) as usize, dealings[j].k);
                    let (slot, cube) = (seat / 2, seat / 2 >> k);
                    let halves = (0..=k).filter(|&q| if q < k { slot >> q & 1 == 1 } else { slot % 2 == 0 });
                    halves.for_each(|q| by_place.add(sums, row + q, entry, signed(seat % 2 == 1)));
                    let part = (cards > 1).then_some(cube % cards);
                    by_place.spell(sums, row + k + 1, entry, cube / cards, part, &bits[j][0]);
                }
            }
        });
        for (j, d) in dealings.iter().enumerate() {
            let (cubes, half) = ((places >> d.k) / cards, d.zero_row.len() / 2);
            weigh(1 + j, 16 + planes(&bits[j][1]), 16 * cubes, &|by_sum, sums, card, own| {
                for entry in own.filter(|entry| entry % 16 <= d.k) {
                    let (b, a) = d.mix[(entry / 16 * cards + card) * (d.k + 1) + entry % 16];
                    (0..16).for_each(|l| by_sum.add(sums, l, entry, |w| w * F::signed(a[l] as i64)));
                    by_sum.spell(sums, 16, entry, b as usize % half, Some(b as usize / half), &bits[j][1]);
                }
            });
        }
    }
}
