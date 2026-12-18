// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines bytes, unroll, weigh and clear, on coins that are bytes (MACHINE.md, section 12).
//! They read nothing of the proof, and are hashed anew whenever a line reads them.

use crate::Machine;
use crate::field::{F, Field, Total, bits_for, eq_table, subset_sums};
use crate::json::Json;
use crate::memory::{Buffer, Memory};
use crate::parallel::parallel;
use std::array::from_fn;
use std::ops::Range;
use std::sync::OnceLock;

/// Three runs of 32 bytes give four of numbers under 64.
#[inline(always)]
fn sixes(x: &[u8; 96]) -> [[u8; 32]; 4] {
    let low = |k: usize| from_fn(|j| x[32 * k + j] & 63);
    [low(0), low(1), low(2), from_fn(|j| x[j] >> 6 | x[32 + j] >> 6 << 2 | x[64 + j] >> 6 << 4)]
}

impl Buffer {
    pub fn stream(&self, Range { start, end }: Range<usize>) -> Vec<u8> {
        let Some((strings, _, packed)) = self.still_tossed() else {
            reject!("the verifier has no bytes in {}", self.name)
        };
        ensure!(end <= self.n, "a view leaves {}", self.name);
        let mut bytes = Vec::with_capacity(end - start + 192);
        strings.pieces(if *packed { start / 128 * 96..end.div_ceil(128) * 96 } else { start..end }, |_, x| {
            bytes.extend(x)
        });
        if *packed {
            bytes = Vec::from_iter(bytes.as_chunks().0.iter().map(sixes)).into_flattened().into_flattened();
            bytes.drain(..start % 128);
            bytes.truncate(end - start);
        }
        bytes
    }
}

impl Machine {
    pub fn bytes(&mut self, line: &Json) {
        let out = self.memory.buffer(&line["out"], "raw");
        ensure!(!out.each && !out.is_held(), "{} must be shared and new", out.name);
        let packed = line.get("packed").is_some_and(Json::to);
        let count = if packed { 3 * out.n.div_ceil(128) } else { out.n.div_ceil(32) };
        _ = out.tossed.set((self.transcript.strings(line["first"].size(), count), OnceLock::new(), packed));
    }
}

impl Memory {
    pub fn unroll(&self, line: &Json) {
        let (out, from, n) = (self.spot(&line["out"], "list"), self.spot(&line["in"], "raw"), line["n"].size());
        ensure!(
            line["width"].size() == 8 && (out.buffer.each || !out.depends_on(0) && !from.depends_on(0)),
            "cannot unroll so"
        );
        for card in 0..out.buffer.copies {
            let first = usize::try_from(from.offset + from.strides[0] * card as i64).unwrap();
            out.run(card, n)
                .fill(1, |x| from.buffer.stream(first + x.start..first + x.end).into_iter().map(|x| F(x.into())));
        }
    }

    pub fn weigh(&self, line: &Json) {
        let (from, n, len) = (self.spot(&line["in"], "raw"), line["n"].size(), line["len"].size());
        ensure!(len > 0 && !from.depends_on(0), "cannot weigh so");
        let (first, mut sums) = (usize::try_from(from.offset).unwrap(), vec![[F(0); 16]; 2 * len]);
        self.shared(&line["w"], 8 * len).read().chunks(4).zip(&mut sums).for_each(|(w, x)| subset_sums(w, x));
        self.shared(&line["out"], n).fill(len, |x| {
            Vec::from_iter(from.buffer.stream(first + x.start * len..first + x.end * len).chunks(len).map(|run| {
                let mut total = Total::default();
                for (&byte, [low, high]) in run.iter().zip(sums.as_chunks().0) {
                    total.add(low[byte as usize % 16].0);
                    total.add(high[byte as usize / 16].0);
                }
                total.value()
            }))
        });
    }

    pub fn clear<T: Field>(&self, line: &Json) {
        let (k, bits, all) = (line["rounds"].size(), line["bits"].size(), line["in"].list());
        ensure!(k >= 3 && bits <= 8, "cannot clear so");
        let [r, y] = [("r", k), ("y", bits)]
            .map(|(key, n)| Vec::from_iter(self.shared(&line[key], n).read().into_iter().map(T::from)));
        let on_digit = eq_table(&y);
        let near = Vec::from_iter(
            eq_table(&r[..3])
                .iter()
                .map(|&a| std::array::from_fn::<T, 256, _>(|byte| a * on_digit[byte % (1 << bits)])),
        );
        let value = |i: usize| {
            let from = self.buffer(all[i].get_or_self("b"), "raw");
            let (first, n) = if let Json::Object(_) = all[i] {
                (all[i].only("b o n").or("o", 0), all[i]["n"].size())
            } else {
                (0, from.n)
            };
            ensure!(
                n > 0 && n % 8 == 0 && (n == from.n || (first | n) % 128 == 0) && bits_for(n) <= k,
                "{} has a bad size",
                from.name
            );
            let eight = |x: &[u8; 8]| T::total(&std::array::from_fn::<T, 8, _>(|j| near[j][x[j] as usize]));
            let (low, high) = r[3..bits_for(n)].split_at((bits_for(n) - 3).min(10));
            let (low, run) = (eq_table(low), 8 << low.len());
            let sums = |at: usize| Vec::from_iter(from.stream(at..(at + run).min(first + n)).as_chunks().0.iter().map(eight));
            T::dot(&Vec::from_iter((first..first + n).step_by(run).map(|at| T::dot(&sums(at), &low))), &eq_table(high))
        };
        self.shared(&line["out"], all.len()).write(0, parallel(all.len(), 1, |i| value(i.start)));
    }
}
