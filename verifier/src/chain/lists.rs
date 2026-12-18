// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lists that coins or a layout fill (LONG.md).

use crate::Machine;
use crate::field::F;
use crate::hash::remainder;
use crate::json::Json;
use crate::parallel::{GRAIN, parallel};
use std::ops::Range;

impl Machine {
    /// Each string gives 256 bits.
    pub fn listed_bits(&mut self, line: &Json) {
        let out = self.memory.buffer(&line["out"], "list");
        ensure!(!out.is_held(), "{} is tossed twice", out.name);
        let n = out.n.div_ceil(256);
        out.expect(out.n);
        let strings = self.transcript.strings(line["first"].size(), out.copies * n);
        let (pieces, length) = (n.div_ceil(GRAIN / 256), GRAIN / 256);
        parallel(out.copies * pieces, 1, |Range { start: i, .. }| {
            let (card, from) = (i / pieces, i % pieces * length);
            let out = out.on(card);
            strings.skip(card * n).pieces(32 * from..32 * n.min(from + length), |at, bytes| {
                for (i, string) in (at / 32 * 256..).step_by(256).zip(bytes.chunks_exact(32)) {
                    out.write(i, (0..256).map(|j| F((string[j / 8] >> (j % 8) & 1).into())).take(out.len() - i));
                }
            })
        });
    }

    /// Entry i lies between i n / len and (i + 1) n / len.
    pub fn draw(&mut self, line: &Json) {
        let (out, n) = (self.memory.buffer(&line["out"], "list"), line["n"].size());
        ensure!(out.n <= n && n <= 1 << 32, "cannot draw {} of {n}", out.n);
        out.expect(out.n);
        let (out, len) = (out.shared(), out.n.max(1));
        let (strings, least, extra) = (self.transcript.strings(line["first"].size(), out.len()), n / len, n % len);
        let below = [least.max(1), least + 1].map(remainder);
        parallel(out.len(), GRAIN / 32, |range| {
            let (mut low, mut rest) = (range.start * n / len, range.start * n % len);
            strings.pieces(32 * range.start..32 * range.end, |at, bytes| {
                for (i, string) in (at / 32..).zip(bytes.chunks_exact(32)) {
                    let more = (rest + extra >= len) as usize;
                    out.set(i, F((low + below[more](string)) as u128));
                    (low, rest) = (low + least + more, rest + extra - more * len);
                }
            })
        });
    }
}
