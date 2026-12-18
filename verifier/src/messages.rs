// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines coins, coinbits and send (MACHINE.md, section 4). send reads elements of the proof into a buffer.

use crate::Machine;
use crate::field::Field;
use crate::json::Json;
use crate::parallel::{GRAIN, parallel};
use std::ops::Range;
use std::sync::OnceLock;

impl Machine {
    pub fn coins<T: Field>(&mut self, line: &Json) {
        let out = self.memory.buffer(&line["out"], "field");
        out.expect(out.n);
        let strings = self.transcript.strings(line["first"].size(), out.copies * out.n);
        let (pieces, length) = (out.n.div_ceil(GRAIN / 32), GRAIN / 32);
        parallel(out.copies * pieces, 1, |Range { start: i, .. }| {
            let (card, from, n) = (i / pieces, i % pieces * length, out.n);
            let out = out.on(card);
            strings.skip(card * n).pieces(32 * from..32 * n.min(from + length), |at, bytes| {
                out.write(at / 32, bytes.chunks_exact(32).map(T::coin));
            })
        });
    }

    pub fn coin_bits(&mut self, line: &Json) {
        let out = self.memory.buffer(&line["out"], "new bits");
        ensure!(!out.is_held(), "{} is tossed twice", out.name);
        _ = out.tossed.set((
            self.transcript.strings(line["first"].size(), out.copies * out.n / 2),
            OnceLock::new(),
            false,
        ));
    }

    pub fn send<T: Field>(&mut self, line: &Json) {
        let n = line["n"].size();
        self.memory.runs(&line["in"], n).iter().for_each(|run| run.write(0, self.transcript.receive::<T>(n)));
    }
}
