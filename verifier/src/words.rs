// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines bind and words: the model's words, from the file of --words (MACHINE.md, section 3; HIDING.md, section 6).

use crate::Machine;
use crate::field::{F, Field};
use crate::hash::{Tag, hash};
use crate::json::Json;

impl Machine {
    pub fn bind(&mut self, _: &Json) {
        self.transcript.chain("words", &hash(&[self.words], Tag::File));
    }

    pub fn word(&self, i: usize) -> F {
        let x = (0..8).rev().fold(0i128, |x, d| 256 * x + self.words[d * (self.words.len() / 8) + i] as i8 as i128);
        if x < 0 { F::ZERO - F(x.unsigned_abs()) } else { F(x as u128) }
    }

    pub fn words(&self, line: &Json) {
        let (first, n) = (line["first"].size(), line["n"].size());
        ensure!(first + n <= self.words.len() / 8, "the file has too few words");
        self.memory.shared(&line["out"], n).fill(8, |run| run.map(|i| self.word(first + i)));
    }
}
