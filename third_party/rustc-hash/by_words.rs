// Copyright 2015 The Rust Project Developers. See the COPYRIGHT
// file at the top-level directory of this distribution and at
// http://rust-lang.org/COPYRIGHT.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

// Adapted from FxHasher in the crate rustc-hash: the step and the constant of release 1.1.0, and the last rotation of 2.1.1.
// Licence: Apache-2.0, see LICENSE.
// Modified by Anthropic PBC, December 2026, under the licence above: on words of eight bytes alone.
// For verifier/src/flow.rs, which includes this file.

#[derive(Default)]
pub struct ByWords(u64);

impl Hasher for ByWords {
    fn write(&mut self, bytes: &[u8]) {
        for word in bytes.chunks(8) {
            self.0 = (self.0.rotate_left(5) ^ crate::hash::number(word) as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }

    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}
