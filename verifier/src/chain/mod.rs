// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What only programs with a chain use (LONG.md).

pub mod folded;
pub mod g127;
mod lists;
mod long;
mod parts;
mod switch;

use crate::parallel::with_g;
use crate::{Line, Machine};

impl Machine {
    /// Whether the line is one of the chain's that leave the transcript alone. It runs the line then.
    pub fn compute_chain(&self, Line { op, json, .. }: &Line) -> bool {
        match *op {
            "power" => self.memory.power(json.only("dims out base in logs")),
            "tobits" => self.memory.to_bits(json.only("out in n")),
            _ => return false,
        }
        true
    }

    /// The same for the others.
    pub fn execute_chain(&mut self, line @ Line { op, json, .. }: &'static Line) -> bool {
        match *op {
            _ if self.memory.is_over_g(line) => with_g(true, || self.execute_over_g(line)),
            _ if json.get("prime").is_some() || line.put_off => return false,
            "coinbits" if self.memory.buffer(&json["out"], "bits list").kind == "list" => {
                self.listed_bits(json.only("out first"))
            }
            "draw" => self.draw(json.only("out n first")),
            "foldcommit" => self.fold_commit(json.only("tree n tail in count")),
            "foldopen" => self.fold_open(json.only("trees n t cell first")),
            "foldweigh" => self.fold_weigh(json.only("trees first phi")),
            "exponents" => self.exponents(json.only("out n first")),
            "order" => self.rank(json.only("out first")),
            _ => return false,
        }
        true
    }
}
