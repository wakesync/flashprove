// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The line layout: where requests lie in their slots (ENDS.md, sections 2, 5 and 7). In: the file of --layout.
//! Checks: it is well formed, and comes before the batch that binds it.

use crate::Machine;
use crate::field::F;
use crate::hash::number;
use crate::json::Json;

/// The first span, depth, parent and last span of each span in a slot.
fn describe(words: &[usize], least: &[usize], nested: bool) -> Vec<[usize; 4]> {
    let (spans, first) = (words.len(), |s: usize| words[s] & 0xffff);
    let (mut depth, mut root) = (Vec::new(), 0);
    for s in 0..spans {
        let (shared, next) = (words[s] >> 16, depth.last().map_or(0, |before| before + 1));
        let starts = first(s) == s && shared <= if nested { next } else { 0 };
        ensure!(starts || s > 0 && words[s] == first(s - 1), "the layout is malformed");
        depth.push(if starts { shared } else { next });
        if depth[s] == 0 {
            root = s;
        }
        ensure!(root >= least[s], "a request starts too early");
    }
    let parent = |s| (0..s).rfind(|&k| depth[k] < depth[s]).unwrap_or(s);
    let last = |s| (s + 1..spans).find(|&k| depth[k] <= depth[s]).unwrap_or(spans) - 1;
    (0..spans).map(|s| [first(s), depth[s], parent(s), last(s)]).collect()
}

impl Machine {
    pub fn layout(&mut self, line: &Json) {
        let keys = ["out", "depth", "parent", "last"];
        let nested = keys[1..].iter().any(|key| line.get(key).is_some());
        let keys = if nested { &keys[..] } else { &keys[..1] };
        let outs = Vec::from_iter(keys.iter().map(|&key| self.memory.buffer(&line[key], "list")));
        let (n, spans) = (outs[0].n, line["spans"].size());
        let whole = outs.iter().all(|out| out.each && out.n == n) && n.is_multiple_of(spans);
        ensure!(whole && spans <= 1 << 16, "the layout needs whole slots on each card");
        let least = line.get("least").map_or(vec![0; spans], |least| least.list().iter().map(Json::size).collect());
        ensure!(least.len() == spans, "least needs one number for each span");
        ensure!(!self.transcript.has_begun(), "the layout must come before the batch");
        if crate::transcript::is_blind() && self.options.layout.is_none() {
            self.layout =
                Vec::from_iter((0..n * self.memory.cards).flat_map(|i| ((i % spans) as u32).to_le_bytes())).leak();
        }
        ensure!(self.layout.len() == 4 * n * self.memory.cards, "the layout is missing or of a wrong size");
        let (cards, mut firsts) = (self.memory.cards, vec![]);
        for (card, bytes) in self.layout.chunks(4 * n).enumerate() {
            let words = Vec::from_iter(bytes.chunks(4).map(|word| number(word) as usize));
            let all = Vec::from_iter(words.chunks(spans).flat_map(|slot| describe(slot, &least, nested)));
            firsts.extend(
                (0..n).filter(|&j| all[j][0] == j % spans).map(|j| (j / spans * cards + card) * spans + j % spans),
            );
            for (k, out) in outs.iter().enumerate() {
                out.on(card).write(0, all.iter().map(|span| F(span[k] as u128)));
            }
        }
        self.firsts = firsts.leak();
    }
}
