// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines batch and reveal (ENDS.md, sections 2 and 6). In: the stacks' heads and names, receipts, openings.
//! From the proof: the root of the tree of requests. Checks: each receipt and opening leads to it, and each mask gives the bits.

use crate::field::{F, Field};
use crate::hash::{Tag, climb, hash, hex, number};
use crate::json::Json;
use crate::Machine;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Default)]
pub struct Batch {
    root: &'static [u8],
    count: usize,
    guarded: bool,
}

/// Takes pieces of these lengths from the front of a receipt or opening.
pub fn split<'a, const N: usize>(rest: &mut &'a [u8], lengths: [usize; N]) -> [&'a [u8]; N] {
    lengths.map(|n| rest.split_off(..n).unwrap_or_else(|| reject!("a receipt or opening is too short")))
}

/// An opening, with what its line says of it.
pub struct Shown {
    number: usize,
    opening: Vec<u8>,
    bits: Option<u64>,
    commitment: Option<Vec<u8>>,
}

impl Shown {
    pub fn new(line: &Json, keys: &str) -> Shown {
        let bits = keys.contains("bits").then(|| line["bits"].to());
        let commitment = keys.contains("commitment").then(|| line["commitment"].bytes());
        Shown { number: line["number"].to::<u32>() as usize, opening: line["opening"].bytes(), bits, commitment }
    }
}

impl Batch {
    /// Returns what follows the path.
    pub fn check_leaf<'a>(&self, i: usize, seal: &[u8], name: &[u8], verdict: &[u8], mut path: &'a [u8]) -> &'a [u8] {
        ensure!(i < self.count, "the batch has no request {i}");
        ensure!(self.guarded || verdict == [0; 32], "request {i} has a verdict without a safeguard");
        let leaf = hash(&[seal, name, verdict], Tag::Slot);
        let root = climb(vec![(i, leaf)], self.count, || split(&mut path, [32])[0]);
        ensure!(root == self.root, "request {i} does not lead to the batch's root");
        path
    }
}

impl Machine {
    pub fn plan(&self) -> String {
        let once = self.lines.iter().any(|x| x.op == "once");
        let written = self.header.get("written").map(Json::plain_text); // stands for the program's digest
        let own = written.map_or(hex(&self.program), String::from);
        let bound = self.header.get("plan").is_none() && (once || self.header.or("thin", false));
        if let Some(path) = self.options.files[0].strip_suffix(".thin").filter(|_| bound) {
            // Both programs of a stack bind the plan of its one-time proof and then that of its link.
            let plans = str::from_utf8(crate::read_file(&format!("{path}.bound"))).unwrap().trim_end();
            let at = if self.header.or("link", false) && plans.len() > 64 && written.is_none() { 64 } else { 0 };
            let named = plans.is_ascii() && [64, 128, 192].contains(&plans.len()) && plans[at..].starts_with(&own);
            assert!(named, "the bound digests lack this program's");
            if once {
                return plans.into();
            }
        }
        let plan = self
            .header
            .get("plan")
            .map_or(own + self.header.get("texts").map_or("", Json::plain_text), |plan| {
                plan.plain_text().into()
            });
        ensure!([64, 128, 192].contains(&plan.len()), "a program digest has one to three parts");
        plan
    }

    pub fn batch(&mut self, line: &Json) {
        let written = self.transcript.read(64);
        ensure!(written[32..] == [0; 32] || crate::transcript::is_blind(), "the batch's root is not followed by zeros");
        let (count, guarded) = (line["count"].size(), line.get("verdicts").is_some());
        self.batch = Batch { root: &written[..32], count, guarded };
        let (index, secret): (Vec<_>, _) = line["stacks"].list().iter().map(Json::text).partition(|&x| x == "index");
        let mut stacks = Vec::from_iter(secret.into_iter().flat_map(|name| self.statement(name)));
        stacks.resize(stacks.len().max(192), 0);
        let index = Vec::from_iter(index.into_iter().flat_map(|name| self.statement(name)));
        let plan = self.plan();
        let options = &self.transcript.proof[..2];
        let all = [plan.as_bytes(), &index, self.layout, &stacks[..96], options, written, &stacks[96..]];
        self.transcript.begin("batch", &all);
    }

    pub fn reveal(&mut self, line: &Json) {
        ensure!(self.batch.guarded, "the batch has no bits");
        let bits = line["bits"].size();
        let (values, k) = (self.memory.shared(&line["values"], self.batch.count), self.memory.shared(&line["k"], 1));
        let (over_k, mut found) = (k.get(0).inverse(), BTreeMap::new());
        for x in self.shown {
            let (i, mut path) = (x.number, &x.opening[..]);
            let [own, seal, name, read] = split(&mut path, [4, 32, 32, 48]);
            ensure!(number(own) == i as u128, "opening {i} is for another number");
            let rest = self.batch.check_leaf(i, seal, name, &hash(&[read], Tag::Verdict), path);
            ensure!(rest.is_empty(), "opening {i} is too long");
            let told = values.get(i) - F::decode(&read[32..]);
            let F(value) = told * over_k;
            ensure!(value >> bits == 0 && told == k.get(0) * F(value), "request {i} has no bits");
            ensure!(x.bits.is_none_or(|x| value == x.into()), "request {i} has other bits");
            ensure!(x.commitment.as_ref().is_none_or(|x| x == seal), "request {i} has another commitment");
            found.insert(i, value);
        }
        let all = self.shown.iter().filter(|x| x.bits.is_none()).map(|x| x.number);
        ensure!(self.options.openings.is_none() || all.eq(0..self.batch.count), "each number needs one opening");
        ensure!(*self.bits.get_or_insert(found.clone()) == found, "two lines differ in bits");
    }
}
