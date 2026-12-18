// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines feed, take, tapes and handover: the inputs of a tape (MACHINE.md, sections 13 and 17).
//! Checks: each file of --tapes has the listed digest and size.

use crate::field::{F, Field};
use crate::hash::{Digest, Strings, Tag, hash, hex, number};
use crate::json::{Json, is_among};
use crate::parallel::parallel;
use crate::{Line, Machine, read_file};
use std::collections::{BTreeSet, HashMap};
use std::io::Write;
use std::sync::Mutex;

#[derive(Default)]
struct Inputs {
    x: Vec<F>,
    pools: HashMap<usize, usize>,
    tosses: usize,
    open: bool,
    /// The places that wait for an inverse, and how many inputs a prover has been given.
    to_invert: Vec<usize>,
    told: usize,
    /// Where feeds begin that are still to come.
    due: BTreeSet<usize>,
}

impl Inputs {
    /// One inversion serves all new coins.
    fn invert(&mut self) {
        let (x, mut all) = (&mut self.x, F(1));
        let before = Vec::from_iter(self.to_invert.iter().map(|&i| (all, all = all * x[i]).0));
        all = if before.is_empty() { all } else { all.inverse() };
        for (i, before) in self.to_invert.drain(..).zip(before).rev() {
            (x[i], all) = (all * before, all * x[i]);
        }
    }

    fn tell(&mut self, least: usize) {
        let ready = self.due.first().map_or(self.x.len(), |&at| at);
        if ready >= self.told + least {
            self.invert();
            let new = Vec::from_iter(self.x[self.told..ready].iter().map(|x| x.0.to_le_bytes()));
            std::io::stdout().write_all(new.as_flattened()).and(std::io::stdout().flush()).unwrap();
            self.told = ready;
        }
    }
}

pub fn tell() {
    INPUTS.lock().unwrap().as_mut().map(|x| x.tell(1024));
}

/// The lines up to the handover on which the inputs rest. Of the others that read the proof, it marks those whose results nothing needs.
pub fn ahead_of_handover(lines: &mut Vec<Line>, buffers: usize) {
    let (mut needed, end) = (vec![false; buffers], lines.iter().position(|x| x.op == "handover").expect("it hands nothing over"));
    let reads = "work turns prime lateturns batch once bind commit given open send tie layout feed handover bitcommit foldcommit foldopen";
    let keeps = |(i, line): (usize, &mut Line)| {
        let wanted = i <= end && (line.op == "feed" || line.op == "tie" || line.op != "latetape" && line.uses[1].iter().any(|&x| needed[x]));
        line.uses.iter().flatten().for_each(|&x| needed[x] |= wanted);
        line.passed = !wanted && is_among(line.op, "bitfold bitopen bitend sumcheck lanes open") || i > end;
        wanted || is_among(line.op, "given tie") || i <= end && (line.passed || is_among(line.op, reads))
    };
    let mut kept = Vec::from_iter(lines.iter_mut().enumerate().rev().map(keeps));
    lines.retain(|_| kept.pop().unwrap());
}

static INPUTS: Mutex<Option<Inputs>> = Mutex::new(None);

pub fn start(header: &Json) {
    let powers = (0..16).map(|i| F(1 << (8 * i)));
    let mut x = Vec::with_capacity(header["tape"].or("inputs", 0).min(1 << 24));
    x.extend((0..256).map(F).chain(powers.clone()).chain(powers.map(|x| F(0) - x)));
    let pools = header["pools"].list().iter().map(|pair| (pair.list()[0].size(), pair.list()[1].size())).collect();
    *INPUTS.lock().unwrap() = Some(Inputs { x, pools, open: true, ..Inputs::default() });
}

fn append(values: impl FnOnce(&mut Inputs) -> Vec<F>) {
    if let Some(inputs) = INPUTS.lock().unwrap().as_mut().filter(|x| x.open) {
        let values = values(inputs);
        inputs.x.extend(values);
    }
}

pub fn sent(bytes: &[u8]) {
    append(|_| bytes.chunks(16).map(F::decode).collect());
}

pub fn tossed(seed: Digest) {
    append(|inputs| {
        let m = inputs.pools.get(&inputs.tosses).map_or(1, |&m| m.max(1));
        let coins: Vec<F> = Strings { seed, first: 0, tag: crate::hash::Tag::String }.coins(0..m);
        inputs.tosses += 1;
        inputs.to_invert.push(inputs.x.len());
        [&coins[..1], &coins].concat()
    });
}

impl Machine {
    /// Keeps a feed's place among the inputs.
    pub fn reserve(&mut self, line: &Json) {
        let n = self.memory.spot(&line["in"], "field list").buffer.copies * line["n"].size();
        self.fed = None;
        append(|inputs| (inputs.due.insert(*self.fed.insert(inputs.x.len())), vec![F(u128::MAX); n]).1);
    }

    pub fn feed(&self, line: &Json) {
        let (n, spot) = (line["n"].size(), self.memory.spot(&line["in"], "field list"));
        ensure!(line.get("root").is_some() == (spot.buffer.kind == "list"), "only a list has a root");
        let point = |x: F| line.get("root").map_or(x, |root| F::point(x.0 as usize, root.size()));
        let values = Vec::from_iter((0..spot.buffer.copies).flat_map(|card| spot.run(card, n).read()).map(point));
        if let Some((inputs, at)) = INPUTS.lock().unwrap().as_mut().zip(self.fed) {
            inputs.x[at..][..values.len()].copy_from_slice(&values);
            inputs.due.remove(&at);
        }
    }

    pub fn take(&self, line: &Json) {
        let (out, mut inputs) = (self.memory.buffer(&line["out"], "field"), INPUTS.lock().unwrap());
        let Some(inputs) = inputs.as_mut() else { reject!("the program has no circuit") };
        inputs.invert();
        for run in line["runs"].list() {
            let [at, first, n, step] = [0, 1, 2, 3].map(|i| run.list()[i].size());
            assert!((0..n).all(|i| inputs.x[first + i * step] != F(u128::MAX)), "an input isn't there yet");
            (0..n).for_each(|i| out.on((at + i) / out.n).set((at + i) % out.n, inputs.x[first + i * step]));
        }
    }

    pub fn tape_file(&self, name: &Json, gates: usize) -> &'static [u8] {
        let file = read_file(&format!("{}/{}", self.options.tapes, name.text()));
        ensure!(hex(&hash(&[file], Tag::File)) == name.text(), "a circuit is not the listed one");
        ensure!(file.len() == 8 * self.memory.cards * gates, "a circuit has another size");
        file
    }

    /// Files as the digits of addresses, under weights on their rows and columns.
    pub fn weigh_tapes(&self, line: &Json) {
        let (cards, run, gates) = (self.memory.cards, line["run"].size(), line["gates"].size());
        let read = |spot, n| self.memory.shared(spot, n).read();
        let (card, high, low) =
            (read(&line["card"], cards), read(&line["high"], 2 * gates / run), read(&line["low"], run));
        let bits = Vec::from_iter(line["bits"].list().iter().map(Json::size));
        let tables = Vec::from_iter(line["tables"].list().iter().zip(&bits).map(|(spot, n)| read(spot, 1 << n)));
        // The tables of the lower digits become one, and so do those of the upper ones.
        let join = |tables: &[Vec<F>]| {
            tables.iter().fold(vec![F(0)], |all, t| t.iter().flat_map(|&x| all.iter().map(move |&y| x + y)).collect())
        };
        let (lower, upper) = (join(&tables[..tables.len() / 2]), join(&tables[tables.len() / 2..]));
        let values = line["files"].list().iter().map(|name| {
            let file = self.tape_file(name, gates);
            ensure!(gates % run == 0, "a circuit has another size");
            let weigh = |(address, &w): (&[u8], &F)| {
                let a = number(address) as usize;
                w * (lower[a % lower.len()] + upper[a / lower.len() % upper.len()])
            };
            let part = |i: usize| file[4 * run * i..].chunks(4).zip(&low).map(weigh).sum::<F>();
            let parts = parallel(cards * high.len(), 1, |i| {
                card[i.start / high.len()] * high[i.start % high.len()] * part(i.start)
            });
            parts.into_iter().sum::<F>()
        });
        self.memory.shared(&line["out"], line["files"].list().len()).write(0, values);
    }

    pub fn names_its_tape(&self) {
        let name = hex(&hash(&[format!("[{},{}]", self.header["tape"], self.header["pools"]).as_bytes()], Tag::File));
        let named = self.described().starts_with(format!("taped as {name}; ").as_bytes());
        assert!(named, "the index has another circuit");
    }

    pub fn hand_over(&self, line: &Json) {
        let (out, cards, mut inputs) =
            (self.memory.buffer(&line["x"], "field"), self.memory.cards, INPUTS.lock().unwrap());
        let Some(inputs) = inputs.as_mut().filter(|x| x.open) else { reject!("there is nothing to hand over") };
        let count = self.header["tape"]["inputs"].size();
        ensure!(inputs.x.len() == count && inputs.due.is_empty(), "the inputs are miscounted");
        ensure!(out.each && inputs.x.len() <= cards * out.n, "there is no room for {} inputs", inputs.x.len());
        if self.options.inputs {
            return inputs.tell(0);
        }
        inputs.open = false;
        inputs.invert();
        for card in 0..cards {
            out.on(card).write(0, (0..out.n).map(|i| inputs.x.get(cards * i + card).map_or(F(0), |&x| x)));
        }
        if let Some(folder) = &self.options.tape {
            self.compare(line, folder, &inputs.x);
        }
    }
}
