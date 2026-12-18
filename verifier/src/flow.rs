// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lines run side by side, each as soon as the earlier ones that share a buffer with it allow.
//! Coins depend on the proof alone. So one thread reads ahead, and leaves each line the transcript as it finds it.

use crate::json::Json;
use crate::lazy::inputs;
use crate::parallel::{Tasks, parallel, run_tasks};
use crate::sumcheck::Heard;
use crate::transcript::Transcript;
use crate::{Line, Machine, bill, move_to, residue};
use std::cell::UnsafeCell;
use std::collections::{BTreeSet, HashMap};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{Mutex, OnceLock};
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};

include!("../../third_party/rustc-hash/by_words.rs");

pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<ByWords>>;
pub type Numbering = &'static Map<&'static str, usize>;

/// At most one value for each declared buffer. All threads and copies share it.
/// Whoever changes a value must have it alone.
/// A task that changes one runs apart from all others that use it (see tasks).
pub struct Table<V: 'static>(Numbering, &'static [UnsafeCell<Option<Box<V>>>]);

// SAFETY, also for its readers: only the unsafe functions change values.
unsafe impl<V: Send + Sync> Send for Table<V> {}
unsafe impl<V: Send + Sync> Sync for Table<V> {}

impl<V> Clone for Table<V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for Table<V> {}

impl<V> Table<V> {
    pub fn new(numbering: Numbering) -> Table<V> {
        Table(numbering, Vec::from_iter((0..numbering.len()).map(|_| None.into())).leak())
    }

    pub fn numbering(&self) -> Numbering {
        self.0
    }

    unsafe fn slot(&mut self, name: &str) -> Option<&mut Option<Box<V>>> {
        self.0.get(name).map(|&i| unsafe { &mut *self.1[i].get() })
    }

    pub fn at(&self, i: usize) -> &V {
        unsafe { &*self.1[i].get() }.as_deref().unwrap()
    }

    pub unsafe fn at_mut(&mut self, i: usize) -> Option<&mut V> {
        unsafe { &mut *self.1[i].get() }.as_deref_mut()
    }

    pub unsafe fn take(&mut self, i: usize) -> Option<Box<V>> {
        unsafe { &mut *self.1[i].get() }.take()
    }

    pub fn get(&self, name: &str) -> Option<&V> {
        unsafe { &*self.1[*self.0.get(name)?].get() }.as_deref()
    }

    pub unsafe fn get_mut(&mut self, name: &str) -> Option<&mut V> {
        unsafe { self.slot(name) }?.as_deref_mut()
    }

    pub fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    pub unsafe fn insert(&mut self, name: &str, value: V) -> Option<Box<V>> {
        unsafe { self.slot(name) }.unwrap().replace(value.into())
    }
}

impl<V> std::ops::Index<&str> for Table<V> {
    type Output = V;
    fn index(&self, name: &str) -> &V {
        self.get(name).unwrap()
    }
}

/// The keys that matter to a line which the reading thread runs itself.
fn in_turn(op: &str) -> Option<&'static str> {
    Some(match op {
        "work" | "turns" | "batch" | "once" | "bind" => "",
        "commit" | "given" | "bitcommit" => "tree z answers",
        "foldcommit" => "tree",
        "foldopen" => "trees",
        "open" => "tree pos cols",
        "send" | "tie" => "z in",
        "reveal" => "values k",
        "prime" | "layout" | "take" | "lateturns" | "handover" => "out depth parent last r x outs phi",
        _ => return None,
    })
}

/// Each task comes with the buffers that it reads and writes, and waits for so many tasks just before it.
pub fn tasks<'a>(buffers: usize, uses: impl Iterator<Item = (&'a [Vec<usize>; 2], usize)>) -> Tasks {
    let (mut writer, mut readers) = (vec![None; buffers], vec![vec![]; buffers]);
    let (mut waits, mut next) = (vec![], Vec::<Vec<u32>>::new());
    for (i, ([read, written], after)) in uses.enumerate() {
        let mut before = Vec::from_iter(read.iter().chain(written).filter_map(|&x| writer[x]).chain(i - after..i));
        written.iter().for_each(|&x| before.append(&mut readers[x]));
        before.sort_unstable();
        before.dedup();
        before.iter().for_each(|&j| next[j].push(i as u32));
        _ = (waits.push(AtomicU32::new(before.len() as u32 + 1)), next.push(vec![]));
        read.iter().for_each(|&x| readers[x].push(i));
        written.iter().for_each(|&x| writer[x] = Some(i));
    }
    Tasks { waits, next }
}

/// When buffers may be forgotten.
pub struct Lifetimes {
    users: Vec<AtomicU32>,
    /// What the lines that write a buffer late will read.
    held: Vec<Vec<usize>>,
}

impl Machine {
    pub fn release(&mut self, i: usize, lives: &Lifetimes) {
        if lives.users[i].fetch_sub(1, SeqCst) == 1 {
            self.forget(i);
            lives.held[i].iter().for_each(|&x| self.release(x, lives));
        }
    }

    pub fn step(&mut self, i: usize, part: Option<(&Heard, usize)>, lives: &Lifetimes) {
        let line = &self.lines[i];
        move_to(&line.place);
        let _s = bill::enter(line.number);
        match part {
            Some((heard, part)) => self.answer(line, heard, part),
            None => self.execute(line),
        }
        self.trace(line);
        line.uses.iter().flatten().filter(|_| part.is_none_or(|x| x.1 % 3 == 0)).for_each(|&x| self.release(x, lives));
    }

    pub fn lifetimes(&self, client: &[Line]) -> Lifetimes {
        let numbering = self.memory.buffers.numbering();
        let (mut users, mut held) = (vec![0; numbering.len()], vec![vec![]; numbering.len()]);
        self.lines.iter().chain(client).flat_map(|x| x.uses.iter().flatten()).for_each(|&i| users[i] += 1);
        for line in self.lines.iter().filter(|line| line.put_off) {
            inputs(&self.memory, line).iter().for_each(|&i| users[i] += 1);
            held[numbering[line.json["out"].get_or_self("b").text()]].extend(inputs(&self.memory, line));
        }
        Lifetimes { users: users.into_iter().map(AtomicU32::new).collect(), held }
    }

    /// The steps, as (line, part), and what each waits for.
    fn order(&self) -> (Vec<(usize, usize)>, Tasks) {
        let numbering = self.memory.buffers.numbering();
        let numbers = |x: [Vec<&str>; 2]| x.map(|x| Vec::from_iter(x.iter().filter_map(|x| numbering.get(x).copied())));
        // Whoever reads a buffer that was put off may lay out those behind it, so it runs apart from lines that look at these.
        let mut behind = vec![BTreeSet::new(); numbering.len()];
        for line in self.lines.iter().filter(|line| line.put_off && !self.looks.is_empty()) {
            for &x in inputs(&self.memory, line) {
                let more = Vec::from_iter(
                    behind[x].iter().copied().chain(Some(x).filter(|&x| self.memory.buffers.at(x).sparse)),
                );
                behind[numbering[line.json["out"].get_or_self("b").text()]].extend(more);
            }
        }
        let deeper = |(step, [mut read, written]): (_, [Vec<usize>; 2])| {
            read.extend(Vec::from_iter(read.iter().chain(&written).flat_map(|&x| &behind[x])));
            (step, [read, written])
        };
        let uses = |i: usize| {
            let line = &self.lines[i];
            move_to(&line.place);
            if ["sumcheck", "lanes"].contains(&line.op) {
                let views = line.json.get("summands").map_or(&[][..], Json::list).iter().flat_map(|x| x["in"].list());
                let mut public = vec![];
                views.filter(|x| !x.or("secret", false)).for_each(|x| x.strings(&mut |name| public.push(name)));
                let outs @ [r, coef, phi] = ["r", "coef", "phi"].map(|key| line.json[key]["b"].text());
                let told = ["maskw", "told"].iter().filter_map(|key| line.json.get(key));
                let told = Vec::from_iter(told.map(|x| x["b"].text()));
                if (0..3).any(|j| outs[..j].contains(&outs[j]) || public.contains(&outs[j]))
                    || told.iter().any(|x| public.contains(x) || outs.contains(x))
                {
                    return vec![((i, 0), numbers([public, [&outs[..], &told].concat()]))];
                }
                let parts =
                    [[vec![], [&[r], &told[..]].concat()], [public, vec![coef]], [vec![r, coef], vec![phi]]];
                return parts.into_iter().zip(1..).map(|(x, part)| ((i, part), numbers(x))).collect();
            }
            if let Some(keys) = in_turn(line.op) {
                let mut written = vec![];
                keys.split(' ').filter_map(|key| line.json.get(key)).for_each(|x| x.strings(&mut |x| written.push(x)));
                let fed = self.lines.iter().take_while(|_| line.op == "handover").filter(|x| x.op == "feed");
                written.extend(fed.map(|x| x.json["in"]["b"].text())); // It waits for them.
                return vec![((i, 0), numbers([vec![], written]))];
            }
            let [mut read, mut written] = line.uses.clone();
            written.extend(
                read.extract_if(.., |x| ["bitfold", "unpack"].contains(&line.op) || self.memory.buffers.at(*x).sparse),
            );
            vec![((i, 0), [read, written])]
        };
        let uses = parallel(self.lines.len(), 1024, |i| Vec::from_iter(i.flat_map(uses).map(deeper)));
        let steps = Vec::from_iter(uses.iter().flatten().map(|x| x.0));
        (steps, tasks(numbering.len(), uses.iter().flatten().map(|x| (&x.1, 0))))
    }

    pub fn run_abreast(&mut self, lives: &Lifetimes) {
        let scope = bill::enter(1);
        let ((steps, tasks), model) = (self.order(), self.beside(self.transcript.clone()));
        let marks = Vec::from_iter(self.lines.iter().map(|_| OnceLock::new()));
        drop(scope);
        let task = |step: usize| {
            let (i, part) = steps[step];
            let (transcript, heard, prime, modulus, fed, routine): &(Transcript, Option<Heard>, _, _, _, Mutex<_>) =
                marks[i].get().unwrap();
            residue::adopt(*modulus);
            let routines = std::mem::take(&mut *routine.lock().unwrap());
            Machine { prime: *prime, fed: *fed, routines, ..model.beside(transcript.clone()) }.step(
                i,
                heard.as_ref().map(|x| (x, part)),
                lives,
            );
        };
        run_tasks(&tasks, &task, self.options.ahead, |step, wait| {
            let (i, line) = (steps[step].0, &self.lines[steps[step].0]);
            if in_turn(line.op).is_some() || line.passed {
                wait();
                (steps[step].1 < 2).then(|| self.step(i, None, lives));
                return true;
            }
            marks[i].get_or_init(|| {
                move_to(&line.place);
                let mut mark = if line.json.get("phi").is_some() && line.op != "foldweigh" {
                    self.transcript.again()
                } else {
                    self.transcript.clone()
                };
                _ = (self.pass(line), self.begin(line));
                let heard = ["sumcheck", "lanes"].contains(&line.op).then(|| self.hear(line));
                let routine = (line.op == "latetape").then(|| self.routines.clone()).unwrap_or_default();
                mark.proof = self.transcript.proof;
                (mark, heard, self.prime, residue::modulus_now(), self.fed, Mutex::new(routine))
            });
            false
        });
    }
}
