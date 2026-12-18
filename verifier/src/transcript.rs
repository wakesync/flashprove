// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Reads the proof and derives coins from it (MACHINE.md, section 1).
//! Checks: each proof of work, a toss before coins, and that no string serves twice.

use crate::field::Field;
use crate::hash::{Digest, Strings, Tag, chain, hash, hex, number};
use std::io::Read;
use std::ops::Range;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Arc, Mutex};

static BLIND: AtomicBool = AtomicBool::new(false);
/// A proof that is read as it is written.
static COMING: Mutex<Option<Vec<u8>>> = Mutex::new(None);

pub fn follow() -> &'static [u8] {
    *COMING.lock().unwrap() = Some(Vec::with_capacity(1 << 30));
    &[]
}

pub fn random() -> Digest {
    let mut seed = [0; 32];
    std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").unwrap(), &mut seed).unwrap();
    seed
}

/// Random bytes in place of a proof, to try a tape. They are small, so that any sixteen are a residue. Nothing is checked then, and no verdict is given.
pub fn blind(seed: Option<u64>) -> &'static [u8] {
    let seed = seed.map_or_else(random, |x| hash(&[&x.to_le_bytes()], Tag::File));
    BLIND.store(true, Relaxed);
    Strings { seed, first: 0, tag: Tag::String }.items(0..1 << 28, 1, |x| x[0] % 32).leak()
}

pub fn go_blind() {
    BLIND.store(true, Relaxed)
}

pub fn is_blind() -> bool {
    BLIND.load(Relaxed)
}

#[derive(Clone, Copy, Default, PartialEq)]
pub struct Mark {
    pub state: Digest,
    /// How many bytes have been read, and how many of the last of these are pending.
    pub at: usize,
    pub pending: usize,
}

#[derive(Clone)]
pub struct Transcript {
    pub proof: &'static [u8],
    mark: Mark,
    /// The latest toss and the strings taken from it, unless something has been sent since.
    toss: Option<(Digest, Arc<Mutex<Vec<Range<usize>>>>)>,
    trace: bool,
    /// Whether the inputs have what it reads.
    known: bool,
}

impl Transcript {
    pub fn new(proof: &'static [u8], trace: bool) -> Self {
        Transcript { proof, mark: Mark::default(), toss: None, trace, known: false }
    }

    pub fn mark(&self) -> Mark {
        self.mark
    }

    /// For a line that will read the same a second time.
    pub fn again(&self) -> Transcript {
        Transcript { toss: self.toss.as_ref().map(|x| (x.0, Arc::default())), known: true, ..*self }
    }

    pub fn has_begun(&self) -> bool {
        self.mark.state != [0; 32]
    }

    fn step(&mut self, name: &str, pieces: &[&[u8]]) {
        (self.mark.state, self.toss) = (chain(&self.mark.state, name, pieces), None);
        if self.trace {
            println!("{}: {name} {}", crate::place(), hex(&self.mark.state));
        }
    }

    pub fn begin(&mut self, name: &str, pieces: &[&[u8]]) {
        ensure!(!self.has_begun(), "the transcript has begun already");
        self.step(name, pieces);
    }

    pub fn chain(&mut self, name: &str, bytes: &[u8]) {
        ensure!(self.has_begun(), "batch or once must come first");
        self.step(name, &[bytes]);
    }

    fn flush(&mut self) {
        let pending = std::mem::take(&mut self.mark.pending);
        if pending > 0 {
            self.chain("m", &self.proof[self.mark.at - pending..self.mark.at]);
        }
    }

    fn take(&mut self, n: usize) -> &'static [u8] {
        self.mark.at += n;
        if self.proof.len() < self.mark.at
            && let Some(all) = COMING.lock().unwrap().as_mut()
        {
            crate::tape::tell();
            ensure!(self.mark.at < all.capacity(), "the proof is too large");
            std::io::stdin().take(self.mark.at.saturating_sub(all.len()) as u64).read_to_end(all).unwrap();
            // SAFETY: these bytes stay where and as they are, since the vector only grows within its capacity.
            self.proof = unsafe { std::slice::from_raw_parts(all.as_ptr(), all.len()) };
        }
        self.proof.get(self.mark.at - n..self.mark.at).unwrap_or_else(|| reject!("the proof ends too soon"))
    }

    /// Bytes that are written but not sent. The machine flushes wherever these can follow a message.
    pub fn read(&mut self, n: usize) -> &'static [u8] {
        self.flush();
        self.take(n)
    }

    pub fn receive_bytes(&mut self, n: usize) -> &'static [u8] {
        self.mark.pending += n;
        self.toss = None;
        self.take(n)
    }

    pub fn receive_elements(&mut self, n: usize) -> &'static [u8] {
        let bytes = self.receive_bytes(16 * n);
        if !crate::parallel::over_g() && !self.known {
            crate::tape::sent(bytes);
        }
        bytes
    }

    pub fn receive<T: Field>(&mut self, n: usize) -> Vec<T> {
        self.receive_elements(n).chunks(16).map(T::decode).collect()
    }

    pub fn toss(&mut self, work: usize) {
        assert!(work <= 40, "too much work");
        self.flush();
        if work > 0 {
            let (nonce, last) = (self.read(8), (1 << (work + 9)) - 1);
            let tried = |v: u64| hash(&[&self.mark.state, &v.to_le_bytes()], Tag::Work);
            let (v, passes) = (number(nonce) as u64, |v| number(&tried(v)[..8]).is_multiple_of(1 << work));
            ensure!(
                is_blind() || v <= last && passes(v) || v == last && !(0..last).any(passes),
                "the proof of work fails"
            );
            ensure!(v <= last || COMING.lock().unwrap().is_none(), "it is out of step, and would wait for good");
            self.chain("c", nonce);
        }
        let seed = self.mark.state;
        self.chain("drawn", &[]);
        self.toss = Some((seed, Arc::default()));
        (!self.known).then(|| crate::tape::tossed(seed));
    }

    /// n strings that nothing else may read.
    pub fn strings(&mut self, first: usize, n: usize) -> Strings {
        let Some((seed, taken)) = &mut self.toss else { panic!("coins are drawn without a toss before them") };
        let mut taken = taken.lock().unwrap();
        assert!(taken.iter().all(|old| old.end.min(first + n) <= old.start.max(first)), "a string is read twice");
        taken.push(first..first + n);
        Strings { seed: *seed, first, tag: Tag::String }
    }

    pub fn coins<T: Field>(&mut self, n: usize) -> Vec<T> {
        self.strings(0, n).coins(0..n)
    }

    /// n elements that come in turns of the given size, each followed by a toss. The filler is dropped.
    pub fn turns<T: Field>(&mut self, n: usize, size: usize, work: usize) -> Vec<T> {
        let mut elements = Vec::new();
        for _ in 0..n.div_ceil(size) {
            elements.extend(self.receive::<T>(size));
            self.toss(work);
        }
        elements.truncate(n);
        elements
    }
}
