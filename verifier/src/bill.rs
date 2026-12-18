// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! With --bill, the CPU time of all threads by line.

use std::cell::Cell;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

static SUMS: OnceLock<Vec<AtomicU64>> = OnceLock::new();
thread_local!(static NOW: Cell<(usize, u64)> = const { Cell::new((0, 0)) });

// SAFETY: libc writes two words or less.
unsafe extern "C" {
    safe fn clock_gettime(which: i32, seconds_and_rest: &mut [u64; 2]) -> i32;
}

/// This thread's nanoseconds so far.
fn clock() -> u64 {
    let mut spent = [0, 0];
    clock_gettime(3, &mut spent);
    spent.into_iter().fold(0, |whole, part| whole * 10u64.pow(9) + part)
}

pub fn start(lines: usize, asked: bool) {
    if asked {
        _ = SUMS.set((0..lines + 2).map(|_| AtomicU64::new(0)).collect());
    }
}

pub fn label() -> usize {
    NOW.get().0
}

fn switch(to: usize) -> usize {
    let (from, since) = NOW.get();
    let Some(sums) = SUMS.get() else { return from };
    let now = clock();
    sums[from].fetch_add(now - since, Relaxed);
    NOW.set((to, now));
    from
}

pub struct Scope(usize);

impl Drop for Scope {
    fn drop(&mut self) {
        switch(self.0);
    }
}

pub fn enter(label: usize) -> Scope {
    Scope(switch(label))
}

pub fn print() {
    let Some(sums) = SUMS.get() else { return };
    switch(0);
    let spent = sums.iter().map(|x| x.load(Relaxed) / 1000);
    spent.enumerate().skip(2).filter(|x| x.1 > 0).for_each(|(i, x)| eprintln!("{x} us  line {i}"));
}
