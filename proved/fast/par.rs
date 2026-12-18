// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Stands in for src/par.rs, and is trusted to compute the same. Threads share the parts. A panic in any of them ends the program.
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::{cell::Cell, ops::Range, sync::Condvar, sync::Mutex};

struct Job<'a> { part: &'a (dyn Fn(usize) + Sync), left: AtomicUsize, depth: usize }

/// The jobs with the parts that nobody has taken.
static OPEN: Mutex<Vec<(&Job, Range<usize>)>> = Mutex::new(Vec::new());
/// Counts, under that lock, how often a job has begun or ended.
static NEWS: (AtomicUsize, Condvar) = (AtomicUsize::new(0), Condvar::new());
thread_local!(static DEPTH: Cell<usize> = const { Cell::new(0) });

fn tell(begun: Option<(&'static Job, Range<usize>)>) {
    let mut open = OPEN.lock().unwrap();
    open.extend(begun);
    NEWS.0.fetch_add(1, SeqCst);
    drop(open);
    NEWS.1.notify_all()
}

/// Does parts till none is left, only of jobs deeper than the thread is, so that its stack stays short.
fn work(left: &AtomicUsize) {
    let depth = DEPTH.get();
    loop {
        let seen = NEWS.0.load(SeqCst);
        if left.load(SeqCst) == 0 {
            return DEPTH.set(depth);
        }
        let mut open = OPEN.lock().unwrap();
        if let Some((job, i)) = open.iter_mut().find(|x| x.0.depth > depth).map(|x| (x.0, x.1.next().unwrap())) {
            open.retain(|x| !x.1.is_empty());
            drop(open);
            DEPTH.set(job.depth);
            (job.part)(i);
            if job.left.fetch_sub(1, SeqCst) == 1 {
                tell(None)
            }
        } else if (drop(open), (0..SPINS).all(|_| (std::hint::spin_loop(), NEWS.0.load(SeqCst) == seen).1)).1 {
            drop(NEWS.1.wait_while(OPEN.lock().unwrap(), |_| NEWS.0.load(SeqCst) == seen))
        }
    }
}
const SPINS: usize = if cfg!(unix) { 1 << 11 } else { 1 << 16 };

/// All that further threads do. In a browser run.mjs calls it.
#[unsafe(no_mangle)]
pub extern "C" fn help() {
    work(&AtomicUsize::new(1))
}

pub fn map<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if n < 2 {
        return (0..n).map(f).collect();
    }
    #[cfg(unix)]
    if NEWS.0.load(SeqCst) == 0 {
        let cores = std::thread::available_parallelism().map_or(1, usize::from);
        (1..cores.min(16)).for_each(|_| drop(std::thread::Builder::new().stack_size(1 << 23).spawn(|| help())));
    }
    let out = Vec::from_iter((0..n).map(|_| Mutex::new(None)));
    let job = Job { part: &|i| *out[i].lock().unwrap() = Some(f(i)), left: n.into(), depth: DEPTH.get() + 1 };
    // SAFETY: the list drops the job with its last part, and whoever has a part lets go of the job as it counts down. Only at 0 does this go on.
    tell(Some((unsafe { std::mem::transmute(&job) }, 0..n)));
    work(&job.left);
    out.into_iter().map(|x| x.into_inner().unwrap().unwrap()).collect()
}
