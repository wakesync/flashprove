// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! One way to use all cores.

use crate::residue::{Modulus, adopt, modulus_now};
use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::ops::Range;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering::SeqCst};
use std::sync::mpsc::{Sender, channel};
use std::sync::{Arc, Condvar, LazyLock, Mutex, Once, OnceLock};
use std::thread::{self, Thread};

#[cfg(not(panic = "abort"))]
compile_error!("a panic must end the process, since helpers may still run the task");

/// About as many field operations as are worth a thread.
pub const GRAIN: usize = 1 << 14;

type Task<'a> = &'a (dyn Fn(usize) + Sync);

struct Job {
    task: *const (dyn Fn(usize) + Sync),
    count: usize,
    woken: AtomicUsize,
    taken: AtomicUsize,
    done: AtomicUsize,
    owner: Thread,
    place: crate::Place,
    rank: u32,
    label: usize,
    modulus: Modulus,
    over_g: bool,
}

// SAFETY: the task is Sync, and so are all other fields.
unsafe impl Send for Job {}
unsafe impl Sync for Job {}

/// Pieces of lines that have begun, and lines that may begin. Earlier lines go first.
struct Queue {
    jobs: Vec<Arc<Job>>,
    ready: BinaryHeap<Reverse<u32>>,
    run: Option<Task<'static>>,
}

static QUEUE: Mutex<Queue> = Mutex::new(Queue { jobs: Vec::new(), ready: BinaryHeap::new(), run: None });
static IDLE: Condvar = Condvar::new();
/// Tasks that helpers have been offered, and have not left.
static BUSY: AtomicUsize = AtomicUsize::new(0);
static ASLEEP: AtomicUsize = AtomicUsize::new(0);
static HELPERS: Once = Once::new();
static ONE_MORE: Once = Once::new();
thread_local!(static RANK: Cell<u32> = const { Cell::new(0) });
thread_local!(static OVER_G: Cell<bool> = const { Cell::new(false) });

/// Whether this work belongs to a line that runs over the field G. Jobs pass it on to their pieces.
pub fn over_g() -> bool {
    cfg!(feature = "chain") && OVER_G.get()
}

pub fn with_g<T>(over_g: bool, work: impl FnOnce() -> T) -> T {
    let before = OVER_G.replace(over_g);
    let result = work();
    OVER_G.set(before);
    result
}

pub fn cores() -> usize {
    let most = if std::env::args().any(|x| x == "--inputs") { 24 } else { usize::MAX }; // A prover waits for their end.
    thread::available_parallelism().map_or(1, usize::from).min(most)
}

fn wake(n: usize) {
    (0..n.min(ASLEEP.load(SeqCst))).for_each(|_| IDLE.notify_one());
}

fn help() {
    loop {
        let mut queue = QUEUE.lock().unwrap();
        let job = queue.jobs.iter().filter(|job| job.left() > 0).min_by_key(|job| job.rank).cloned();
        if let Some(job) = job.filter(|job| queue.ready.peek().is_none_or(|x| job.rank <= x.0)) {
            drop(queue);
            crate::move_to(&job.place);
            RANK.set(job.rank);
            job.work();
        } else if let Some(Reverse(i)) = queue.ready.pop() {
            let run = queue.run.unwrap();
            drop(queue);
            RANK.set(i);
            run(i as usize);
            BUSY.fetch_sub(1, SeqCst);
        } else {
            ASLEEP.fetch_add(1, SeqCst);
            drop(IDLE.wait(queue));
            ASLEEP.fetch_sub(1, SeqCst);
        }
    }
}

/// For each task, one more than the number of those that it waits for, and those that wait for it.
pub struct Tasks {
    pub waits: Vec<AtomicU32>,
    pub next: Vec<Vec<u32>>,
}

/// Visits the tasks in order, at most so many ahead of an unfinished one. A visit may wait and do the task itself.
pub fn run_tasks(tasks: &Tasks, task: Task, ahead: usize, mut visit: impl FnMut(usize, &dyn Fn()) -> bool) {
    let (n, owner, awaited) = (tasks.waits.len(), thread::current(), AtomicUsize::new(usize::MAX));
    let done = Vec::from_iter((0..n).map(|_| AtomicBool::new(false)));
    let offer = |ready: Vec<u32>, own: usize| {
        if !ready.is_empty() {
            BUSY.fetch_add(ready.len(), SeqCst);
            QUEUE.lock().unwrap().ready.extend(ready.iter().copied().map(Reverse));
            wake(ready.len() - own);
        }
    };
    let finish = |i: usize, own: usize| {
        offer(
            tasks.next[i].iter().copied().filter(|&j| tasks.waits[j as usize].fetch_sub(1, SeqCst) == 1).collect(),
            own,
        );
        done[i].store(true, SeqCst);
        let awaited = awaited.load(SeqCst);
        if awaited == i || tasks.next[i].last() >= Some(&(awaited as u32)) && tasks.next[i].contains(&(awaited as u32))
        {
            owner.unpark();
        }
    };
    let run: Task = &|i| {
        task(i);
        finish(i, 1);
    };
    let until = |i: usize, holds: &dyn Fn() -> bool| {
        awaited.store(i, SeqCst);
        while !holds() {
            thread::park();
        }
    };
    // SAFETY: only the lifetime changes. All helpers leave it before this function returns, and a panic ends the process.
    let other = QUEUE.lock().unwrap().run.replace(unsafe { std::mem::transmute::<Task, Task<'static>>(run) });
    assert!(other.is_none());
    HELPERS.call_once(|| (1..cores()).for_each(|_| _ = thread::spawn(help)));
    ONE_MORE.call_once(|| _ = thread::spawn(help));
    for i in 0..n + ahead {
        if let Some(old) = i.checked_sub(ahead).filter(|&old| !done[old].load(SeqCst)) {
            until(old, &|| done[old].load(SeqCst));
        }
        if i >= n {
        } else if visit(i, &|| until(i, &|| tasks.waits[i].load(SeqCst) == 1)) {
            finish(i, 0);
        } else if tasks.waits[i].fetch_sub(1, SeqCst) == 1 {
            offer(vec![i as u32], 0);
        }
    }
    while BUSY.load(SeqCst) > 0 {
        thread::yield_now();
    }
    QUEUE.lock().unwrap().run = None;
}

impl Job {
    fn left(&self) -> usize {
        self.count.saturating_sub(self.taken.load(SeqCst))
    }

    /// Wakes up to four more helpers, one for each piece at most, then takes pieces until none is left.
    fn work(&self) {
        let _s = crate::bill::enter(self.label);
        adopt(self.modulus);
        wake((self.woken.fetch_add(4, SeqCst)..self.count).len().min(self.left()).min(4));
        while let Some(i) = Some(self.taken.fetch_add(1, SeqCst)).filter(|&i| i < self.count) {
            // SAFETY: the owner keeps the task alive until every piece is done, and a panic ends the process.
            with_g(self.over_g, || unsafe { (*self.task)(i) });
            if self.done.fetch_add(1, SeqCst) + 1 == self.count {
                self.owner.unpark();
            }
        }
    }
}

/// Runs checks one after the other, on a thread of their own. One that fails ends the process.
pub fn aside(check: impl FnOnce() + Send + 'static) {
    static CHECKS: LazyLock<Sender<Box<dyn FnOnce() + Send>>> = LazyLock::new(|| {
        let (to, from) = channel::<Box<dyn FnOnce() + Send>>();
        thread::spawn(|| from.into_iter().for_each(|check| check()));
        to
    });
    let place = crate::place();
    CHECKS.send(Box::new(move || (crate::move_to(&place), check()).1)).unwrap()
}

/// Waits for all of them.
pub fn all_checked() {
    let (to, from) = channel();
    aside(move || to.send(()).unwrap());
    from.recv().unwrap()
}

/// Cuts 0..n into ranges of the given length, and returns their results in order.
pub fn parallel<T: Send + Sync>(n: usize, length: usize, f: impl Fn(Range<usize>) -> T + Sync) -> Vec<T> {
    let count = n.div_ceil(length);
    let results: Vec<OnceLock<T>> = (0..count).map(|_| OnceLock::new()).collect();
    let task: Task = &|i| _ = results[i].set(f(i * length..n.min((i + 1) * length)));
    if count > 1 {
        // SAFETY: only the lifetime changes; see Job::work.
        let task = unsafe { std::mem::transmute::<Task, Task<'static>>(task) };
        let job = Arc::new(Job {
            task,
            count,
            woken: 1.into(),
            taken: 0.into(),
            done: 0.into(),
            owner: thread::current(),
            place: crate::place(),
            label: crate::bill::label(),
            rank: RANK.get(),
            modulus: modulus_now(),
            over_g: over_g(),
        });
        HELPERS.call_once(|| (1..cores()).for_each(|_| _ = thread::spawn(help)));
        QUEUE.lock().unwrap().jobs.push(job.clone());
        job.work();
        while job.done.load(SeqCst) < count {
            thread::park();
        }
        QUEUE.lock().unwrap().jobs.retain(|other| !Arc::ptr_eq(other, &job));
    } else {
        (0..count).for_each(task);
    }
    results.into_iter().map(|result| result.into_inner().unwrap()).collect()
}
