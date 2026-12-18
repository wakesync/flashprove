// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Each thread keeps small blocks of its own. Fresh pages cost more than their use, so they are large, and nothing is given back.
//! The lists are adapted from an earlier verifier of this tree. Not translated or proved.
use std::alloc::{GlobalAlloc, Layout};
use std::{cell::Cell, mem::replace, ops::Range, sync::Mutex};

const SMALL: usize = 1 << 14;
const AHEAD: usize = if cfg!(unix) { 0 } else { 1 << 24 };

// For each small size, a list of free blocks, each beginning with the next one's address, and the bytes on it.
thread_local!(static OWN: [Cell<(usize, usize)>; 28] = const { [const { Cell::new((0, 0)) }; 28] });
/// Full lists, linked by their second words; the first and last addresses of so many free stretches, in order; and what was never used.
struct Spare { lists: [usize; 28], free: [[usize; 2]; 4096], count: usize, fresh: Range<usize> }
static SPARE: Mutex<Spare> = Mutex::new(Spare { lists: [0; _], free: [[0; 2]; _], count: 0, fresh: 1 << 44..1 << 44 });

/// The address of new zeros, if possible this one, or all ones.
#[cfg(unix)]
fn grow(at: usize, size: usize) -> usize {
    // SAFETY: these are the C library's signatures. The calls change no byte.
    unsafe extern "C" {
        safe fn mmap(at: usize, size: usize, rights: i32, kind: i32, file: i32, offset: i64) -> usize;
        safe fn madvise(at: usize, size: usize, advice: i32) -> i32;
    }
    let at = mmap(at, size, 3, 0x22, -1, 0);
    (madvise(at, size, 14), at).1
}

#[cfg(not(unix))]
fn grow(_: usize, size: usize) -> usize {
    std::arch::wasm64::memory_grow::<0>(size >> 16).saturating_mul(1 << 16)
}

impl Spare {
    /// The block, or 0, and how many of its first bytes have been used.
    fn take(&mut self, size: usize) -> (usize, usize) {
        let n = self.count;
        if let Some(i) = (0..n).filter(|&i| self.free[i][1] - self.free[i][0] >= size).min_by_key(|&i| self.free[i][1] - self.free[i][0]) {
            self.free[i][0] += size;
            let [next, end] = self.free[i];
            if next == end {
                self.free.copy_within(i + 1..n, i);
                self.count -= 1;
            }
            return (next - size, size);
        }
        if self.fresh.len() < size + AHEAD {
            let more = size.next_multiple_of(1 << 24);
            match grow(self.fresh.end, more) {
                usize::MAX => return (0, 0),
                at if at == self.fresh.end => self.fresh.end += more,
                at => self.fresh = at..at + more,
            }
        }
        let mut at = self.fresh.start;
        if n > 0 && self.free[n - 1][1] == at {
            (at, self.count) = (self.free[n - 1][0], n - 1);
        }
        (at, replace(&mut self.fresh.start, at + size) - at)
    }

    /// Joins the block to its neighbours. It is lost if the table is full.
    fn give(&mut self, at: usize, size: usize) {
        let n = self.count;
        let i = self.free[..n].partition_point(|x| x[1] < at);
        let j = self.free[..n].partition_point(|x| x[0] <= at + size);
        if n < 4096 || i < j {
            let all = self.free[i..j].iter().fold([at, at + size], |a, x| [a[0].min(x[0]), a[1].max(x[1])]);
            self.free.copy_within(j..n, i + 1);
            (self.free[i], self.count) = (all, n + 1 + i - j);
        }
    }
}

/// The list and its blocks' size. There are four to each power of 2.
fn small(layout: Layout) -> Option<(usize, usize)> {
    let lines = (layout.size() - 1) / 64;
    let shift = (lines | 4).ilog2() as usize - 2;
    (layout.size() <= SMALL).then(|| (4 * shift + (lines >> shift), (lines >> shift) + 1 << shift + 6))
}

unsafe fn take(layout: Layout) -> (usize, usize) {
    if layout.align() > 64 {
        return (0, 0);
    }
    let Some((shelf, size)) = small(layout) else { return SPARE.lock().unwrap().take(layout.size().next_multiple_of(64)) };
    OWN.with(|own| unsafe {
        let (mut first, mut bytes) = own[shelf].get();
        if bytes == 0 {
            let spare = &mut *SPARE.lock().unwrap();
            (first, bytes) = (spare.lists[shelf], 4 * SMALL / size * size);
            if first != 0 {
                spare.lists[shelf] = *((first + 8) as *const usize);
            } else {
                first = spare.take(bytes).0;
                if first == 0 {
                    return (0, 0);
                }
                (first..first + bytes).step_by(size).for_each(|at| *(at as *mut usize) = at + size);
            }
        }
        own[shelf].set((*(first as *const usize), bytes - size));
        (first, layout.size())
    })
}

#[global_allocator]
static SHELVES: Shelves = Shelves;
struct Shelves;

// SAFETY: a block is aligned to 64 and has 64 bytes or more. It is fresh, in one free stretch, on one list or in use.
// A list ends by its count of bytes, and all spare lists of one size have the same.
unsafe impl GlobalAlloc for Shelves {
    #[inline(never)]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { take(layout) }.0 as *mut u8
    }

    #[inline(never)]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let (block, used) = unsafe { take(layout) };
        (used > 0).then(|| unsafe { (block as *mut u8).write_bytes(0, used) });
        block as *mut u8
    }

    #[inline(never)]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let Some((shelf, size)) = small(layout) else { return SPARE.lock().unwrap().give(block as usize, layout.size().next_multiple_of(64)) };
        OWN.with(|own| unsafe {
            let (first, mut bytes) = own[shelf].get();
            if bytes + size > 4 * SMALL {
                let mut spare = SPARE.lock().unwrap();
                *((first + 8) as *mut usize) = replace(&mut spare.lists[shelf], first);
                bytes = 0;
            }
            *(block as *mut usize) = first;
            own[shelf].set((block as usize, bytes + size));
        })
    }
}
