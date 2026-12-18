// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Buffers and views (MACHINE.md, section 2). Accesses are checked entry by entry, or for a whole view in expand.rs.

use crate::field::{F, bits_for};
use crate::hash::Strings;
use crate::json::Json;
use crate::parallel::{GRAIN, parallel};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Mutex, OnceLock};

/// An element, a list's entry, four words of bits or half an element of E.
#[repr(C, align(16))]
struct Cell([AtomicU64; 2]);
const _: () = assert!(cfg!(target_endian = "little") && align_of::<F>() <= 16);
type Cells = Arc<dyn AsRef<[Cell]> + Send + Sync>;
const UNDEFINED: u128 = u128::MAX;

/// Fresh pages cost more than the arithmetic on them. So large blocks are kept for reuse, by their power of two.
/// Huge pages were slower still. Each thread keeps small blocks for itself, as the system's lock is slow.
struct Pool([Mutex<usize>; 64]);

#[global_allocator]
static POOL: Pool = Pool([const { Mutex::new(0) }; 64]);

thread_local!(static SMALL: [std::cell::Cell<usize>; 17] = const { [const { std::cell::Cell::new(0) }; 17] });

fn small(layout: Layout) -> Option<usize> {
    (layout.size() < 1 << 16).then(|| bits_for(layout.size().max(layout.align()).max(16)))
}

static BLOCKS: [AtomicU64; 1 << 16] = [const { AtomicU64::new(0) }; 1 << 16];
static COUNT: AtomicU64 = AtomicU64::new(0);

/// Ends the process. Left to itself, Linux would take the pages back on one core.
pub fn exit(code: i32) -> ! {
    #[cfg(target_os = "linux")]
    std::thread::scope(|scope| {
        // SAFETY: this is the signature in libc.
        unsafe extern "C" {
            fn madvise(address: usize, bytes: usize, advice: i32) -> i32;
        }
        let next = || BLOCKS.get(COUNT.fetch_sub(1, Relaxed).wrapping_sub(1) as usize).map(|x| x.load(Relaxed));
        // SAFETY: these are whole pages of large blocks, which are never given back, and all work has ended.
        let drop_all = move || {
            std::iter::from_fn(next).for_each(|x| _ = unsafe { madvise(x as usize >> 12 << 12, 1 << (x % 64), 4) })
        };
        (0..crate::parallel::cores()).for_each(|_| _ = std::thread::Builder::new().spawn_scoped(scope, drop_all));
    });
    std::process::exit(code)
}

fn is_odd(layout: Layout) -> bool {
    layout.size() > isize::MAX as usize / 2 || layout.align() > 4096
}

// SAFETY: a block is either handed out or in one list, where it holds the address of the next. Its size and alignment suffice.
unsafe impl GlobalAlloc for Pool {
    #[inline(never)]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if is_odd(layout) {
            return unsafe { System.alloc(layout) };
        } else if let Some(bits) = small(layout) {
            return SMALL.with(|free| unsafe {
                if free[bits].get() == 0 {
                    let chunk = System.alloc(Layout::from_size_align_unchecked(1 << 17, 4096));
                    if chunk.is_null() {
                        return chunk;
                    }
                    (0..1 << 17 >> bits).rev().for_each(|i| self.dealloc(chunk.add(i << bits), layout));
                }
                free[bits].replace(*(free[bits].get() as *const usize)) as *mut u8
            });
        }
        let (mut first, size) = (self.0[bits_for(layout.size())].lock().unwrap(), layout.size().next_power_of_two());
        if *first == 0 {
            let block = unsafe { System.alloc(Layout::from_size_align_unchecked(size, 4096)) } as usize;
            if let Some(noted) = BLOCKS.get(COUNT.fetch_add(1, Relaxed) as usize).filter(|_| block != 0) {
                noted.store(block as u64 | size.ilog2() as u64, Relaxed);
            }
            return block as *mut u8;
        }
        let next = unsafe { *(*first as *const usize) };
        std::mem::replace(&mut *first, next) as *mut u8
    }

    #[inline(never)]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { self.alloc(layout) };
        if !block.is_null() {
            unsafe { block.write_bytes(0, layout.size()) };
        }
        block
    }

    #[inline(never)]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if is_odd(layout) {
            return unsafe { System.dealloc(block, layout) };
        } else if let Some(bits) = small(layout) {
            return unsafe { *(block as usize as *mut usize) = SMALL.with(|free| free[bits].replace(block as usize)) };
        }
        let mut first = self.0[bits_for(layout.size())].lock().unwrap();
        unsafe { *block.cast() = std::mem::replace(&mut *first, block as usize) };
    }
}

/// n cells with all bytes alike.
fn allocate(n: usize, byte: u8) -> Cells {
    let mut cells = Box::<[Cell]>::new_uninit_slice(n);
    let address = cells.as_mut_ptr() as usize;
    // SAFETY: the ranges are disjoint and cover all cells, and any bytes are a valid cell.
    unsafe {
        parallel(n, 4 * GRAIN, |range| (address as *mut Cell).add(range.start).write_bytes(byte, range.len()));
        Arc::new(cells.assume_init())
    }
}

/// Zeros that take memory only where they are written. Linux must be told not to reserve it.
#[cfg(target_os = "linux")]
fn untouched_zeros(n: usize) -> Cells {
    // SAFETY: these are the signatures in libc. Pages owns a fresh mapping of so many cells, until it is dropped.
    unsafe extern "C" {
        fn mmap(address: usize, bytes: usize, access: i32, flags: i32, file: i32, offset: isize) -> usize;
        fn munmap(address: usize, bytes: usize) -> i32;
    }
    struct Pages(usize, usize);
    impl AsRef<[Cell]> for Pages {
        fn as_ref(&self) -> &[Cell] {
            unsafe { std::slice::from_raw_parts(self.0 as *const Cell, self.1) }
        }
    }
    impl Drop for Pages {
        fn drop(&mut self) {
            unsafe { munmap(self.0, 16 * self.1) };
        }
    }
    let address = unsafe { mmap(0, 16 * n, 3, 0x4022, -1, 0) }; // MAP_NORESERVE | MAP_ANONYMOUS | MAP_PRIVATE
    assert!(address != usize::MAX, "there is no room for {n} entries");
    Arc::new(Pages(address, n))
}

#[cfg(not(target_os = "linux"))]
fn untouched_zeros(n: usize) -> Cells {
    // SAFETY: zeros are a valid cell.
    Arc::new(unsafe { Box::<[Cell]>::new_zeroed_slice(n).assume_init() })
}

pub fn extremes(cells: &[F]) -> [u128; 2] {
    let wider = |[low, high]: [u128; 2], x: [u128; 2]| [low.min(x[0]), high.max(x[1])];
    let part = |i: Range<usize>| cells[i].iter().map(|x| [x.0; 2]).fold([UNDEFINED, 0], wider);
    parallel(cells.len(), 4 * GRAIN, part).into_iter().fold([UNDEFINED, 0], wider)
}

/// Strings, the columns of bits that they give, once a line needed them, and whether they are packed bytes.
type Tossed = (Strings, OnceLock<Arc<Vec<[u64; 2]>>>, bool);

pub struct Buffer {
    pub name: &'static str,
    pub kind: &'static str,
    /// Cells on one card.
    pub n: usize,
    pub each: bool,
    pub copies: usize,
    /// Whether long runs of it may stay 0.
    pub sparse: bool,
    /// Whether only one line writes it.
    pub settled: bool,
    /// Apart from the above, which any thread may read at any time.
    state: UnsafeCell<State>,
}

#[derive(Default)]
pub struct State {
    cells: OnceLock<Cells>,
    /// The bits of the card that tell its copies apart, if some don't.
    apart: OnceLock<usize>,
    range: OnceLock<Option<[u128; 2]>>,
    /// Set once the lines that were put off have run after all.
    pub laid: OnceLock<()>,
    /// Bits that are still strings, unless a later line wrote cells.
    pub tossed: OnceLock<Tossed>,
    /// Set once a line defines all entries.
    full: OnceLock<()>,
}

// SAFETY: State is Sync, and only clear takes it for itself.
unsafe impl Sync for Buffer where State: Sync {}

impl std::ops::Deref for Buffer {
    type Target = State;
    fn deref(&self) -> &State {
        // SAFETY: see clear.
        unsafe { &*self.state.get() }
    }
}

impl Buffer {
    pub fn on(&self, card: usize) -> Run<'_> {
        let cells = self.cells.get_or_init(|| allocate(self.copies * self.n, UNDEFINED as u8));
        let first = (0..3).map(|b| (card >> b & 1) * self.card_strides()[b] as usize).sum();
        Run { name: self.name, cells: &(**cells).as_ref()[first..][..self.n] }
    }

    pub fn card_strides(&self) -> [i64; 3] {
        let apart = *self.apart.get().unwrap_or(&(self.copies - 1));
        [0, 1, 2].map(|b| ((apart >> b & 1) * self.n << (apart % (1 << b)).count_ones()) as i64)
    }

    /// All cells, for a line that writes them.
    pub fn room(&self) -> *mut [F] {
        self.on(0);
        (**self.cells.get().unwrap()).as_ref() as *const [Cell] as *mut [F]
    }

    /// All cells, and the strides of the card's bits. Nothing may write them meanwhile.
    /// This holds for what a line only reads, since lines that write a buffer run apart from it (flow.rs).
    pub unsafe fn flat(&self) -> (&[F], [i64; 3]) {
        // SAFETY: a cell is laid out like an element.
        (unsafe { &*self.room() }, self.card_strides())
    }

    /// The least and the largest entry, if they can't change.
    pub fn range(&self) -> Option<[u128; 2]> {
        let find = || Some(extremes(unsafe { self.flat() }.0)).filter(|x| x[1] != UNDEFINED);
        if self.settled && self.is_held() { *self.range.get_or_init(find) } else { None }
    }

    pub fn has_range(&self) -> bool {
        self.range.get().is_some()
    }

    /// For its only writer, which gives cards that agree in these bits the same entries.
    pub fn share(&self, apart: usize) {
        assert!(self.settled && !self.is_held());
        _ = (
            self.apart.set(apart),
            self.cells.set(allocate(self.n << apart.count_ones(), UNDEFINED as u8)),
            self.full.set(()),
        );
    }

    pub fn shared(&self) -> Run<'_> {
        ensure!(!self.each, "{} must be shared", self.name);
        self.on(0)
    }

    pub fn zero(&self) {
        if self.is_held() {
            (0..self.copies).for_each(|card| self.on(card).fill(1, |range| range.map(|_| F(0))));
        }
        let (n, _) = (self.copies * self.n, self.full.set(()));
        self.cells.get_or_init(|| allocate(n, 0));
    }

    /// For a buffer without cells, of which lines use little.
    pub fn zero_sparsely(&self) {
        let (n, _) = (self.copies * self.n, self.full.set(()));
        self.cells.get_or_init(|| if n >> 26 > 0 { untouched_zeros(n) } else { allocate(n, 0) });
    }

    /// For a line that is about to write so many different entries on each card, and doesn't read them.
    pub fn expect(&self, n: usize) {
        if n == self.n {
            _ = (self.on(0), self.full.set(()));
        }
    }

    pub fn is_full(&self) -> bool {
        self.full.get().is_some()
    }

    pub fn is_held(&self) -> bool {
        self.cells.get().is_some() || self.tossed.get().is_some()
    }

    pub fn still_tossed(&self) -> Option<&Tossed> {
        self.tossed.get().filter(|_| self.cells.get().is_none())
    }

    /// Hands out groups of 32 cells of bits, by their numbers on a card. As for flat, nothing may write them meanwhile.
    pub unsafe fn groups(&self, card: usize, range: Range<usize>, mut take: impl FnMut(usize, &[[u8; 16]; 32])) {
        ensure!(32 * range.end <= self.n, "a view leaves {}", self.name);
        match self.still_tossed() {
            Some((strings, ..)) => {
                strings.skip(card % self.copies * self.n / 2).pieces(512 * range.start..512 * range.end, |at, x| {
                    take(at / 512, x.as_chunks().0.try_into().unwrap())
                })
            }
            None => range.for_each(|g| take(g, &unsafe { self.on(card).bytes() }.as_chunks().0[g])),
        }
    }

    /// Nothing may use its cells or marks meanwhile, or keep a reference to them.
    pub unsafe fn clear(&self) {
        unsafe { *self.state.get() = State::default() }
    }

    /// The same buffer with nothing defined.
    pub fn blank(&self) -> Buffer {
        Buffer { state: Default::default(), ..*self }
    }
}

/// Consecutive entries on one card.
#[derive(Clone, Copy)]
pub struct Run<'a> {
    name: &'static str,
    cells: &'a [Cell],
}

#[cold]
fn refuse(name: &str, why: &str) -> ! {
    reject!("{why} {name}")
}

impl<'a> Run<'a> {
    pub fn len(self) -> usize {
        self.cells.len()
    }

    #[inline(always)]
    fn cell(self, i: usize) -> &'a Cell {
        self.cells.get(i).unwrap_or_else(|| refuse(self.name, "a view leaves"))
    }

    #[inline(always)]
    pub fn bits(self, i: usize) -> u128 {
        let Cell([low, high]) = self.cell(i);
        (high.load(Relaxed) as u128) << 64 | low.load(Relaxed) as u128
    }

    #[inline(always)]
    pub fn peek(self, i: usize) -> Option<F> {
        Some(F(self.bits(i))).filter(|x| x.0 != UNDEFINED)
    }

    #[inline(always)]
    pub fn get(self, i: usize) -> F {
        self.peek(i).unwrap_or_else(|| refuse(self.name, "the verifier has no value for an entry of"))
    }

    #[inline(always)]
    pub fn set(self, i: usize, x: impl Into<F>) {
        let (F(x), Cell([low, high])) = (x.into(), self.cell(i));
        low.store(x as u64, Relaxed);
        high.store((x >> 64) as u64, Relaxed);
    }

    pub fn read(self) -> Vec<F> {
        (0..self.len()).map(|i| self.get(i)).collect()
    }

    /// All cells as they lie, defined or not. Nothing may write them meanwhile.
    pub unsafe fn bytes(self) -> &'a [[u8; 16]] {
        // SAFETY: a cell is 16 bytes in this order; see flat.
        unsafe { std::slice::from_raw_parts(self.cells.as_ptr().cast(), self.cells.len()) }
    }

    pub fn write(self, start: usize, values: impl IntoIterator<Item: Into<F>>) {
        (start..).zip(values).for_each(|(i, x)| self.set(i, x));
    }

    /// Sets all entries, a range at a time. The cost of one entry is counted in field operations.
    pub fn fill<I: IntoIterator<Item: Into<F>>>(self, cost: usize, values: impl Fn(Range<usize>) -> I + Sync) {
        parallel(self.len(), GRAIN.div_ceil(cost), |range| self.write(range.start, values(range)));
    }
}

/// A view treats the card as its dim 0, ahead of the instruction's dims.
#[derive(Clone)]
pub struct View<'a> {
    pub buffer: &'a Buffer,
    pub offset: i64,
    pub strides: Vec<i64>,
    pub list: Option<(Box<View<'a>>, i64)>,
}

impl<'a> View<'a> {
    pub fn depends_on(&self, dim: usize) -> bool {
        let through_list = self.list.as_ref().is_some_and(|(list, _)| list.depends_on(dim));
        self.strides[dim] != 0 || through_list || dim == 0 && self.buffer.each
    }

    /// The n entries that start at a spot.
    pub fn run(&self, card: usize, n: usize) -> Run<'a> {
        let Run { name, cells } = self.buffer.on(card);
        let start = self.offset + self.strides[0] * card as i64;
        ensure!(start >= 0 && start as usize + n <= cells.len(), "{n} entries from {start} leave {name}");
        Run { name, cells: &cells[start as usize..][..n] }
    }
}

#[derive(Clone, Copy)]
pub struct Memory {
    pub cards: usize,
    pub buffers: crate::flow::Table<Buffer>,
}

impl Memory {
    pub fn declare(&mut self, line: &Json) {
        let (name, kind, each) = (line["name"].text(), line["kind"].text(), line.or("each", false));
        let n = match kind {
            "field" | "int" | "planes" | "list" | "raw" => line["n"].size(),
            #[cfg(feature = "chain")]
            "g127" => line["n"].size(),
            "bits" if line["n"].size().is_multiple_of(32) => line["n"].size(),
            "ext" => 2 * line["n"].size(),
            "tree" | "matrix" => 0,
            _ => reject!("{name} has a bad kind or size"),
        };
        let copies = if each { self.cards } else { 1 };
        let buffer = Buffer { name, kind, n, each, copies, sparse: false, settled: false, state: Default::default() };
        ensure!(unsafe { self.buffers.insert(name, buffer) }.is_none(), "{name} is declared twice");
    }

    pub fn buffer(&self, name: &Json, kinds: &str) -> &Buffer {
        let Some(buffer) = self.buffers.get(name.text()) else { reject!("{} is not declared", name.text()) };
        let meant = |kind| if crate::parallel::over_g() && ["field", "int"].contains(&kind) { "g127" } else { kind };
        ensure!(kinds.split(' ').any(|x| meant(x) == buffer.kind), "the kind of {} is not among: {kinds}", buffer.name);
        // Bits are written whole, by lines that ask for "new bits" or take other kinds too.
        ensure!(kinds != "bits" || buffer.is_held(), "the verifier has no value for an entry of {}", buffer.name);
        buffer
    }

    pub fn view(&self, json: &Json, dims: usize, kinds: &str) -> View<'_> {
        let mut strides = vec![json.only("b o c s l ls secret pow").or("c", 0)];
        strides.extend(json.get("s").map_or(vec![0; dims], |s| s.list().iter().map(Json::to).collect()));
        ensure!(strides.len() == 1 + dims, "a view needs one stride for each dim");
        let list = json.get("l").map(|list| (Box::new(self.view(list, dims, "list")), json.or("ls", 0)));
        View { buffer: self.buffer(&json["b"], kinds), offset: json.or("o", 0), strides, list }
    }

    pub fn spot(&self, json: &Json, kind: &str) -> View<'_> {
        let (spot, cells) = (self.view(json.only("b o c"), 0, kind), if kind == "ext" { 2 } else { 1 });
        View { offset: cells * spot.offset, strides: vec![cells * spot.strides[0]], ..spot }
    }

    /// n elements at a spot that is the same on all cards.
    pub fn shared(&self, json: &Json, n: usize) -> Run<'_> {
        self.shared_of("field", json, n)
    }

    pub fn shared_of(&self, kind: &str, json: &Json, n: usize) -> Run<'_> {
        let spot = self.spot(json, kind);
        ensure!(!spot.depends_on(0), "the spot in {} must not depend on the card", spot.buffer.name);
        spot.run(0, n)
    }

    /// n elements at a spot, once for each card if it depends on the card.
    pub fn runs(&self, json: &Json, n: usize) -> Vec<Run<'_>> {
        let spot = self.spot(json, "field");
        let cards = if spot.depends_on(0) { self.cards } else { 1 };
        ensure!(cards == 1 || spot.buffer.each || spot.strides[0].abs() >= n as i64, "the cards' runs overlap");
        (0..cards).map(|card| spot.run(card, n)).collect()
    }

    /// The same, where every card needs a run of its own.
    pub fn own_runs(&self, json: &Json, n: usize) -> Vec<Run<'_>> {
        let runs = self.runs(json, n);
        ensure!(runs.len() == self.cards, "the spot in {} must depend on the card", json["b"].text());
        runs
    }
}
