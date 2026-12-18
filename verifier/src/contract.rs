// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The line sum on large arrays: sums of products over many dims, taken in an order that costs little.

use crate::address::{Address, Affine, List, Numbers, Set, Tiles, members, size};
use crate::field::{F, Field, bits_for, dots, eq_table};
use crate::parallel::{GRAIN, parallel};
use std::marker::PhantomData;
use std::sync::{Arc, Mutex};

#[derive(Clone)]
pub enum Kind<'a, T> {
    /// Entries that were checked. If all that lie within reach were, it is clean.
    Cells(&'a [T], bool),
    Own(Arc<Vec<T>>),
    /// eq(r, the address).
    Eq(&'a [T]),
    /// Points to the power of the address. Its one list only tells which point.
    Powers(Arc<Vec<T>>),
    /// A buffer that is put off.
    Late(&'static str),
    /// 1 where the address is 0. Its strides are those of digits, and its one list is taken away.
    Digits,
}

#[derive(Clone)]
pub struct Factor<'a, T> {
    pub kind: Kind<'a, T>,
    pub address: Address<'a>,
}

/// For every index, out gains scale x the product of the factors.
#[derive(Clone)]
pub struct Sum<'a, T> {
    pub dims: Vec<usize>,
    pub factors: Vec<Factor<'a, T>>,
    pub out: Address<'a>,
    pub scale: T,
}

/// Where sums go. Unless it adds, each entry is named once.
pub struct Sink<'a, T> {
    first: *mut T,
    len: usize,
    pub add: bool,
    lock: Mutex<PhantomData<&'a mut [T]>>,
}

// SAFETY: threads write different entries, or hold the lock.
unsafe impl<T: Send> Sync for Sink<'_, T> {}

impl<'a, T: Field> Sink<'a, T> {
    /// Nothing else may use the entries meanwhile.
    pub unsafe fn new(all: *mut [T], add: bool) -> Sink<'a, T> {
        Sink { first: all.cast(), len: all.len(), add, lock: Mutex::default() }
    }

    pub fn of(all: &'a mut [T], add: bool) -> Sink<'a, T> {
        // SAFETY: they are borrowed.
        unsafe { Sink::new(all, add) }
    }

    /// The thread must have the entry alone, or hold the lock.
    #[inline(always)]
    pub unsafe fn put(&self, i: i64, x: T) {
        ensure!((i as usize) < self.len, "a view leaves its buffer");
        // SAFETY: the entry is inside, and this thread has it alone.
        unsafe { *self.first.add(i as usize) = if self.add { *self.first.add(i as usize) + x } else { x } }
    }

    /// As for put.
    unsafe fn put_run(&self, first: i64, values: &[T]) {
        ensure!(first >= 0 && first as usize + values.len() <= self.len, "a view leaves its buffer");
        // SAFETY: as above.
        let run = unsafe { std::slice::from_raw_parts_mut(self.first.add(first as usize), values.len()) };
        if self.add { run.iter_mut().zip(values).for_each(|(x, &y)| *x = *x + y) } else { run.copy_from_slice(values) }
    }
}

/// The same bits, which must be below the prime wherever they are read.
pub fn cast<T: Field>(cells: &[F]) -> &[T] {
    const { assert!(size_of::<T>() == 16 && align_of::<T>() <= align_of::<F>()) };
    // SAFETY: both wrap a u128.
    unsafe { std::slice::from_raw_parts(cells.as_ptr().cast(), cells.len()) }
}

impl<'a, T: Field> Factor<'a, T> {
    fn values(&self) -> &[T] {
        match &self.kind {
            Kind::Cells(cells, _) => cells,
            Kind::Own(own) => own,
            _ => unreachable!(),
        }
    }

    fn is_held(&self) -> bool {
        matches!(self.kind, Kind::Cells(..) | Kind::Own(_))
    }

    fn dims(&self) -> Set {
        self.address.dims()
    }
}

/// eq(r, x) for n numbers x from the first.
fn eq_run<T: Field>(r: &[T], first: usize, n: usize) -> Vec<T> {
    let k = bits_for(n).min(r.len());
    let mut low = eq_table(&r[..k]);
    if k == r.len() {
        low.drain(..first.min(low.len()));
        low.resize(n, T::ZERO);
        return low;
    }
    let high =
        |x: usize| r[k..].iter().enumerate().map(|(a, &r)| if x >> a & 1 == 1 { r } else { T::ONE - r }).product();
    let high: [T; 2] = [high(first >> k), high((first >> k) + 1)];
    let turn = first % low.len();
    low.rotate_left(turn);
    let high = high.map(T::times);
    (0..n).map(|i| high[(turn + i) >> k](low[i])).collect()
}

impl<'a, T: Field> Sum<'a, T> {
    pub fn change(&mut self, change: impl Fn(&mut Affine)) {
        self.out.change(&change);
        self.factors.iter_mut().for_each(|x| x.address.change(&change));
    }

    fn affines(&self) -> impl Iterator<Item = &Affine> + Clone {
        let all = self.factors.iter().map(|x| &x.address).chain([&self.out]);
        all.flat_map(|x| x.lists.iter().map(|x| &x.at).chain([&x.at]))
    }

    /// Cuts dim d to its first n indices, and returns a new dim for how often they fit.
    pub fn split(&mut self, d: usize, n: usize) -> usize {
        self.change(|x| x.strides.push(x.strides[d] * n as i64));
        self.dims.push(self.dims[d] / n);
        self.dims[d] = n;
        self.dims.len() - 1
    }

    pub fn grow(&mut self, n: usize) -> usize {
        self.change(|x| x.strides.push(0));
        self.dims.push(n);
        self.dims.len() - 1
    }

    /// Drops dims and factors that don't vary, and joins dims that all see as one.
    pub fn tidy(&mut self) {
        loop {
            let follows =
                |a: usize, b: usize| self.affines().all(|x| x.strides[b] == x.strides[a] * self.dims[a] as i64);
            let moving = || (0..self.dims.len()).filter(|&d| self.dims[d] > 1);
            let Some((a, b)) = moving().find_map(|a| Some((a, moving().find(|&b| b != a && follows(a, b))?))) else {
                break;
            };
            (self.dims[a], self.dims[b]) = (self.dims[a] * self.dims[b], 1);
        }
        let had = self.affines().fold(0, |set, x| set | x.dims());
        let lone = (0..self.dims.len()).filter(|d| had >> d & 1 == 0).map(|d| self.dims[d] as u128).product();
        if lone != 1 {
            self.scale = self.scale * T::from(F(lone));
        }
        let kept = Vec::from_iter(members(had).filter(|&d| self.dims[d] != 1));
        self.change(|x| x.strides = kept.iter().map(|&d| x.strides[d]).collect());
        self.dims = kept.iter().map(|&d| self.dims[d]).collect();
        let origin = vec![0; self.dims.len()];
        for x in self.factors.extract_if(.., |x| x.dims() == 0 && (x.is_held() || matches!(x.kind, Kind::Eq(_)))) {
            let i = x.address.walk(&[]).run(&origin).unwrap().0 as usize;
            self.scale = self.scale * if let Kind::Eq(r) = x.kind { eq_run(r, i, 1)[0] } else { x.values()[i] };
        }
    }

    /// The runs of bits into which an eq falls: their first bits, dims and spans.
    fn segments(&self, at: &Affine) -> Vec<(u32, Set, usize)> {
        let order = Address::plain(at.clone()).order(at.dims());
        let mut segments = vec![(0, 0, 0)];
        for (k, &d) in order.iter().enumerate() {
            let bit = order[k..].iter().map(|&d| at.strides[d].trailing_zeros()).min().unwrap();
            let &(low, _, span) = segments.last().unwrap();
            if bit > low && (at.offset as usize % (1 << bit) >> low) + span < 1 << (bit - low) {
                segments.push((bit, 0, 0));
            }
            let (low, set, span) = segments.last_mut().unwrap();
            (*set, *span) = (*set | 1 << d, *span + (at.strides[d] >> *low) as usize * (self.dims[d] - 1));
        }
        segments
    }

    /// Splits long dims of eqs. Adds the sum and what had to be cut off to out. Fails if an eq steps backwards, or a long table is needed.
    pub fn align(mut self, most: usize, out: &mut Vec<Sum<'a, T>>) -> Option<()> {
        self.tidy();
        let digits = self.factors.iter().find(|x| matches!(x.kind, Kind::Digits)).map_or(0, |x| x.address.at.dims());
        let eqs = Vec::from_iter((0..self.factors.len()).filter(|&f| matches!(self.factors[f].kind, Kind::Eq(_))));
        'again: loop {
            for (f, at) in eqs.iter().map(|&f| (f, &self.factors[f].address)).filter(|x| x.1.lists.is_empty()) {
                let at = &at.at;
                (at.offset >= 0 && at.strides.iter().all(|&s| s >= 0)).then_some(())?;
                for (low, set, span) in self.segments(at).into_iter().filter(|x| x.2 >= 2048 && x.1 & digits == 0) {
                    let d = set.ilog2() as usize;
                    if set != 1 << d || at.strides[d] != 1 << low {
                        if span >> 24 > 0 || span < 4096 {
                            (span < most).then_some(())?;
                            continue;
                        }
                        self.carry(f, low, set, most, out)?;
                        continue 'again;
                    }
                    let before = (-(at.offset >> low)).rem_euclid(512) as usize;
                    let after = (self.dims[d] - before) % 512;
                    for (first, n) in [(0, before), (self.dims[d] - after, after)].into_iter().filter(|x| x.1 > 0) {
                        let mut rest = self.clone();
                        rest.change(|x| x.offset += x.strides[d] * first as i64);
                        rest.dims[d] = n;
                        rest.align(most, out)?;
                    }
                    self.change(|x| x.offset += x.strides[d] * before as i64);
                    self.dims[d] -= before + after;
                    self.split(d, 512);
                    continue 'again;
                }
            }
            break;
        }
        let long = |x: &Factor<T>| matches!(x.kind, Kind::Powers(_)) && members(x.dims()).any(|d| self.dims[d] > 4096);
        (!self.factors.iter().any(long)).then(|| out.push(self))
    }

    /// Parts a run of an eq's bits after the ninth, though sums carry there. A new dim says whether they do.
    fn carry(&mut self, f: usize, low: u32, mut set: Set, most: usize, out: &mut Vec<Sum<'a, T>>) -> Option<()> {
        for d in members(set) {
            let period = 512 >> (self.factors[f].address.at.strides[d] >> low).trailing_zeros().min(9);
            if period > 1 && self.dims[d] >= 2 * period {
                let (mut rest, n) = (self.clone(), self.dims[d] / period * period);
                rest.change(|x| x.offset += x.strides[d] * n as i64);
                (rest.dims[d], self.dims[d]) = (self.dims[d] - n, n);
                if rest.dims[d] > 0 {
                    rest.align(most, out)?;
                }
                set |= 1 << self.split(d, period);
            }
        }
        let (carry, dims) = (self.grow(2), self.dims.clone());
        self.factors.iter_mut().filter(|x| x.is_held()).for_each(|x| x.address.review(&dims));
        let Factor { kind: Kind::Eq(r), address } = &mut self.factors[f] else { unreachable!() };
        let [mut below, mut within, mut start, mut above] =
            [(); 4].map(|_| Affine { offset: 0, strides: vec![0; dims.len()] });
        let (mut span, cut) = (0, low as usize + 9);
        for d in address.order(address.dims()) {
            let s = address.at.strides[d] >> low;
            span += s * (dims[d] as i64 - 1);
            match s {
                0 => below.strides[d] = address.at.strides[d],
                _ if span < 512 => within.strides[d] = s,
                _ if s % 512 == 0 => above.strides[d] = s / 512,
                _ => start.strides[d] = s,
            }
        }
        (below.offset, start.offset) = (address.at.offset % (1 << low), (address.at.offset >> low) % 512);
        (above.offset, above.strides[carry], within.offset, within.strides[carry]) =
            (address.at.offset >> cut, 1, 512, -512);
        let ((at, start), [mut within, mut above]) =
            (Address::plain(start).table(&dims, |x| x as u32), [within, above].map(Address::plain));
        within.add_table(&dims, at.clone(), start.iter().map(|x| x % 512).collect(), 1);
        above.add_table(&dims, at, start.iter().map(|x| x / 512).collect(), 1);
        let ([first, last], zeros) = (above.reach(&dims, false), vec![T::ZERO; 512]);
        (last - first < 1 << 16 && set != 0).then_some(())?;
        above.at.offset -= first;
        let tables = [
            [&zeros[..], &eq_table(&r[low as usize..cut]), &zeros].concat(),
            eq_run(&r[cut..], first as usize, (last - first) as usize + 1),
        ];
        (*r, address.at) = (&r[..low as usize], below);
        Some(self.factors.extend(
            tables.into_iter().zip([within, above]).map(|(x, address)| Factor { kind: Kind::Own(x.into()), address }),
        ))
    }

    /// Turns powers and eqs into tables. Long eqs on digits wait until these are lists.
    fn tabulate(&mut self, digits: Set) {
        for Factor { kind, address } in
            Vec::from_iter(self.factors.extract_if(.., |x| matches!(x.kind, Kind::Powers(_))))
        {
            let (Kind::Powers(x), which) = (kind, &address.lists[0].at) else { unreachable!() };
            let first = x.iter().map(|x| x.pow(address.at.offset as u128));
            self.factors
                .push(Factor { kind: Kind::Own(Arc::new(first.collect())), address: Address::plain(which.clone()) });
            for (d, n) in members(address.at.dims()).map(|d| (d, self.dims[d])) {
                let run = |x: &T| {
                    let by = x.pow(address.at.strides[d] as u128).times();
                    std::iter::successors(Some(T::ONE), move |&y| Some(by(y))).take(n)
                };
                let mut at = Affine { offset: 0, strides: which.strides.iter().map(|s| s * n as i64).collect() };
                at.strides[d] = 1;
                self.factors.push(Factor {
                    kind: Kind::Own(Arc::new(x.iter().flat_map(run).collect())),
                    address: Address::plain(at),
                });
            }
        }
        for Factor { kind, address } in Vec::from_iter(self.factors.extract_if(.., |x| matches!(x.kind, Kind::Eq(_)))) {
            let Kind::Eq(r) = kind else { unreachable!() };
            if let [list] = &address.lists[..]
                && (address.at.dims(), address.at.offset, list.step, list.shift, list.mask) == (0, 0, 1, 0, u32::MAX)
            {
                let half = r.len().div_ceil(2);
                for (r, shift) in [(&r[..half], 0), (&r[half..], half as u32)] {
                    let mask = (1 << r.len()) - 1;
                    let list = List { shift, mask, range: Some([0, mask as i64]), ..list.clone() };
                    let address = Address { at: address.at.clone(), lists: vec![list] };
                    self.factors.push(Factor { kind: Kind::Own(eq_table(r).into()), address });
                }
                continue;
            }
            if !address.lists.is_empty() {
                let (at, table) = address.table(&self.dims, |x| x as u32);
                let address = Address {
                    at: Affine { offset: 0, strides: vec![0; self.dims.len()] },
                    lists: vec![List::new(Numbers::Own(table.into()), at, 1, None)],
                };
                let mut one = Sum { factors: vec![Factor { kind, address }], ..self.without_factors() };
                one.tabulate(0);
                self.factors.extend(one.factors);
                continue;
            }
            let (segments, at) = (self.segments(&address.at), &address.at);
            for (k, &(low, set, span)) in segments.iter().enumerate() {
                let high = segments.get(k + 1).map_or(r.len(), |x| x.0 as usize);
                let (r, first) = (&r[low as usize..high], at.offset as usize % (1 << high) >> low);
                let strides = (0..self.dims.len()).map(|d| if set >> d & 1 == 1 { at.strides[d] >> low } else { 0 });
                let (kind, offset) = match span >= 4096 && set & digits != 0 {
                    true => (Kind::Eq(r), first as i64),
                    false => (Kind::Own(eq_run(r, first, span + 1).into()), 0),
                };
                self.factors
                    .push(Factor { kind, address: Address::plain(Affine { offset, strides: strides.collect() }) });
            }
        }
    }

    fn without_factors(&self) -> Sum<'a, T> {
        Sum { dims: self.dims.clone(), factors: vec![], out: self.out.clone(), scale: T::ONE }
    }

    /// Reads the digits off the list.
    fn decode(&mut self) {
        let Some(Factor { address: digits, .. }) =
            self.factors.extract_if(.., |x| matches!(x.kind, Kind::Digits)).next()
        else {
            return;
        };
        let (order, dims) = (digits.order(digits.at.dims()), &self.dims);
        for address in self.factors.iter_mut().map(|x| &mut x.address).chain([&mut self.out]) {
            let strides = address.at.strides.clone();
            for run in order.chunk_by(|&a, &b| strides[b] == strides[a] * dims[a] as i64).filter(|x| strides[x[0]] != 0)
            {
                let n = run.iter().map(|&d| dims[d] as u64).product::<u64>();
                address.lists.push(List {
                    step: strides[run[0]],
                    over: digits.at.strides[run[0]] as u64,
                    modulus: if run.last() == order.last() { 0 } else { n },
                    range: Some([0, n as i64 - 1]),
                    ..digits.lists[0].clone()
                });
            }
            order.iter().for_each(|&d| address.at.strides[d] = 0);
        }
        order.iter().for_each(|&d| self.dims[d] = 1);
    }

    /// Replaces some factors by their product, summed over the dims that nothing else has.
    fn merge(&mut self, chosen: Set) {
        let mut number = 0..;
        let factors = Vec::from_iter(self.factors.extract_if(.., |_| chosen >> number.next().unwrap() & 1 == 1));
        let [own, others] = [&factors, &self.factors].map(|x| x.iter().fold(0, |set, x| set | x.dims()));
        let kept = own & (others | self.out.dims());
        let covers = |x: &&Address| x.dims() & kept == kept;
        let model = factors.iter().chain(&self.factors).map(|x| &x.address).chain([&self.out]).find(covers);
        let (at, n) = Affine::packed(&self.dims, model.unwrap_or(&factors[0].address).order(kept).into_iter());
        let dims = (0..self.dims.len()).map(|d| if own >> d & 1 == 1 { self.dims[d] } else { 1 }).collect();
        let mut table = vec![T::ZERO; n];
        Sum { dims, factors, out: Address::plain(at.clone()), scale: T::ONE }.multiply(&Sink::of(&mut table, false));
        members(own & !kept).for_each(|d| self.dims[d] = 1);
        if n == 1 {
            self.scale = self.scale * table[0];
        } else {
            self.factors.push(Factor { kind: Kind::Own(table.into()), address: Address::plain(at) });
        }
    }

    /// Merges while that saves work. Steps take at most so many products, or so many if they make a larger table.
    fn reduce(&mut self, most: usize, larger: usize) {
        loop {
            let sets = Vec::from_iter(self.factors.iter().map(Factor::dims));
            let (n, out) = (sets.len(), self.out.dims());
            let (all, held) = (sets.iter().fold(out, |a, b| a | b), |f: usize| self.factors[f].is_held());
            let (total, union) = (size(&self.dims, all), |chosen| members(chosen).fold(0, |set, f| set | sets[f]));
            let mut best = None;
            let mut offer = |key, chosen: Set| best = Some(best.unwrap_or((key, chosen)).min((key, chosen)));
            for d in members(all & !out) {
                let chosen = (0..n).fold(0, |set, f| set | (sets[f] >> d & 1) << f);
                let (own, others) = (union(chosen), union(!chosen & ((1 << n) - 1)) | out);
                let (cost, left) = (size(&self.dims, own), size(&self.dims, own & others));
                let largest = members(chosen).max_by_key(|&f| size(&self.dims, sets[f])).unwrap();
                let bound = if sets[largest] == own || most == usize::MAX && 4 * left <= total {
                    most
                } else {
                    most.min(larger.saturating_mul(64))
                };
                if members(chosen).all(held) && cost <= bound && (own != all || chosen.count_ones() < n as u32) {
                    offer((cost, chosen.count_ones(), 8 * left > cost, self.factors[largest].address.step(d)), chosen);
                }
            }
            for (a, b) in (0..n).filter(|&a| held(a)).flat_map(|a| (0..a).filter(|&b| held(b)).map(move |b| (a, b))) {
                let own = sets[a] | sets[b];
                let (cost, within) = (size(&self.dims, own), |set: Set| set & own == own);
                let covered = || within(out) && larger > 0 || cost <= larger && sets.iter().any(|&x| within(x));
                if 2 * cost <= total && cost <= most && (within(sets[a]) || within(sets[b]) || covered()) {
                    offer((cost, 2, true, i64::MAX), 1 << a | 1 << b);
                }
            }
            let Some((_, chosen)) = best else { return };
            self.merge(chosen);
        }
    }

    /// If lists pick long runs among few, it adds up the weights of equal picks first.
    fn tally(&mut self) -> Option<()> {
        let mixed =
            |x: &Factor<T>| !x.address.lists.is_empty() && size(&self.dims, x.dims() & !x.address.listed()) >= 8;
        let listed = self.factors.iter().filter(|x| mixed(x)).fold(0, |set, x| set | x.address.listed());
        let pure = |x: &Factor<T>| x.dims() & !listed == 0;
        let (mut lists, mut kept) = (Vec::<List>::new(), self.out.dims() & listed);
        for x in self.factors.iter().filter(|x| !pure(x)) {
            let safe = x.address.lists.is_empty() || !matches!(x.kind, Kind::Cells(_, false));
            (safe && x.address.listed() & !listed == 0).then_some(())?;
            kept |= x.address.at.dims() & listed;
            for list in &x.address.lists {
                lists.extend((!lists.iter().any(|x| x.same_numbers(list))).then(|| list.clone()));
            }
        }
        let picks = lists.iter().try_fold(1usize, |n, x| n.checked_mul((x.range?[1] - x.range?[0] + 1) as usize))?;
        (listed != 0 && self.out.lists.is_empty() && picks <= 2 * size(&self.dims, listed & !kept)).then_some(())?;
        let (at, mut n) = Affine::packed(&self.dims, members(kept));
        let dims = (0..self.dims.len()).map(|d| if listed >> d & 1 == 1 { self.dims[d] } else { 1 }).collect();
        let factors = self.factors.extract_if(.., |x| x.dims() & !listed == 0).collect();
        let (mut weights, mut at) = (Sum { dims, factors, out: Address::plain(at.clone()), scale: T::ONE }, at);
        let taken = Vec::from_iter(self.factors.iter_mut().map(|x| std::mem::take(&mut x.address.lists)));
        for list in lists {
            let [low, high] = list.range.unwrap();
            let own = taken.iter().map(|x| x.iter().filter(|x| x.same_numbers(&list)).map(|x| x.step).sum::<i64>());
            let d = self.grow((high - low + 1) as usize);
            for (x, step) in self.factors.iter_mut().zip(own) {
                (x.address.at.offset, x.address.at.strides[d]) = (x.address.at.offset + step * low, step);
            }
            at.strides.push(n as i64);
            weights.out.at.offset -= n as i64 * low;
            weights.out.lists.push(List { step: n as i64, ..list });
            n *= self.dims[d];
        }
        let mut table = vec![T::ZERO; n];
        weights.reduce(usize::MAX, 2048);
        weights.multiply(&Sink::of(&mut table, true));
        members(listed & !kept).for_each(|d| self.dims[d] = 1);
        Some(self.factors.push(Factor { kind: Kind::Own(table.into()), address: Address::plain(at) }))
    }

    /// A short list that picks among few long runs becomes a dim for the pick, and a table that has 1 where it is right.
    fn unlist(&mut self) {
        for f in 0..self.factors.len() {
            let x = &self.factors[f];
            let [List { range: Some([low, high]), step, .. }] = x.address.lists[..] else { continue };
            let (picks, listed) = ((high - low + 1) as usize, size(&self.dims, x.address.listed()));
            let long = size(&self.dims, x.address.at.dims()) >= 512 && !matches!(x.kind, Kind::Cells(_, false));
            if long && 2 * picks <= listed && picks * listed <= 8192 && x.address.at.dims() & x.address.listed() == 0 {
                let (d, mut table) = (self.grow(picks), vec![T::ZERO; 2 * picks]);
                let (x, mut at) =
                    (&mut self.factors[f].address, Affine { offset: picks as i64 - low, strides: vec![0; d + 1] });
                (table[picks], at.strides[d], x.at.strides[d], x.at.offset) =
                    (T::ONE, -1, step, x.at.offset + step * low);
                let address = Address { at, lists: vec![List { step: 1, ..x.lists.pop().unwrap() }] };
                self.factors.push(Factor { kind: Kind::Own(table.into()), address });
            }
        }
    }

    /// All factors must be at hand, and eqs aligned.
    pub fn run(mut self, sink: &Sink<T>) {
        if let Some(x) = self.factors.iter().find(|x| matches!(x.kind, Kind::Digits)) {
            let (digits, most) = (x.address.at.dims(), size(&self.dims, x.address.listed()));
            self.tabulate(digits);
            self.reduce(most, (most / 2).min(1 << 14));
            self.decode();
        }
        self.tabulate(0);
        if self.dims.iter().product::<usize>() > 64 {
            if self.factors.iter().any(|x| !x.address.lists.is_empty()) {
                self.reduce(4096, 0);
                self.tally().unwrap_or_else(|| self.unlist());
            }
            self.reduce(usize::MAX, 2048);
        }
        self.multiply(sink);
    }

    /// Goes through all indices, tile by tile.
    fn multiply(mut self, sink: &Sink<T>) {
        self.tidy();
        let (dims, kept) = (&self.dims, self.out.dims());
        let largest =
            self.factors.iter().map(|x| &x.address).chain([&self.out]).max_by_key(|x| size(dims, x.dims())).unwrap();
        let mut summed = largest.order(!kept & ((1 << dims.len()) - 1));
        summed.sort_by_key(|&d| self.factors.iter().filter(|x| x.dims() >> d & 1 == 1).count());
        let order = summed.iter().copied().chain(largest.order(kept));
        let room = order.clone().fold(1, |n, d| if n < 128 { n * dims[d] } else { n });
        let mut tiles = Tiles::new(dims, order, room.min(1024));
        let (first, second) = tiles.inner.split_at(tiles.inner.partition_point(|x| kept >> x.0 & 1 == 0));
        let [a, b] = [first, second].map(|x| x.iter().fold(0, |set: Set, x| set | 1 << x.0));
        // Factors along the tile's summed dims and its others, along one kind, and along none.
        // A factor along kept dims alone may have only the faster or only the slower of these.
        let slower = |p: usize| second[p..].iter().fold(0, |set: Set, x| set | 1 << x.0);
        let parts = |&p: &usize| {
            size(dims, b & !slower(p)) >= 8
                && self.factors.iter().any(|x| x.dims() & (a | b) & !slower(p) == 0 && x.dims() & b != 0)
        };
        let p = (1..second.len()).find(parts).unwrap_or(0);
        let class = |x: &Factor<T>| match (x.dims() & a == 0) as usize * 2 + (x.dims() & b == 0) as usize {
            2 if p > 0 && x.dims() & slower(p) == 0 => 4,
            2 if p > 0 && x.dims() & b & !slower(p) == 0 => 5,
            class => class,
        };
        let row = size(dims, b & !slower(p));
        let shared = self.factors.iter().filter(|x| class(x) == 0).min_by_key(|x| size(dims, x.dims()));
        tiles.outer.sort_by_key(|x| (kept >> x.0 & 1, shared.is_some_and(|y| y.dims() >> x.0 & 1 == 1)));
        let walks = [0, 1, 2, 3, 4, 5].map(|k| {
            let tile = [&tiles.inner[..], first, second, &[], &second[..p], &second[p..]][k];
            Vec::from_iter(
                self.factors.iter().filter(|x| class(x) == k).map(|x| (x.values(), x.address.walk(tile), x.dims())),
            )
        });
        let reused =
            p == 0 && shared.zip(tiles.outer.first()).is_some_and(|(x, y)| x.dims() >> y.0 & 1 == 0 && y.2 >= 8);
        let (target, unique) = (self.out.walk(second), self.out.is_one_to_one(dims));
        assert!(unique || sink.add);
        let (width, steps) =
            (first.iter().map(|x| x.1).product::<usize>(), tiles.outer.iter().filter(|x| kept >> x.0 & 1 == 0));
        let (steps, few) = (steps.map(|x| x.2).product::<usize>(), (2 * GRAIN / tiles.room()).max(1));
        let parted = steps > few && tiles.count() / steps < 32;
        let write = |number: usize, values: &[T], start: &mut [usize], entries: &mut Vec<i64>, room: &mut Vec<u32>| {
            tiles.start(number * steps, start);
            // SAFETY: tiles name different entries if unique, and else they hold the lock.
            if let Some((first, step)) = target.run(start).filter(|_| unique) {
                if step == 1 {
                    return unsafe { sink.put_run(first, values) };
                }
                return values.iter().zip(0..).for_each(|(&x, i)| unsafe { sink.put(first + step * i, x) });
            }
            target.entries(start, values.len(), entries, room);
            let _held = (!unique).then(|| sink.lock.lock());
            entries.iter().zip(values).for_each(|(&i, &x)| unsafe { sink.put(i, x) });
        };
        let parts = parallel(tiles.count(), if parted { few } else { few.next_multiple_of(steps) }, |numbers| {
            let (mut start, mut entries, mut room) = (vec![0; dims.len()], vec![], vec![]);
            let mut held = walks.each_ref().map(|x| vec![(vec![], vec![]); x.len()]);
            let (mut parts, mut sums, mut values, mut products) = (vec![], Vec::<T>::new(), vec![], [vec![], vec![]]);
            let (mut at, mut ends, mut key) = (Vec::<usize>::new(), vec![], vec![]);
            for number in numbers.clone() {
                let len = tiles.start(number, &mut start);
                let (width, n) = (width.min(len), len / width.min(len));
                let mut k = 0;
                let [full, short, after, scalars, fast, slow] = held.each_mut().map(|held| {
                    k += 1;
                    let len = [len, width, n, 1, row, n / row][k - 1];
                    Vec::from_iter(held.iter_mut().zip(&walks[k - 1]).map(|((key, held), (values, walk, set))| {
                        if let Some((first, _)) = walk.run(&start).filter(|x| x.1 == 1 || len == 1) {
                            return &values[first as usize..][..len];
                        }
                        if held.len() != len || !members(*set).all(|d| key[d] == start[d]) {
                            walk.entries(&start, len, &mut entries, &mut room);
                            held.clear();
                            held.extend(entries.iter().map(|&i| values[i as usize]));
                            key.clone_from(&start);
                        }
                        &held[..]
                    }))
                });
                fn product<'b, T: Field>(factors: &[&'b [T]], room: &'b mut Vec<T>) -> &'b [T] {
                    let [a, b, others @ ..] = factors else { return factors[0] };
                    room.clear();
                    room.extend(a.iter().zip(*b).map(|(&a, &b)| a * b));
                    others.iter().for_each(|y| room.iter_mut().zip(*y).for_each(|(x, &y)| *x = *x * y));
                    room
                }
                let mut scale = scalars.iter().fold(self.scale, |x, y| x * y[0]);
                let [one, two] = &mut products;
                values.clear();
                match (&full[..], &short[..]) {
                    ([], []) => {}
                    ([], [x]) => scale = scale * T::total(x),
                    ([], [x, others @ ..]) => scale = scale * T::dot(x, product(others, one)),
                    ([x], []) => values.extend(x.chunks_exact(width).map(T::total)),
                    ([x, others @ ..], []) => {
                        let pairs = x.chunks_exact(width).zip(product(others, one).chunks_exact(width));
                        values.extend(pairs.map(|(x, y)| T::dot(x, y)))
                    }
                    // Public matrices that many rows share are often sparse.
                    ([x], short) if reused && width <= 64 => {
                        if ends.len() != n || !members(walks[0][0].2).all(|d| key[d] == start[d]) {
                            (at, ends, _, _) = (vec![], vec![], one.clear(), key.clone_from(&start));
                            for row in x.chunks_exact(width) {
                                row.iter()
                                    .zip(0..)
                                    .filter(|x| *x.0 != T::ZERO)
                                    .for_each(|(&x, i)| _ = (one.push(x), at.push(i)));
                                ends.push(at.len());
                            }
                        }
                        let (y, mut first, mut some) = (product(short, two), 0, [T::ZERO; 64]);
                        let dense = 2 * at.len() > x.len();
                        dense.then(|| dots(x, y, &mut values));
                        values.extend(ends.iter().filter(|_| !dense).map(|&end| {
                            match (std::mem::replace(&mut first, end), end) {
                                (first, end) if end == first + 1 => one[first] * y[at[first]],
                                (first, end) if end == first + width => T::dot(&one[first..end], y),
                                (first, end) => {
                                    some.iter_mut().zip(&at[first..end]).for_each(|(x, &i)| *x = y[i]);
                                    T::dot(&one[first..end], &some)
                                }
                            }
                        }));
                    }
                    (full, short) => dots(product(full, one), product(short, two), &mut values),
                }
                for y in after {
                    if !values.is_empty() {
                        values.iter_mut().zip(y).for_each(|(x, &y)| *x = *x * y);
                    } else if scale == T::ONE || p > 0 {
                        values.extend(y);
                    } else {
                        values.extend(y.iter().copied().map(std::mem::replace(&mut scale, T::ONE).times()));
                    }
                }
                if p > 0 {
                    let rows = product(&slow, one).iter().map(|&y| if scale == T::ONE { y } else { y * scale });
                    match (values.is_empty(), fast.is_empty()) {
                        (true, true) => rows.for_each(|y| values.extend(std::iter::repeat_n(y, row))),
                        (true, false) => {
                            let x = product(&fast, two);
                            rows.for_each(|y| values.extend(x.iter().copied().map(y.times())))
                        }
                        _ => {
                            for (values, by) in values.chunks_exact_mut(row).zip(rows.map(T::times)) {
                                values.iter_mut().for_each(|x| *x = by(*x));
                                fast.iter().for_each(|y| values.iter_mut().zip(*y).for_each(|(x, &y)| *x = *x * y));
                            }
                        }
                    }
                } else if values.is_empty() {
                    values.resize(n, scale);
                } else if scale != T::ONE {
                    let by = scale.times();
                    values.iter_mut().for_each(|x| *x = by(*x));
                }
                if sums.is_empty() {
                    std::mem::swap(&mut sums, &mut values);
                } else {
                    sums.iter_mut().zip(&values).for_each(|(x, &y)| *x = *x + y);
                }
                if parted && ((number + 1) % steps == 0 || number + 1 == numbers.end) {
                    parts.push((number / steps, std::mem::take(&mut sums)));
                } else if (number + 1) % steps == 0 {
                    write(number / steps, &sums, &mut start, &mut entries, &mut room);
                    sums.clear();
                }
            }
            parts
        });
        for same in parts.concat().chunk_by(|a, b| a.0 == b.0) {
            let sums = Vec::from_iter((0..same[0].1.len()).map(|i| same.iter().map(|x| x.1[i]).sum()));
            write(same[0].0, &sums, &mut vec![0; dims.len()], &mut vec![], &mut vec![]);
        }
    }

    /// Of two addresses that must agree, the first's dims are digits. Writes them in terms of the second's, if no carry occurs.
    fn solve(&mut self, pair: &[Affine; 2]) -> Option<()> {
        let digits = Address::plain(pair[0].clone());
        let positive = pair.iter().all(|x| x.strides.iter().all(|&s| s >= 0));
        (positive && digits.is_one_to_one(&self.dims)).then_some(())?;
        let digits = Vec::from_iter(digits.order(digits.dims()).into_iter().map(|d| (d, pair[0].strides[d])));
        let spell = |mut x: i64| {
            let mut spelled = vec![0; digits.len()];
            spelled.iter_mut().zip(&digits).rev().for_each(|(a, &(_, s))| (*a, x) = (x / s, x % s));
            (x == 0).then_some(spelled)
        };
        let first = spell(Some(pair[1].offset - pair[0].offset).filter(|&x| x >= 0)?)?;
        let (mut last, mut pieces) = (first.clone(), vec![]);
        for d in members(pair[1].dims()) {
            let (mut u, mut m) = (pair[1].strides[d], self.dims[d] as i64);
            while m > 1 {
                let next = digits.iter().find(|x| x.1 > u && x.1 <= u * (m - 1));
                let n = next.map_or(Some(m), |&(_, s)| (s % u == 0 && m % (s / u) == 0).then_some(s / u))?;
                let step = spell(u)?;
                last.iter_mut().zip(&step).for_each(|(x, a)| *x += a * (n - 1));
                pieces.push((d, n as usize, step));
                (u, m) = (u * n, m / n);
            }
        }
        (last.iter().zip(&digits).all(|(&x, &(d, _))| x < self.dims[d] as i64) && self.dims.len() + pieces.len() < 60)
            .then_some(())?;
        let weigh = |x: &Affine, by: &[i64]| by.iter().zip(&digits).map(|(a, &(d, _))| a * x.strides[d]).sum::<i64>();
        for same in pieces.chunk_by(|a, b| a.0 == b.0) {
            let mut d = same[0].0;
            for (_, n, step) in same {
                let rest = if *n < self.dims[d] { self.split(d, *n) } else { d };
                self.change(|x| x.strides[d] += weigh(x, step));
                d = rest;
            }
        }
        self.change(|x| {
            x.offset += weigh(x, &first);
            digits.iter().for_each(|&(d, _)| x.strides[d] = 0);
        });
        Some(digits.iter().for_each(|&(d, _)| self.dims[d] = 1))
    }

    /// Solves one way or the other, or cuts the second address where it leaves a row of the first.
    fn fit(mut self, mut pair: [Affine; 2], out: &mut Vec<Self>) -> Option<()> {
        loop {
            pair[1].strides.iter_mut().zip(&self.dims).filter(|x| *x.1 == 1).for_each(|x| *x.0 = 0);
            if self.solve(&pair).or_else(|| self.solve(&[pair[1].clone(), pair[0].clone()])).is_some() {
                return Some(out.push(self));
            }
            let [digits, order] = pair.clone().map(Address::plain).map(|x| x.order(x.dims()));
            let (row, top) = (pair[0].strides[*digits.get(1)?], pair[0].strides[*digits.get(2).unwrap_or(&digits[1])]);
            let order = Vec::from_iter(
                order.into_iter().filter(|&d| pair[1].strides[d] % row != 0 && pair[1].strides[d] % top != 0),
            );
            let (&d, lower) = order.split_last()?;
            let last = (pair[1].offset - pair[0].offset) % row
                + lower.iter().map(|&d| pair[1].strides[d] * (self.dims[d] as i64 - 1)).sum::<i64>();
            let (s, mut first) = (pair[1].strides[d], self.clone());
            let n = (row - 1 - last).max(0) / s + 1;
            (s > 0 && n < self.dims[d] as i64 && out.len() < 512).then_some(())?;
            (first.dims[d], self.dims[d]) = (n as usize, self.dims[d] - n as usize);
            first.fit(pair.clone(), out)?;
            self.change(|x| x.offset += x.strides[d] * n);
            pair[1].offset += s * n;
        }
    }

    /// Puts a term in the place of a factor that reads its output, which has n entries a card and reaches so far among them.
    pub fn substitute(
        &self,
        f: usize,
        term: &Sum<'a, T>,
        n: usize,
        each: bool,
        reach: &std::ops::Range<usize>,
    ) -> Option<Vec<Self>> {
        let (mut sum, mut term) = (self.clone(), term.clone());
        for (d, &s) in self.factors[f].address.at.strides.iter().enumerate().filter(|x| each && *x.1 > 0) {
            let (m, s) = (self.dims[d], s as usize);
            if s < n && s * m > n && n % s == 0 && m % (n / s) == 0 {
                sum.split(d, n / s);
            }
        }
        let old = sum.dims.len();
        sum.change(|x| x.strides.resize(old + term.dims.len(), 0));
        term.change(|x| _ = x.strides.splice(0..0, std::iter::repeat_n(0, old)));
        sum.dims.extend(&term.dims);
        let read = sum.factors.swap_remove(f).address;
        (read.lists.is_empty() && sum.dims.len() < 40 && sum.factors.len() + term.factors.len() < 24).then_some(())?;
        let readers = sum.factors.len();
        (sum.scale, _) = (sum.scale * term.scale, sum.factors.extend(term.factors));
        if term.out.lists.is_empty() {
            let (mut pieces, mut pair, n) = (vec![], [read.at, term.out.at], n as i64);
            // Of two plain runs on a card, only the common part counts.
            let runs = pair.each_ref().map(|x| Vec::from_iter(members(x.dims()).filter(|&d| x.strides[d] % n != 0)));
            if let ([a], [b]) = (&runs[0][..], &runs[1][..])
                && let [first, second] =
                    [(0, *a), (1, *b)].map(|(k, d)| pair[k].offset % n..pair[k].offset % n + sum.dims[d] as i64)
                && (pair[0].strides[*a], pair[1].strides[*b]) == (1, 1)
                && first.end.max(second.end) <= n
            {
                let (start, end) = (first.start.max(second.start), first.end.min(second.end));
                if start >= end {
                    return Some(pieces);
                }
                sum.change(|x| x.offset += x.strides[*a] * (start - first.start));
                (pair[0].offset, sum.dims[*a]) = (pair[0].offset + start - first.start, (end - start) as usize);
                pair[0].strides[*a] = (end - start > 1) as i64;
            }
            return sum.fit(pair, &mut pieces).map(|_| pieces);
        }
        // The cards are matched as above, and the rest is read off the list.
        let (n, mut low, mut written) = (n as i64, read.clone(), term.out);
        let mut cards = [(); 2].map(|_| Affine { offset: 0, strides: vec![0; sum.dims.len()] });
        if each {
            for b in (0..crate::address::BITS).filter(|b| sum.dims[old + b] > 1) {
                cards[0].strides[old + b] = n << b;
                written.at.strides[old + b] -= n << b;
            }
            for d in members(read.dims()).filter(|&d| read.at.strides[d] % n == 0) {
                (cards[1].strides[d], low.at.strides[d]) = (read.at.strides[d], 0);
            }
            (cards[1].offset, low.at.offset) = (read.at.offset / n * n, read.at.offset % n);
        }
        let span = low
            .order(low.dims())
            .iter()
            .try_fold(1, |s, &d| (low.at.strides[d] == s).then(|| s * sum.dims[d] as i64))?;
        let (first, digits) = (std::mem::take(&mut low.at.offset), low.dims());
        let covers =
            first <= reach.start as i64 && reach.end as i64 <= first + span && first + span <= n && n >> 32 == 0;
        let plain = |x: &Factor<T>| {
            x.address.listed() & digits == 0 && !matches!(x.kind, Kind::Late(_) | Kind::Digits | Kind::Powers(_))
        };
        (covers && sum.out.listed() & digits == 0 && sum.factors[..readers].iter().all(plain)).then_some(())?;
        written.at.offset -= first;
        low.lists = match (&written.lists[..], written.at.dims(), written.at.offset) {
            ([List { step: 1, .. }], 0, 0) => written.lists,
            _ => {
                let (at, table) = written.table(&sum.dims, |x| x as u32);
                vec![List::new(Numbers::Own(table.into()), at, 1, None)]
            }
        };
        sum.factors.push(Factor { kind: Kind::Digits, address: low });
        sum.solve(&cards)?;
        Some(vec![sum])
    }
}
