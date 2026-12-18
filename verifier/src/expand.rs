// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lines as sums of products, in which buffers that were put off give way to the lines that write them.

use crate::address::{Address, Affine, BITS, List, Numbers, Tiles, size};
use crate::contract::{Factor, Kind, Sink, Sum, cast};
use crate::field::{F, Field, bits_for};
use crate::json::Json;
use crate::lazy::{Late, meet};
use crate::memory::{Buffer, View, extremes};
use crate::parallel::parallel;
use crate::{Line, Machine};
use std::iter::once;
use std::ops::Range;

/// Below so many products, planning costs more than it saves.
const FEW: usize = 1024;

pub fn with_bits(dims: &[usize]) -> Vec<usize> {
    (0..BITS).map(|b| if dims[0] >> b > 1 { 2 } else { 1 }).chain(dims[1..].iter().copied()).collect()
}

impl View<'_> {
    /// Refuses entries outside the buffer, and returns how far they reach on a card, and whether that holds for any picks.
    pub fn bounds(&self, dims: &[usize], exact: bool) -> (Range<usize>, bool) {
        self.list.iter().for_each(|list| _ = list.0.check::<F>(dims));
        let dims = with_bits(dims);
        let (address, inside) =
            (Address::of(self, &dims, [0; BITS]), |x: [i64; 2]| x[0] >= 0 && x[1] < self.buffer.n as i64);
        let wide = address.reach(&dims, exact);
        let reach = if inside(wide) { wide } else { address.reach(&dims, true) };
        ensure!(inside(reach), "a view leaves {}", self.buffer.name);
        (reach[0] as usize..reach[1] as usize + 1, inside(wide) && address.lists.iter().all(|x| x.range.is_some()))
    }

    /// Also refuses entries without a value. Returns whether all within reach have one.
    pub fn check<T: Field>(&self, dims: &[usize]) -> bool {
        let ((reach, wide), buffer, own) =
            (self.bounds(dims, false), self.buffer, self.own_dims(dims).iter().product::<usize>());
        let (cells, few) = (unsafe { buffer.flat() }.0, |n: usize| n <= 2 * own + 64);
        let sure = buffer.is_full() && T::prime() == F::prime()
            || (buffer.has_range() || few(cells.len())) && buffer.range().is_some_and(|x| x[1] < T::prime())
            || few(cells.len() / buffer.n * reach.len())
                && cells.chunks(buffer.n).all(|x| extremes(&x[reach.clone()])[1] < T::prime());
        if !sure {
            self.visit(dims, |card, i| _ = T::from(buffer.on(card).get(i)));
        }
        sure && wide
    }
}

fn sink<T: Field>(out: &Buffer, add: bool) -> Sink<'_, T> {
    const { assert!(size_of::<T>() == size_of::<F>()) };
    // SAFETY: T wraps a u128. The line that writes a buffer runs apart from its readers, and doesn't come here if it reads it too.
    unsafe { Sink::new(out.room() as *mut [T], add) }
}

fn run<T: Field>(sums: Vec<Sum<T>>, sink: &Sink<T>) {
    sums.into_iter().for_each(|sum| sum.run(sink));
}

impl Machine {
    pub fn few(&self, n: usize) -> usize {
        n.min(self.options.factored.unwrap_or(n))
    }

    pub fn is_late(&self, name: &str) -> bool {
        self.terms.contains_key(name) && self.memory.buffers[name].laid.get().is_none()
    }

    pub fn views<'a>(&'a self, line: &Line) -> (Vec<usize>, View<'a>, Vec<View<'a>>) {
        let (json, copy) = (&line.json, line.op == "copy");
        let out = self.memory.view(&json["out"], json["dims"].list().len(), if copy { "field list" } else { "field" });
        let inputs = if copy { std::slice::from_ref(&json["in"]) } else { json["in"].list() };
        let inputs = Vec::from_iter(inputs.iter().map(|x| self.memory.view(x, out.strides.len() - 1, out.buffer.kind)));
        (self.memory.dims(json, &Vec::from_iter(once(&out).chain(&inputs))), out, inputs)
    }

    pub fn factor<'a, T: Field>(&self, view: &View<'a>, dims: &[usize], late: bool, clean: bool) -> Factor<'a, T> {
        let kind =
            if late { Kind::Late(view.buffer.name) } else { Kind::Cells(cast(unsafe { view.buffer.flat() }.0), clean) };
        Factor { kind, address: Address::of(view, dims, view.buffer.card_strides()) }
    }

    pub fn check_inputs<T: Field>(&self, dims: &[usize], inputs: &[View], late: impl Fn(&str) -> bool) -> Vec<bool> {
        inputs.iter().map(|x| if late(x.buffer.name) { x.bounds(dims, false).1 } else { x.check::<T>(dims) }).collect()
    }

    fn term<T: Field>(&self, late: &Late) -> Option<Sum<'_, T>> {
        if late.line.op == "powers" {
            let (json, (w, x)): (_, (Vec<_>, Vec<_>)) =
                (&late.line.json, self.points(&late.line.json).into_iter().unzip());
            let (out, woven) = (self.memory.spot(&json["out"], "field"), json.or("woven", false));
            let dims = with_bits(&[out.buffer.copies, json["len"].size(), x.len()]);
            let at = |strides: [i64; 5]| Address::plain(Affine { offset: 0, strides: strides.into() });
            let mut power = at(if woven { [1, 2, 4, self.memory.cards as i64, 0] } else { [0, 0, 0, 1, 0] });
            power.lists.push(List::new(Numbers::Cells(&[]), at([0, 0, 0, 0, 1]).at, 0, None));
            let w = Factor { kind: Kind::Own(cast(&w).to_vec().into()), address: at([0, 0, 0, 0, 1]) };
            let factors = vec![w, Factor { kind: Kind::Powers(cast(&x).to_vec().into()), address: power }];
            let out = Address::of(&View { strides: vec![0, 1, 0], ..out }, &dims, out.buffer.card_strides());
            return (!x.is_empty()).then_some(Sum { dims, factors, out, scale: T::ONE });
        }
        if late.line.op == "eq" {
            let out = self.memory.spot(&late.line.json["out"], "field");
            let dims = with_bits(&[out.buffer.copies, late.line.json["n"].size()]);
            let address = Address::plain(Affine { offset: 0, strides: vec![0, 0, 0, 1] });
            let factors = vec![Factor { kind: Kind::Eq(self.point(&late.line.json)), address }];
            let out = Address::of(&View { strides: vec![0, 1], ..out }, &dims, out.buffer.card_strides());
            return Some(Sum { dims, factors, out, scale: T::ONE });
        }
        ["sum", "copy"].contains(&late.line.op).then_some(())?;
        let (dims, out, inputs) = self.views(late.line);
        let dims = with_bits(&dims);
        Some(Sum {
            factors: inputs
                .iter()
                .zip(&late.clean)
                .map(|(x, &y)| self.factor(x, &dims, self.is_late(x.buffer.name), y))
                .collect(),
            out: Address::of(&out, &dims, out.buffer.card_strides()),
            scale: late.line.json.get("scale").map_or(T::ONE, Json::element),
            dims,
        })
    }

    /// The point of a line eq.
    pub fn point<T: Field>(&self, line: &Json) -> &[T] {
        let (r, n) = (self.memory.spot(&line["r"], "field"), bits_for(line["n"].size()));
        r.run(0, n).read().into_iter().for_each(|x| _ = T::from(x));
        cast(&unsafe { r.buffer.flat() }.0[r.offset as usize..][..n])
    }

    pub fn has_eq(&self, name: &str) -> bool {
        self.terms[name].iter().any(|x| x.line.op == "eq")
    }

    pub fn scatters(&self, name: &str) -> bool {
        self.terms[name].iter().any(|late| late.scatters)
    }

    /// The terms that a factor may meet.
    pub fn met<T>(&self, sum: &Sum<T>, f: usize, name: &str) -> impl Iterator<Item = &Late> + Clone {
        let (buffer, mut at) = (&self.memory.buffers[name], sum.factors[f].address.at.clone());
        if buffer.each {
            at.strides.iter_mut().chain([&mut at.offset]).for_each(|x| *x %= buffer.n as i64);
        }
        let [low, high] = at.reach(&sum.dims);
        let sure = low >= 0 && high < buffer.n as i64 && sum.factors[f].address.lists.is_empty();
        let reach = if sure { low as usize..high as usize + 1 } else { 0..buffer.n };
        self.terms[name].iter().filter(move |late| late.reach.iter().any(|x| meet(x, &reach)))
    }

    pub fn expand_by<'a, T: Field>(
        &'a self,
        sum: &Sum<'a, T>,
        f: usize,
        late: &Late,
        out: &mut Vec<Sum<'a, T>>,
    ) -> Option<()> {
        let Kind::Late(name) = sum.factors[f].kind else { unreachable!() };
        let buffer = &self.memory.buffers[name];
        let mut term = self.term(late)?;
        if term.out.lists.is_empty() {
            term.tidy();
        }
        let pieces = sum.substitute(f, &term, buffer.n, buffer.each, &late.reach[0])?;
        if pieces.len() > 1 {
            let small = |x: &&Buffer| self.is_late(x.name) && (x.copies * x.n) >> 18 == 0 && !self.has_eq(x.name);
            late.inputs.iter().map(|x| &self.memory.buffers[x]).filter(small).for_each(|x| self.lay::<T>(x));
        }
        pieces.into_iter().try_for_each(|x| self.expand(x, false, out))
    }

    /// Sums without factors that are put off. If it must succeed, or at little cost, it lays these out.
    pub fn expand<'a, T: Field>(&'a self, mut sum: Sum<'a, T>, must: bool, out: &mut Vec<Sum<'a, T>>) -> Option<()> {
        sum.tidy();
        let own = |f: usize| size(&sum.dims, sum.factors[f].address.dims());
        let late = |f: usize| if let Kind::Late(name) = sum.factors[f].kind { Some((f, name)) } else { None };
        let late = Vec::from_iter((0..sum.factors.len()).filter_map(late));
        let Some(&(f, name)) = late.iter().min_by_key(|&&(f, name)| (late.len() > 1 && self.scatters(name), own(f)))
        else {
            return sum.align(if must { usize::MAX } else { 1 << 13 }, out);
        };
        let (buffer, before) = (&self.memory.buffers[name], out.len());
        let weighty =
            |g: usize| g != f && own(g) >= own(f) && !matches!(sum.factors[g].kind, Kind::Eq(_) | Kind::Digits);
        let minor = self.met(&sum, f, name).count() > 2 && (0..sum.factors.len()).any(weighty);
        if self.is_late(name) && !minor && self.met(&sum, f, name).all(|x| self.expand_by(&sum, f, x, out).is_some()) {
            return Some(());
        }
        out.truncate(before);
        let plain = (buffer.copies * buffer.n) >> 25 == 0 && self.terms[name].iter().all(|x| x.line.op != "powers");
        (must || minor || plain || late.len() > 1 || !sum.factors[f].address.lists.is_empty() || !self.is_late(name))
            .then_some(())?;
        self.lay::<T>(buffer);
        let (cells, address) = (unsafe { buffer.flat() }.0, &sum.factors[f].address);
        let inside = |x: [i64; 2]| x[0] >= 0 && x[1] < cells.len() as i64;
        let clean = address.lists.iter().all(|x| x.range.is_some()) && inside(address.reach(&sum.dims, false));
        sum.factors[f].kind = Kind::Cells(cast(cells), clean);
        self.expand(sum, must, out)
    }

    /// Runs the lines that were put off.
    pub fn lay<T: Field>(&self, buffer: &Buffer) {
        buffer.laid.get_or_init(|| {
            buffer.zero();
            for late in self.terms[buffer.name].iter().filter(|x| !x.reach.is_empty()) {
                let _s = crate::bill::enter(late.line.number);
                match late.line.op {
                    "powers" => self.memory.powers(&late.line.json),
                    "eq" => self.memory.eq::<T>(&late.line.json),
                    "transpose" => self.lay_out(&late.line.json, &late.t, &[0..usize::MAX]),
                    _ => {
                        let mut sums = vec![];
                        self.expand(self.term::<T>(late).unwrap(), true, &mut sums).unwrap();
                        run(sums, &sink(buffer, true));
                    }
                }
            }
        });
    }

    pub fn total<T: Field>(&self, sums: Vec<Sum<T>>) -> T {
        let some = |i: Range<usize>| {
            let mut total = [T::ZERO];
            run(sums[i].to_vec(), &Sink::of(&mut total, true));
            total[0]
        };
        parallel(sums.len(), 4, some).into_iter().sum()
    }

    /// Drops the card's bits that nothing depends on, if the line is the only writer of all of its output.
    fn allot(&self, out: &View, dims: &mut [usize], had: u64) {
        let own = Address::of(out, dims, [0; BITS]);
        let whole = own.is_one_to_one(dims) && size(dims, own.dims()) == out.buffer.n;
        if whole && out.buffer.each && out.buffer.settled && out.strides[0] == 0 && !out.buffer.is_held() {
            (0..BITS).filter(|b| had >> b & 1 == 0).for_each(|b| dims[b] = 1);
            out.buffer.share(had as usize & (out.buffer.copies - 1));
        } else if whole && (out.strides[0] == 0 || !out.buffer.each) {
            out.buffer.expect(out.buffer.n);
        }
    }

    /// A sum or copy.
    pub fn sum<T: Field>(&self, line: &Line) {
        let json = line.json.only(if line.op == "sum" { "dims out in scale add sparse prime" } else { "dims out in" });
        let (dims, out, inputs) = self.views(line);
        let late = |name: &str| self.is_late(name) && (line.put_off || !self.looks.contains_key(name));
        let n = dims.iter().product::<usize>();
        inputs
            .iter()
            .filter(|x| late(x.buffer.name) && 4 * x.buffer.copies * x.buffer.n <= n)
            .for_each(|x| self.lay::<T>(x.buffer));
        let any_late = inputs.iter().any(|x| late(x.buffer.name));
        let mut count = 0;
        json.strings(&mut |name| count += (name == out.buffer.name) as usize);
        if count > 1 || n == 0 || n < self.few(FEW) && !any_late || line.op == "copy" && !out.is_one_to_one(&dims) {
            inputs.iter().filter(|x| late(x.buffer.name)).for_each(|x| self.lay::<T>(x.buffer));
            return if line.op == "sum" { self.memory.sum::<T>(json) } else { self.memory.copy(json) };
        }
        let (clean, add) = (self.check_inputs::<T>(&dims, &inputs, late), json.or("add", false));
        self.check_inputs::<T>(&dims, std::slice::from_ref(&out), |_| !add);
        let (own, mut dims) = (out.own_dims(&dims), with_bits(&dims));
        let factors =
            Vec::from_iter(inputs.iter().zip(clean).map(|(x, y)| self.factor(x, &dims, late(x.buffer.name), y)));
        let once = !any_late && Address::of(&out, &dims, out.buffer.card_strides()).is_one_to_one(&dims);
        if !add && once {
            self.allot(&out, &mut dims, factors.iter().fold(0, |set, x| set | x.address.dims()));
        } else if !add
            && out.is_dense(&own)
            && own[out.buffer.each as usize..].iter().product::<usize>() == out.buffer.n
        {
            out.buffer.zero();
        } else if !add {
            out.visit(&own, |card, i| out.buffer.on(card).set(i, F(0)));
        }
        let (scale, mut sums) = (json.get("scale").map_or(T::ONE, Json::element), vec![]);
        let sink = sink(out.buffer, add || !once);
        self.expand(
            Sum { out: Address::of(&out, &dims, out.buffer.card_strides()), dims, factors, scale },
            true,
            &mut sums,
        )
        .unwrap();
        run(sums, &sink);
    }

    /// An index, if it is large and plain.
    pub fn index(&self, line: &Line) -> bool {
        let json = line.json.only("dims out o s in");
        let (rank, terms) = (json["dims"].list().len(), json.get("in").map_or(&[][..], Json::list));
        let view = |x| self.memory.view(x, rank, "list");
        let (out, inputs) =
            (view(&json["out"]), Vec::from_iter(terms.iter().map(|x| view(&x.only("view div mod mul")["view"]))));
        let (dims, mut count) = (self.memory.dims(json, &Vec::from_iter(once(&out).chain(&inputs))), 0);
        json.strings(&mut |name| count += (name == out.buffer.name) as usize);
        let strides = json.get("s").map_or(vec![0; rank], |s| s.list().iter().map(Json::to).collect());
        if count > 1
            || dims.iter().product::<usize>() < self.few(FEW).max(1)
            || !out.is_one_to_one(&dims)
            || strides.len() != rank
        {
            return false;
        }
        self.check_inputs::<F>(&dims, &inputs, |_| false);
        out.bounds(&dims, false);
        let mut dims = with_bits(&dims);
        let mut value = Address::plain(Affine { offset: json.or("o", 0), strides: [vec![0; BITS], strides].concat() });
        value.at.reach(&dims);
        for (term, input) in terms.iter().zip(&inputs) {
            let (cells, cards) = unsafe { input.buffer.flat() };
            let (at, numbers) = match Address::of(input, &dims, cards) {
                Address { at, lists } if lists.is_empty() => (at, Numbers::Cells(cells)),
                from => Some(from.table(&dims, |i| cells[i as usize].0 as u32))
                    .map(|x| (x.0, Numbers::Own(x.1.into())))
                    .unwrap(),
            };
            let (over, modulus) = (term.or("div", 1), term.or("mod", 0));
            ensure!(over > 0, "division by zero");
            value.lists.push(List { over, modulus, ..List::new(numbers, at, term.or("mul", 1), None) });
        }
        self.allot(&out, &mut dims, value.dims());
        let (sink, target) = (sink(out.buffer, false), Address::of(&out, &dims, out.buffer.card_strides()));
        let tiles = Tiles::new(&dims, target.order(target.dims()).into_iter(), 1024);
        let walks = [&value, &target].map(|x| x.walk(&tiles.inner));
        parallel(tiles.count(), 16, |numbers| {
            let (mut start, mut entries, mut room) = (vec![0; dims.len()], [vec![], vec![]], vec![]);
            for number in numbers {
                let len = tiles.start(number, &mut start);
                walks.iter().zip(&mut entries).for_each(|(walk, x)| walk.entries(&start, len, x, &mut room));
                ensure!(entries[0].iter().fold(0, |x, y| x | y) >> 32 == 0, "an index does not fit a list");
                entries[1].iter().zip(&entries[0]).for_each(|(&i, &x)| unsafe { sink.put(i, F(x as u128)) });
            }
        });
        true
    }
}
