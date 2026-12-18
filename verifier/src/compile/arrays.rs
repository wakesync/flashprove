// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! MACHINE.md, section 3, over cells. A buffer is a sum of terms in its address and its card.

use super::cells::{Cell, abreast};
use super::products::{AXES, Index, Term, along, collect, expand, plus, size};
use crate::field::{F, bits_for};
use crate::flow::Table;
use crate::json::Json;
use crate::memory::Memory;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::iter::successors;
use std::mem::{replace, take};
use std::ops::Range;
use std::sync::Arc;

// The axes: an address, the card, a line's dims, and for each of these the difference between two terms' indices.
const ADDRESS: usize = 0;
const CARD: usize = 1;
const APART: usize = AXES / 2;
/// A term counts only where this is 0. It is a gather's difference of addresses, which is cheaper to meet once the dims are bound.
const UNMET: usize = 2 * APART;
const ONES: [[Cell; 2]; 31] = [[Cell::ONE; 2]; 31];

#[derive(Default)]
struct Buffer {
    n: i32,
    each: bool,
    is_list: bool,
    list: Vec<i32>,
    /// Its value is the sum of these single entries, by address and card, and of the terms.
    entries: BTreeMap<[i32; 2], Cell>,
    terms: Vec<Term>,
    tidied: usize,
    /// Sums and copies that have not added their results, and roughly what that would cost.
    waiting: Vec<(&'static Json, usize)>,
}

fn place([address, card]: [i32; 2]) -> Index {
    plus(&along(ADDRESS, address), &along(CARD, card))
}

/// Their sum, as a single factor.
fn added(terms: &[Term]) -> Vec<(Index, Cell)> {
    collect(terms.iter().flat_map(|t| expand(&t.factors).into_iter().map(|(i, x)| (plus(&t.offset, &i), [t.scale, x]))))
}

/// Adds up terms that differ only in their scales, or also in their longest factors.
fn add_alike(terms: Vec<Term>, but_one: bool) -> Vec<Term> {
    let mut groups = BTreeMap::<_, (usize, Vec<_>)>::new();
    for mut term in terms {
        term.factors.sort_by(|a, b| (a.entries.len(), a.step, a).cmp(&(b.entries.len(), b.step, b)));
        let common = Vec::from_iter(term.factors.drain(..term.factors.len().saturating_sub(but_one as usize)));
        let near = |k: usize| match term.factors.first().map_or(0, |f| f.step[k]) {
            0 => (0, term.offset[k], 0),
            step => (step, term.offset[k] % step, term.offset[k] / step / 512),
        };
        let known = groups.len();
        groups.entry(([ADDRESS, CARD].map(near), common)).or_insert((known, vec![])).1.push(term);
    }
    let mut groups = Vec::from_iter(groups);
    groups.sort_by_key(|x| x.1.0);
    let sums = groups.into_iter().map(|((_, common), (_, mut group))| {
        let mut term = if group.len() == 1 { group.pop().unwrap() } else { Term::new(Cell::ONE).times(added(&group)) };
        term.factors.extend(common);
        term
    });
    sums.collect()
}

impl Buffer {
    fn tidy(&mut self) {
        self.terms.retain(|term| term.scale != Cell::ZERO);
        self.terms = add_alike(add_alike(take(&mut self.terms), false), true);
        let is_short = |term: &Term| term.factors.len() < 2 || size(&term.factors) <= 16;
        if self.entries.len() + self.terms.iter().filter(|term| is_short(term)).count() > 1 {
            for (index, x) in
                added(&Vec::from_iter(self.terms.extract_if(.., |term| is_short(term)).map(|t| t.meet(UNMET))))
            {
                self.entries.entry([index[ADDRESS], index[CARD]]).and_modify(|old| *old = *old + x).or_insert(x);
            }
        }
        self.tidied = self.terms.len();
    }

    /// Terms that add up to it within this range.
    fn around(&self, range: Range<i32>) -> Vec<Term> {
        let entries = self.entries.range([range.start, 0]..[range.end, 0]).map(|(&at, &x)| (place(at), x));
        let single = Term::new(Cell::ONE).times(entries.collect());
        let meets =
            |t: &&Term| t.scale != Cell::ZERO && t.offset[ADDRESS] < range.end && range.start < t.range(ADDRESS).end;
        self.terms.iter().chain([&single]).filter(meets).cloned().collect()
    }
}

/// Sizes and strides are listed by axis, so they begin with one that isn't used.
#[derive(Clone)]
struct View {
    name: &'static str,
    each: bool,
    offset: i32,
    strides: Vec<i32>,
    list: Option<(Box<View>, i32)>,
    /// What it shows in place of the buffer's entries, and whether these are weights.
    instead: Option<Arc<Buffer>>,
    weighs: bool,
}

impl View {
    fn has(&self, k: usize) -> bool {
        self.strides[k] != 0 || k == CARD && self.each || self.list.as_ref().is_some_and(|x| x.0.has(k))
    }

    /// Roughly how many entries it must multiply out, where a product runs through many of its rows.
    fn harm(&self, sizes: &[i32], t: &Term) -> usize {
        let (axes, range) = (self.axes(sizes), t.range(ADDRESS));
        let reach = axes.iter().map(|&k| self.strides[k].abs() * (sizes[k] - 1)).sum::<i32>();
        let span = |n: i32| t.factors.iter().filter(|f| f.step[ADDRESS] % n != 0).map(|f| f.span[ADDRESS]).sum::<i32>();
        let grain =
            |n: i32| (0..=(n | range.start - self.offset).trailing_zeros()).rfind(|&b| span(1 << b) >> b == 0).unwrap();
        let rows = axes.iter().map(|&k| self.strides[k].abs()).filter(|&n| n > 1 && span(n).min(reach) / 2 > n);
        let first = self.offset + axes.iter().map(|&k| self.strides[k].min(0) * (sizes[k] - 1)).sum::<i32>();
        let meets = t.factors.len() > 1 && range.start <= first + reach && first < range.end;
        let carries = |n: i32| t.factors.iter().map(|f| f.remainders(ADDRESS, n).1 as i64).sum::<i64>() >= n as i64;
        rows.filter(|&n| meets && carries(n)).map(|n| (span(n).min(reach) >> grain(n)) as usize).max().unwrap_or(0)
    }

    fn follows(&self, a: usize, n: i32, b: usize) -> bool {
        self.strides[a].checked_mul(n) == Some(self.strides[b]) && self.list.iter().all(|x| x.0.follows(a, n, b))
    }

    /// From index i of an axis on.
    fn from(&self, k: usize, i: i32) -> View {
        let list = self.list.as_ref().map(|(list, stride)| (list.from(k, i).into(), *stride));
        View { offset: self.offset + i * self.strides[k], list, ..self.clone() }
    }

    fn remove(&mut self, k: usize) {
        self.strides.remove(k);
        self.list.iter_mut().for_each(|x| x.0.remove(k));
    }

    fn axes(&self, sizes: &[i32]) -> BTreeSet<usize> {
        (CARD..sizes.len()).filter(|&k| sizes[k] > 1 && self.has(k)).collect()
    }

    /// If an address gives the index by division: the axes by rising stride, and the span below each and of all.
    fn nested(&self, sizes: &[i32]) -> Option<(Vec<(usize, i32)>, i32)> {
        let mut axes =
            Vec::from_iter(self.axes(sizes).into_iter().filter(|&k| k != CARD || !self.each).map(|k| (k, 0)));
        axes.sort_by_key(|x| self.strides[x.0].abs());
        let mut span = 1;
        for (k, below) in &mut axes {
            (*below, span) = (span, span + (sizes[*k] - 1) * self.strides[*k].abs());
        }
        (self.list.is_none() && axes.iter().all(|&(k, below)| below <= self.strides[k].abs())).then_some((axes, span))
    }
}

/// Adds terms up, but for their common factors, if that is less work than to let each meet all the others.
fn lumped(terms: Vec<Term>, others: &[Term], outer: bool) -> Vec<Term> {
    if terms.len() < 2 || others.is_empty() {
        return terms;
    }
    let (mut rest, mut common) = (terms.clone(), Term::new(Cell::ONE));
    for f in &terms[0].factors {
        if let Some(places) = Option::<Vec<_>>::from_iter(rest.iter().map(|x| x.factors.iter().position(|g| g == f))) {
            rest.iter_mut().zip(places).for_each(|(x, i)| drop(x.factors.remove(i)));
            common.factors.push(f.clone());
        }
    }
    let longest =
        |side: &[Term]| side.iter().flat_map(|x| x.factors.iter().map(|f| f.entries.len()).max()).sum::<usize>();
    let (m, n) = (terms.len() - 1, others.len() - 1);
    let spared = if outer { 50 * m * n } else { m * longest(others) + 8 * n.min(1) * longest(&rest) };
    let work = rest.iter().fold(0, |all, x| size(&x.factors).saturating_add(all));
    if work <= spared { vec![common.times(added(&rest))] } else { terms }
}

/// The part where all these differences are 0. Those that lie in the same factors are met as one.
fn met(mut term: Term, shared: &BTreeSet<usize>, kept: &BTreeSet<usize>) -> Term {
    let mut shared = Vec::from_iter(shared.iter().map(|k| APART + k));
    shared.sort_by_key(|&k| (kept.contains(&(k - APART)), Reverse(term.range(k).len())));
    for (i, &k) in shared.iter().enumerate() {
        for &j in &shared[i + 1..] {
            if term.factors.iter().all(|f| (f.span[j] > 0) == (f.span[k] > 0)) {
                let [step, far] = [k, j].map(|axis| term.range(axis)).map(|x| x.end.max(1 - x.start));
                term = if step < (1 << 29) / far { term.map([j], |_| along(k, step)) } else { term };
            }
        }
        term = term.meet(k);
    }
    term
}

/// The entrywise product on the shared axes. Those that aren't kept are summed.
fn entrywise(left: Vec<Term>, right: Vec<Term>, shared: &BTreeSet<usize>, kept: &BTreeSet<usize>) -> Vec<Term> {
    let forth = |k| plus(&along(APART + k, 1), &along(k, kept.contains(&k) as i32));
    let right = Vec::from_iter(right.into_iter().map(|b| b.map(shared.iter().copied(), |k| along(APART + k, -1))));
    let unmet = right.iter().any(|b| b.range(UNMET) != (0..1));
    let left = Vec::from_iter(
        left.into_iter().map(|a| if unmet { a.meet(UNMET) } else { a }.map(shared.iter().copied(), forth)),
    );
    let product = |i: usize| {
        let (a, b) = (&left[i / right.len()], &right[i % right.len()]);
        let factors = [&a.factors[..], &b.factors].concat();
        let both = Term { scale: a.scale * b.scale, offset: plus(&a.offset, &b.offset), factors };
        Some(met(both, shared, kept)).filter(|t| t.scale != Cell::ZERO)
    };
    let (n, some) = (left.len() * right.len(), |i: Range<usize>| Vec::from_iter(i.filter_map(product)));
    if is_light(&left) && is_light(&right) { some(0..n) } else { abreast(n, n / 64 + 1, some).concat() }
}

fn is_light(terms: &[Term]) -> bool {
    terms.iter().flat_map(|x| &x.factors).map(|x| x.entries.len() + 8).sum::<usize>() < 2048
}

/// The same array on more axes.
fn repeated(terms: Vec<Term>, axes: BTreeSet<usize>, sizes: &[i32]) -> Vec<Term> {
    let repeat = |t: Term, k: usize| t.times_bits(k, sizes[k], &ONES[..bits_for(sizes[k] as usize)]);
    axes.into_iter().fold(terms, |terms, k| terms.into_iter().flat_map(|t| repeat(t, k)).collect())
}

fn eq_bits(point: &[Cell]) -> Vec<[Cell; 2]> {
    point.iter().map(|&r| [Cell::ONE - r, r]).collect()
}

/// What a line has computed, and not yet stored.
pub struct Parcel {
    out: View,
    sizes: Vec<i32>,
    terms: Vec<Term>,
    add: bool,
    waiting: Option<(&'static Json, usize)>,
}

#[derive(Clone, Copy)]
pub struct Arrays {
    cards: i32,
    /// Whether a sum may be cut at borders. Its pieces may not.
    parts: bool,
    buffers: Table<Buffer>,
    /// The same as declared, for jobs that run beside those which change a buffer.
    shapes: Table<Buffer>,
}

impl Arrays {
    pub fn new(memory: Memory) -> Arrays {
        let buffer = |b: &crate::memory::Buffer| Buffer {
            n: b.n.try_into().unwrap_or(i32::MAX),
            each: b.each,
            is_list: b.kind == "list",
            ..Buffer::default()
        };
        let [buffers, shapes] = [(); 2].map(|_| {
            let mut all = Table::new(memory.buffers.numbering());
            all.numbering().iter().for_each(|(name, &i)| _ = unsafe { all.insert(name, buffer(memory.buffers.at(i))) });
            all
        });
        Arrays { cards: memory.cards as i32, parts: true, buffers, shapes }
    }

    pub fn list(&mut self, name: &str, list: Vec<i32>) {
        self.buffer(name).list = list;
    }

    /// Sets n entries to a table eq, whose point begins with the card's bits.
    pub fn tensor(&mut self, spot: &Json, n: i32, point: &[Cell]) {
        let (view, bits, low) = (self.spot(spot), eq_bits(point), bits_for(self.runs(spot)));
        self.erase(&view, &[1, self.cards, n]);
        self.add(
            &view,
            Term::new(Cell::ONE).times_bits(CARD, 1 << low, &bits[..low]).remove(0).times_bits(
                CARD + 1,
                n,
                &bits[low..],
            ),
        );
    }

    /// Sets a buffer to 0, which takes no memory.
    pub fn forget(&mut self, name: &str) {
        let b = self.buffer(name);
        *b = Buffer { n: b.n, each: b.each, is_list: b.is_list, ..Buffer::default() };
    }

    fn buffer(&mut self, name: &str) -> &mut Buffer {
        unsafe { self.buffers.get_mut(name) }.unwrap_or_else(|| reject!("{name} is not declared"))
    }

    /// Once this is done, lines may read the buffer side by side.
    pub fn prepare(&mut self, name: &str) {
        self.tidy(name);
    }

    fn tidy(&mut self, name: &str) -> &Buffer {
        if self.buffers[name].tidied != self.buffers[name].terms.len() {
            self.buffer(name).tidy();
        }
        &self.buffers[name]
    }

    fn shown<'a>(&'a mut self, view: &'a View) -> &'a Buffer {
        view.instead.as_deref().unwrap_or_else(|| self.tidy(view.name))
    }

    fn harm(mut self, view: &View, sizes: &[i32]) -> usize {
        self.shown(view).terms.iter().map(|t| view.harm(sizes, t)).sum()
    }

    fn view(&self, json: &Json, dims: usize) -> View {
        let (name, mut strides) = (json["b"].text(), vec![0, json.or("c", 0)]);
        strides.extend(json.get("s").map_or(vec![0; dims], |s| s.list().iter().map(Json::to).collect()));
        let list = json.get("l").map(|list| (Box::new(self.view(list, dims)), json.or("ls", 0)));
        View {
            name,
            each: self.shapes[name].each,
            offset: json.or("o", 0),
            strides,
            list,
            instead: None,
            weighs: false,
        }
    }

    /// A spot, or a buffer's name, as a view with one dim.
    fn spot(&self, json: &Json) -> View {
        let name = json.get_or_self("b").text();
        let [offset, c] = ["o", "c"].map(|key| if let Json::Text(_) = json { 0 } else { json.or(key, 0) });
        View {
            name,
            each: self.shapes[name].each,
            offset,
            strides: vec![0, c, 1],
            list: None,
            instead: None,
            weighs: false,
        }
    }

    /// For how many cards a spot has runs.
    pub fn runs(&self, spot: &Json) -> usize {
        if self.spot(spot).has(CARD) { self.cards as usize } else { 1 }
    }

    /// Gives each entry the address that the view names for its index. Axes that aren't kept are summed.
    fn addressed(&self, mut term: Term, view: &View, kept: &dyn Fn(usize) -> bool) -> Term {
        if let Some((list, stride)) = &view.list {
            let b = &self.buffers[list.name];
            ensure!(!b.list.is_empty(), "the list {} is not made of constants", list.name);
            term = self.addressed(term, list, &|_| true).map([CARD], |_| place([b.each as i32 * b.n, 1]));
            term = term.look_up(ADDRESS, |i| stride * b.list[i as usize]);
        }
        let step = |k| plus(&along(k, kept(k) as i32), &along(ADDRESS, view.strides[k]));
        term.map(CARD..view.strides.len(), step).shifted(ADDRESS, view.offset)
    }

    /// The terms times a view that has no other axes, on the axes that are kept.
    fn gathered(&mut self, terms: Vec<Term>, view: &View, kept: &dyn Fn(usize) -> bool) -> Vec<Term> {
        let shared = BTreeSet::from([ADDRESS, if view.each { CARD } else { ADDRESS }]);
        let times = |term| {
            let term = self.addressed(term, view, kept);
            let found = self.shown(view).around(term.range(ADDRESS));
            let loose = |t: &Term| {
                t.range(UNMET) == (0..1) && size(&t.factors) > 1024 && t.factors.iter().all(|f| f.entries.len() <= 64)
            };
            if view.list.is_some() && !view.each && loose(&term) && found.iter().any(loose) {
                let a = term.map([ADDRESS], |_| along(UNMET, 1));
                let both = |b: Term| Term {
                    scale: a.scale * b.scale,
                    offset: plus(&a.offset, &b.offset),
                    factors: [&a.factors[..], &b.factors].concat(),
                };
                return found.into_iter().map(|b| both(b.meet(UNMET).map([ADDRESS], |_| along(UNMET, -1)))).collect();
            }
            entrywise(vec![term], found, &shared, &[CARD].into())
        };
        terms.into_iter().flat_map(times).collect()
    }

    /// What a view shows, on the axes that it has.
    fn get(&mut self, view: &View, sizes: &[i32]) -> Vec<Term> {
        self.each(view, sizes, |term| term)
    }

    fn each<T: Send + Sync>(&mut self, view: &View, sizes: &[i32], then: impl Fn(Term) -> T + Sync) -> Vec<T> {
        let Some((axes, span)) = view.nested(sizes) else {
            let terms = self.gathered(repeated(vec![Term::new(Cell::ONE)], view.axes(sizes), sizes), view, &|_| true);
            return terms.into_iter().map(then).collect();
        };
        let first = view.offset + axes.iter().map(|&(k, _)| view.strides[k].min(0) * (sizes[k] - 1)).sum::<i32>();
        let shift = if view.each { view.strides[CARD] } else { 0 };
        let far = shift * (self.cards - 1);
        let all = self.shown(view).around(first + far.min(0)..first + far.max(0) + span);
        let some = |i: Range<usize>| {
            let mut terms = Vec::from_iter(
                all[i].iter().map(|t| t.clone().shifted(ADDRESS, -first).map([CARD], |_| place([-shift, 1]))),
            );
            for &(k, below) in axes.iter().rev() {
                let (stride, sign) = (view.strides[k].abs(), view.strides[k].signum());
                let divided = |term: Term| {
                    // Where the view has gaps, the borders go where the term has its own.
                    let lead =
                        Some((-term.offset[ADDRESS]).rem_euclid(stride)).filter(|x| x + below <= stride).unwrap_or(0);
                    let within = term.shifted(ADDRESS, lead).cut(ADDRESS, 0..sizes[k] * stride);
                    within
                        .into_iter()
                        .flat_map(|t| t.divide(ADDRESS, stride, k))
                        .map(move |t| t.shifted(ADDRESS, -lead))
                };
                let turned = |t: Term| t.shifted(k, sign.min(0) * (sizes[k] - 1)).map([k], |k| along(k, sign));
                terms = terms.into_iter().flat_map(divided).map(turned).collect();
            }
            Vec::from_iter(terms.iter().flat_map(|term| term.cut(ADDRESS, 0..1)).map(&then))
        };
        if is_light(&all) {
            some(0..all.len())
        } else {
            abreast(all.len(), all.len() / 64 + 1, some).into_iter().flatten().collect()
        }
    }

    fn pack(&self, out: &View, sizes: &[i32], terms: Vec<Term>, add: bool) -> Parcel {
        let terms = terms.into_iter().filter(|term| term.scale != Cell::ZERO);
        let terms = terms.map(|term| self.addressed(term, out, &|k| k == CARD && out.each));
        let terms = terms.map(|term| if term.range(ADDRESS).len() <= 64 { term.meet(UNMET) } else { term }).collect();
        Parcel { out: out.clone(), sizes: sizes.into(), terms, add, waiting: None }
    }

    pub fn store(&mut self, Parcel { out, sizes, terms, add, waiting }: Parcel) {
        if !add {
            self.erase(&out, &sizes);
        }
        self.buffer(out.name).terms.extend(terms);
        self.buffer(out.name).waiting.extend(waiting);
    }

    fn add(&mut self, view: &View, terms: Vec<Term>) {
        self.store(self.pack(view, &[], terms, true));
    }

    /// Sets the entries that a view names to 0.
    fn erase(&mut self, view: &View, sizes: &[i32]) {
        let (b, minus) = (self.buffer(view.name), Cell::ZERO - Cell::ONE);
        if b.terms.is_empty() && b.entries.is_empty() {
            return;
        }
        let Some((axes, span)) = view.nested(sizes) else {
            let mut named = BTreeSet::new();
            each_index(sizes, |index| _ = named.insert([self.address(view, index), index[CARD] * view.each as i32]));
            let named = Term::new(minus).times(named.into_iter().map(|at| (place(at), Cell::ONE)).collect());
            let (b, both) = (self.tidy(view.name), [ADDRESS, CARD].into());
            let old = entrywise(b.around(named.range(ADDRESS)), vec![named], &both, &both);
            return self.buffer(view.name).terms.extend(old);
        };
        if axes.iter().map(|x| sizes[x.0]).product::<i32>() == span
            && view.strides.iter().all(|&s| s >= 0)
            && !(view.each && view.strides[CARD] != 0)
        {
            let (first, end) = (view.offset, view.offset + span);
            b.entries.extract_if([first, 0]..[end, 0], |_, _| true).for_each(drop);
            b.terms =
                b.terms.iter().flat_map(|t| [t.cut(ADDRESS, 0..first), t.cut(ADDRESS, end..b.n)]).flatten().collect();
            return;
        }
        let old = self.get(view, sizes).into_iter().map(|term| Term { scale: minus * term.scale, ..term });
        self.add(view, old.collect());
    }

    /// Card after card, if the spot depends on the card. The list "pos" of an open takes its points in this way.
    pub fn write(&mut self, spot: &Json, cells: &[Cell]) {
        let (view, n) = (self.spot(spot), (cells.len() / self.runs(spot)) as i32);
        if n > 0 {
            self.erase(&view, &[1, self.cards, n]);
        }
        for (&x, i) in cells.iter().zip(0..).filter(|x| *x.0 != Cell::ZERO) {
            let at = [self.address(&view, &[0, i / n, i % n]), i / n * view.each as i32];
            self.buffer(view.name).entries.insert(at, x);
        }
    }

    /// n entries for each of the spot's runs.
    pub fn read(&mut self, spot: &Json, n: usize) -> Vec<Cell> {
        let mut cells = vec![Cell::ZERO; self.runs(spot) * n];
        let terms = if n > 0 { self.get(&self.spot(spot), &[1, self.cards, n as i32]) } else { vec![] };
        for (index, x) in added(&Vec::from_iter(terms.into_iter().map(|t| t.meet(UNMET)))) {
            cells[index[CARD] as usize * n + index[CARD + 1] as usize] = x;
        }
        cells
    }

    /// A view's multilinear extension, given each dim's size and point. The card's come first.
    pub fn at(&mut self, view: &Json, dims: &[(usize, &[Cell])]) -> Cell {
        let mut sizes = Vec::<i32>::from_iter([1].into_iter().chain(dims.iter().map(|dim| dim.0.try_into().unwrap())));
        let (view, mut bits) = (self.view(view, dims.len() - 1), Vec::from_iter(dims.iter().map(|dim| eq_bits(dim.1))));
        let moving = |sizes: &[i32]| Vec::from_iter((CARD + 1..sizes.len()).filter(|&k| sizes[k] > 1 && view.has(k)));
        let next = |sizes: &[i32], a| moving(sizes).into_iter().find(|&b| view.follows(a, sizes[a], b)).map(|b| (a, b));
        while let Some((a, b)) = moving(&sizes)
            .into_iter()
            .filter(|&a| (sizes[a] * view.strides[a]).count_ones() == 1)
            .find_map(|a| next(&sizes, a))
        {
            (sizes[a], sizes[b], bits[a - CARD]) =
                (sizes[a] * sizes[b], 1, [&bits[a - CARD][..], &bits[b - CARD]].concat());
        }
        let mut axes = Vec::from_iter(view.axes(&sizes));
        ensure!(sizes.len() <= APART, "too many dims");
        let weigh =
            |terms: Vec<Term>, &k| terms.into_iter().flat_map(|t| t.times_bits(k, sizes[k], &bits[k - CARD])).collect();
        let weights = |x: Arrays| x.pack(&view, &[], axes.iter().fold(vec![Term::new(Cell::ONE)], weigh), true);
        let (mut late, mut rest) = self.behind(&view, Some(&weights));
        // Some terms had better meet the weights at their addresses.
        let crosses = |t: &Term| view.harm(&sizes, t) > 0 && t.factors.iter().all(|f| f.entries.len() <= 512);
        let b = self.shown(&rest);
        if b.terms.iter().any(crosses) {
            let (odd, terms) = b.terms.iter().cloned().partition(crosses);
            rest.instead = Some(Buffer { entries: b.entries.clone(), terms, ..Buffer::default() }.into());
            let met = entrywise(weights(*self).terms, odd, &[ADDRESS, CARD].into(), &[].into());
            late = late + met.into_iter().map(|x| x.meet(UNMET).scale).sum();
        }
        axes.sort_by_key(|&k| sizes[k]);
        let bound = |term| axes.iter().fold(term, |term: Term, &k| term.bind(k, &bits[k - CARD])).meet(UNMET).scale;
        late + Cell::dot(self.each(&rest, &sizes, |term| [term.scale, bound(Term { scale: Cell::ONE, ..term })]))
    }

    /// The sizes, output, inputs and scale of a sum or copy.
    fn parts(&self, line: &Json) -> (Vec<i32>, View, Vec<View>, Cell) {
        let mut sizes = Vec::from_iter([1, self.cards].into_iter().chain(line["dims"].list().iter().map(Json::to)));
        let (all, scale) = (sizes.clone(), line.get("scale").map(|x| Cell::constant(x.element())));
        let view = |x| self.unlisted(self.view(x, all.len() - 2), &all);
        let out = view(&line["out"]);
        if let Json::List(inputs) = &line["in"] {
            return (sizes, out, inputs.iter().map(view).collect(), scale.unwrap_or(Cell::ONE));
        }
        (CARD..sizes.len()).filter(|&k| !out.has(k)).for_each(|k| sizes[k] = 1);
        ensure!(!view(&line["in"]).each || sizes[CARD] == self.cards, "the cards copy to one entry");
        (sizes, out, vec![view(&line["in"])], Cell::ONE)
    }

    /// Without its list, if strides can say the same.
    fn unlisted(&self, view: View, sizes: &[i32]) -> View {
        let sizes =
            Vec::from_iter((0..sizes.len()).map(|k| if view.list.iter().any(|x| x.0.has(k)) { sizes[k] } else { 1 }));
        let mut plain = View { offset: self.address(&view, &[0; AXES]), list: None, ..view.clone() };
        (0..sizes.len())
            .filter(|&k| sizes[k] > 1)
            .for_each(|k| plain.strides[k] = self.address(&view, &along(k, 1)) - plain.offset);
        let mut same = plain.has(CARD) == view.has(CARD);
        each_index(&sizes, |index| {
            let at = plain.strides.iter().zip(index).fold(plain.offset as i64, |x, (&s, &i)| x + s as i64 * i as i64);
            same = same && self.address(&view, index) as i64 == at
        });
        if same { plain } else { view }
    }

    fn cost(mut self, sizes: &[i32], inputs: &[View]) -> usize {
        let long = |x: &Buffer| {
            x.entries.len() >= 2048 || x.terms.iter().any(|x| x.factors.iter().any(|f| f.entries.len() >= 2048))
        };
        let axes = Vec::from_iter(inputs.iter().map(|x| x.axes(sizes)));
        let joint = |own: &BTreeSet<usize>| {
            let near = Vec::from_iter(axes.iter().filter(|x| !x.is_disjoint(own)));
            let all = BTreeSet::from_iter(near.iter().copied().flatten());
            (near.len() > 1) as usize * all.iter().map(|&&k| sizes[k] as usize).product::<usize>()
        };
        inputs
            .iter()
            .zip(&axes)
            .map(|(x, own)| if long(self.shown(x)) { joint(own) } else { self.harm(x, sizes) })
            .sum()
    }

    /// Its output has one reader, which can bring weights to its inputs.
    pub fn wait(&mut self, line: &'static Json) -> Parcel {
        let (sizes, out, inputs, scale) = self.parts(line);
        let cost = self.cost(&sizes, &inputs)
            + inputs.iter().flat_map(|x| &self.buffers[x.name].waiting).map(|x| x.1).sum::<usize>();
        if cost < 64 {
            return self.sum(&sizes, &out, inputs, scale, line.or("add", false));
        }
        Parcel { waiting: Some((line, cost)), ..self.pack(&out, &sizes, vec![], line.or("add", false)) }
    }

    /// What some waiting lines add under weights, and the view with the results of the others.
    fn behind(self, view: &View, weights: Option<&dyn Fn(Arrays) -> Parcel>) -> (Cell, View) {
        let b = &self.buffers[view.name];
        if b.waiting.is_empty() {
            return (Cell::ZERO, view.clone());
        }
        let tidy = |entries, terms| {
            let mut b = Buffer { entries, terms, ..Buffer::default() };
            b.tidy();
            Arc::new(b)
        };
        let weights = weights.map(|x| tidy([].into(), x(self).terms));
        let share = |i: Range<usize>| {
            let ((sizes, out, mut inputs, scale), mut late) = (self.parts(b.waiting[i.start].0), Cell::ZERO);
            let weights = View { instead: weights.clone(), weighs: true, ..out.clone() };
            let harm = weights.instead.as_ref().map_or(usize::MAX, |_| 2 * self.harm(&weights, &sizes));
            if let Some(k) = inputs.iter().position(|x| !self.buffers[x.name].waiting.is_empty()) {
                let source = replace(&mut inputs[k], weights.clone());
                let pulled = |mut x: Arrays| x.sum(&sizes, &source, inputs.clone(), scale, true);
                (late, inputs[k]) = self.behind(&source, Some(&pulled as _).filter(|_| harm < b.waiting[i.start].1));
            }
            if self.cost(&sizes, &inputs) <= harm.max(63) {
                return (late, { self }.sum(&sizes, &out, inputs, scale, true).terms);
            }
            let nowhere = View { each: false, offset: 0, strides: vec![0; sizes.len()], ..out };
            inputs.push(weights);
            (late + { self }.sum(&sizes, &nowhere, inputs, scale, true).terms.iter().map(|x| x.scale).sum(), vec![])
        };
        let (late, terms): (Vec<_>, Vec<_>) = abreast(b.waiting.len(), 1, share).into_iter().unzip();
        let instead = Some(tidy(b.entries.clone(), [b.terms.clone(), terms.concat()].concat()));
        (late.into_iter().sum(), View { instead, ..view.clone() })
    }

    /// An axis and borders on it, if the sum keeps its factors between these.
    fn borders(&self, sizes: &[i32], out: &View, inputs: &[View]) -> Option<(usize, Vec<i32>)> {
        (CARD + 1..sizes.len()).filter(|&k| self.parts && sizes[k] > 1).find_map(|k| {
            let (n, own) = (sizes[k], || inputs.iter().filter(move |x| x.has(k)));
            let listed = || own().filter(|x| x.list.iter().any(|list| list.0.has(k)));
            let plain = |n| listed().any(|x| self.unlisted(x.clone(), &resized(sizes, k, n)).list.is_none());
            // A product of matrices over a short axis is so many outer products.
            let kept =
                |axes: BTreeSet<usize>| (&axes & &out.axes(sizes)).iter().map(|&j| sizes[j] as u64).product::<u64>();
            let (apart, joint) =
                (own().map(|x| kept(x.axes(sizes))).sum::<u64>(), kept(own().flat_map(|x| x.axes(sizes)).collect()));
            let outer = !out.has(k) && joint > n as u64 * (apart + 256);
            if n <= 16 && (outer || plain(1)) {
                return Some((k, (0..=n).collect()));
            }
            // Many short rows that begin off the grain would carry out of the lowest bits.
            let grain = 1 << n.trailing_zeros().min(3);
            let rows =
                |x: &&View| x.strides[k] == 1 && x.axes(sizes).iter().any(|&j| x.strides[j] == n && sizes[j] >= 128);
            if let Some(off) =
                own().filter(rows).map(|x| x.offset % grain).find(|&off| off > 0 && 2 < grain && grain < n)
            {
                return Some((k, vec![0, grain - off, n - off, n]));
            }
            // A list that wraps a short last group is a stride until then.
            let last = || n - 256 + Vec::from_iter(n - 255..n).partition_point(|&m| plain(m)) as i32;
            (n > 1024 && plain(n - 256)).then(|| (k, vec![0, last(), n]))
        })
    }

    fn sum(&mut self, sizes: &[i32], out: &View, mut inputs: Vec<View>, scale: Cell, add: bool) -> Parcel {
        // Dims that all views see as one are joined.
        let (mut sizes, mut out) = (sizes.to_vec(), out.clone());
        for b in (CARD + 1..sizes.len()).rev() {
            let joins =
                |&a: &usize| a != b && inputs.iter().chain([&out]).all(|x| sizes[b] == 1 || x.follows(a, sizes[a], b));
            if let Some(a) = (CARD + 1..sizes.len()).find(joins).filter(|&a| sizes[a].checked_mul(sizes[b]).is_some()) {
                sizes[a] *= sizes[b];
                sizes.remove(b);
                inputs.iter_mut().chain([&mut out]).for_each(|x| x.remove(b));
            }
        }
        ensure!(sizes.len() <= APART, "too many dims");
        let (sizes, out) = (&sizes[..], &out);
        if let Some((k, borders)) = self.borders(sizes, out, &inputs) {
            let part = |x: &[i32]| {
                let sizes = resized(sizes, k, x[1] - x[0]);
                let inputs = inputs.iter().map(|view| self.unlisted(view.from(k, x[0]), &sizes)).collect();
                Arrays { parts: false, ..*self }.sum(&sizes, &out.from(k, x[0]), inputs, scale, true).terms
            };
            return Parcel { terms: borders.windows(2).flat_map(part).collect(), ..self.pack(out, sizes, vec![], add) };
        }
        let idle = (CARD + 1..sizes.len()).filter(|&k| !inputs.iter().chain([out]).any(|view| view.has(k)));
        let mut terms = vec![Term::new(scale * Cell::constant(idle.map(|k| F(sizes[k] as u128)).product()))];
        let mut had = BTreeSet::new();
        inputs.sort_by_key(|view| (view.nested(sizes).is_none(), view.axes(sizes).len()));
        if inputs.iter().any(|view| view.weighs) {
            let size = |view: &View| view.axes(sizes).iter().map(|&k| sizes[k] as u64).product::<u64>();
            inputs.sort_by_key(|view| (view.nested(sizes).is_none(), !view.weighs, size(view)));
        }
        // A long array without factors comes last, so that each of its entries is multiplied once.
        let size = |view: &View| view.axes(sizes).iter().map(|&k| sizes[k] as usize).product::<usize>();
        inputs
            .sort_by_key(|view| (view.nested(sizes).is_none(), size(view).min(self.shown(view).entries.len()) >= 2048));
        if inputs.iter().any(|view| Some(self.shown(view)).is_some_and(|x| x.terms.is_empty() && x.entries.is_empty()))
        {
            return self.pack(out, sizes, vec![], add);
        }
        for (i, view) in inputs.iter().enumerate() {
            let own = view.axes(sizes);
            // Short factors can meet at their addresses, if few indices are needed later.
            let few = (CARD + 1..sizes.len()).filter(|&k| out.has(k)).map(|k| sizes[k] as usize).product::<usize>();
            if i > 0 && i + 1 == inputs.len() && self.harm(view, sizes) >= few {
                terms = self.gathered(repeated(terms, &own - &had, sizes), view, &|k| k == CARD || out.has(k));
                had.extend(own);
                break;
            }
            terms = if view.nested(sizes).is_none() {
                self.gathered(repeated(terms, &own - &had, sizes), view, &|_| true)
            } else {
                let kept = inputs[i + 1..].iter().chain([out]).flat_map(|view| view.axes(sizes)).collect();
                let right = lumped(self.get(view, sizes), &terms, own.is_disjoint(&had));
                let left = lumped(terms, &right, own.is_disjoint(&had));
                entrywise(left, right, &(&own & &had), &kept)
            };
            had.extend(own);
        }
        self.pack(out, sizes, repeated(terms, &out.axes(sizes) - &had, sizes), add)
    }

    fn address(&self, view: &View, index: &[i32]) -> i32 {
        let listed = view.list.as_ref().map_or(0, |(list, stride)| stride * self.listed(list, index));
        view.offset + view.strides.iter().zip(index).map(|(s, i)| s * i).sum::<i32>() + listed
    }

    fn listed(&self, view: &View, index: &[i32]) -> i32 {
        let b = &self.buffers[view.name];
        ensure!(!b.list.is_empty(), "the list {} is not made of constants", view.name);
        b.list[(self.address(view, index) + b.each as i32 * index[CARD] * b.n) as usize]
    }

    fn set_list(&mut self, sizes: &[i32], out: &View, value: impl Fn(&Arrays, &[i32]) -> i32) {
        let (runs, b) = (if out.each { self.cards } else { 1 }, self.buffer(out.name));
        b.list.resize((runs * b.n) as usize, 0);
        let (mut list, n) = (b.list.clone(), b.n);
        each_index(sizes, |index| {
            list[(self.address(out, index) + index[CARD] % runs * n) as usize] = value(self, index)
        });
        self.buffer(out.name).list = list;
    }

    /// The terms of eq or powers.
    fn table(&mut self, line: &Json, n: i32) -> Vec<Term> {
        let (bits, woven, sizes) = (bits_for(n as usize), line.or("woven", false), [1, self.cards]);
        let spots = Vec::from_iter(["r", "x", "pos", "w"].into_iter().filter_map(|key| line.get(key)));
        let (t, runs) = (line.or("t", bits), spots.iter().map(|spot| self.runs(spot)).max().unwrap());
        let (all, mut terms) = (Vec::from_iter(spots.iter().map(|spot| self.read(spot, t))), vec![]);
        for card in 0..runs {
            let own = Vec::from_iter(all.iter().map(|x| &x[if x.len() > t { card * t } else { 0 }..][..t]));
            let powers = |(&x, &w)| {
                let low = if woven { bits_for(self.cards as usize) } else { 0 };
                let squares =
                    Vec::from_iter(successors(Some(x), |&x| Some(x * x)).map(|x| [Cell::ONE, x]).take(low + bits));
                Term::new(w).times_bits(CARD, 1 << low, &squares[..low]).remove(0).times_bits(
                    CARD + 1,
                    n,
                    &squares[low..],
                )
            };
            let mut found = match own[..] {
                [x, w] => x.iter().zip(w).flat_map(powers).collect(),
                _ => Term::new(Cell::ONE).times_bits(CARD + 1, n, &eq_bits(own[0])),
            };
            if !woven {
                found = repeated(found, self.spot(&line["out"]).axes(&sizes), &sizes);
            }
            let cards = if runs > 1 { card as i32..card as i32 + 1 } else { 0..self.cards };
            terms.extend(found.iter().flat_map(|term| term.cut(CARD, cards.clone())));
        }
        terms
    }

    /// const, zero, sum, copy, index, eq, powers or spread.
    /// On elements, all but const and zero return a parcel, and leave their output as it is.
    pub fn run(&mut self, op: &str, line: &Json) -> Option<Parcel> {
        let dims = line.get("dims").map(|dims| Vec::from_iter(dims.list().iter().map(Json::to)));
        let out = dims.as_ref().map_or_else(|| self.spot(&line["out"]), |dims| self.view(&line["out"], dims.len()));
        let (n, is_list) = (
            line.get("len").or(line.get("n")).map_or(self.shapes[out.name].n, Json::to),
            self.shapes[out.name].is_list,
        );
        let mut sizes = [vec![1, self.cards], dims.unwrap_or(vec![n])].concat();
        let view = |json| self.view(json, out.strides.len() - 2);
        match (op, is_list) {
            _ if sizes.contains(&0) => {}
            ("zero", false) => self.forget(out.name),
            ("const", false) => {
                // A mask with few zeros is all ones, less these.
                let data = Vec::<F>::from_iter(line["data"].list().iter().map(Json::element));
                let ones = n >= 1024 && 8 * data.iter().filter(|&&x| x != F(1)).count() < data.len();
                self.write(&line["out"], &Vec::from_iter(data.iter().map(|&x| Cell::constant(x - F(ones as u128)))));
                ones.then(|| self.add(&out, repeated(vec![Term::new(Cell::ONE)], out.axes(&sizes), &sizes)));
            }
            ("sum" | "copy", false) => {
                let (sizes, out, inputs, scale) = self.parts(line);
                return Some(self.sum(&sizes, &out, inputs, scale, line.or("add", false)));
            }
            ("eq" | "powers" | "spread", false) => {
                let dealt = |term: Term| term.map([CARD], |_| [0; AXES]).divide(CARD + 1, n, CARD);
                let terms = match line.get("in") {
                    Some(spot) => self
                        .get(&self.spot(spot), &[1, self.cards, self.cards * n])
                        .into_iter()
                        .flat_map(dealt)
                        .collect(),
                    None => self.table(line, n),
                };
                return Some(self.pack(&out, &sizes, terms, line.or("add", false)));
            }
            ("zero", true) => self.set_list(&sizes, &out, |_, _| 0),
            ("const", true) => {
                self.buffer(out.name).list = line["data"].list().iter().map(|x| x.to::<u32>() as i32).collect()
            }
            ("copy" | "index", true) => {
                let part =
                    |x| (view(Json::get(x, "view").unwrap_or(x)), x.or("div", 1), x.or("mod", 0), x.or("mul", 1));
                let parts: Vec<_> = if let Json::List(parts) = &line["in"] {
                    parts.iter().map(part).collect()
                } else {
                    vec![part(&line["in"])]
                };
                let (first, steps) =
                    (line.or("o", 0), Vec::<i64>::from_iter(line.get("s").iter().flat_map(|s| s.list()).map(Json::to)));
                sizes[CARD] = if out.has(CARD) { self.cards } else { 1 };
                self.set_list(&sizes, &out, |arrays, index| {
                    let digits = parts.iter().map(|(view, div, modulus, mul): &(View, i64, i64, i64)| {
                        let x = arrays.listed(view, index) as u32 as i64 / div;
                        mul * x.checked_rem(*modulus).unwrap_or(x)
                    });
                    let own = steps.iter().zip(&index[CARD + 1..]).map(|(s, &i)| s * i as i64);
                    (first + own.chain(digits).sum::<i64>()) as i32
                });
            }
            (op, _) => reject!("a circuit has no such {op}"),
        }
        None
    }
}

fn resized(sizes: &[i32], k: usize, n: i32) -> Vec<i32> {
    [&sizes[..k], &[n], &sizes[k + 1..]].concat()
}

fn each_index(sizes: &[i32], mut visit: impl FnMut(&[i32])) {
    let mut index = vec![0; sizes.len()];
    loop {
        visit(&index);
        let Some(k) = (0..sizes.len()).rfind(|&k| index[k] + 1 < sizes[k]) else { return };
        index[k] += 1;
        index[k + 1..].fill(0);
    }
}
