// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A sum-check needs only one value of a public operand, the sum of its entries under a weight.
//! So large operands need not be laid out. The lines that write them are put off, and the weight is pulled back through these.

use crate::arithmetic::products;
use crate::field::{F, Field};
use crate::flow::Map;
use crate::json::Json;
use crate::memory::{Memory, View};
use crate::parallel::parallel;
use crate::tiles::{Tile, Tiling};
use crate::{Line, Machine};
use std::collections::HashMap;
use std::iter::{once, successors};
use std::ops::Range;
use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// The most entries in a block or a tile.
pub const ROOM: usize = 512;

/// Entry start + i has the weight table[at + i], times the block's scale on the card.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Block {
    pub start: usize,
    pub end: usize,
    pub at: usize,
}

/// A weight on a buffer's entries, which is 0 outside its blocks. These are in order, and don't overlap.
pub struct Weight<T> {
    blocks: Vec<Block>,
    scales: Vec<T>,
    copies: usize,
    pub table: Arc<Vec<T>>,
    /// For each run of 2^shift entries, the first block that ends after its start.
    index: Vec<usize>,
    shift: u32,
}

impl<T: Field> Weight<T> {
    /// Weights that add up to these blocks, which may overlap.
    pub fn layers(blocks: Vec<Block>, scales: Vec<T>, table: Arc<Vec<T>>) -> Vec<Weight<T>> {
        let (copies, mut layers) = (scales.len() / blocks.len().max(1), Vec::<Weight<T>>::new());
        let mut blocks = Vec::from_iter(blocks.into_iter().zip(scales.chunks(copies.max(1))));
        blocks.sort_by_key(|pair| pair.0);
        for same in blocks.chunk_by(|a, b| a.0 == b.0) {
            let free = layers.iter().position(|layer| layer.range().end <= same[0].0.start).unwrap_or(layers.len());
            layers.resize_with(layers.len().max(free + 1), || Weight {
                copies,
                table: table.clone(),
                blocks: vec![],
                scales: vec![],
                index: vec![],
                shift: 0,
            });
            layers[free].blocks.push(same[0].0);
            layers[free].scales.extend((0..copies).map(|card| same.iter().map(|pair| pair.1[card]).sum::<T>()));
        }
        for layer in &mut layers {
            layer.shift = (layer.range().len() / layer.blocks.len()).ilog2();
            layer.index =
                layer.range().step_by(1 << layer.shift).map(|i| layer.blocks.partition_point(|x| x.end <= i)).collect();
        }
        layers
    }

    fn range(&self) -> Range<usize> {
        self.blocks[0].start..self.blocks[self.blocks.len() - 1].end
    }

    pub fn scales(&self, block: usize) -> &[T] {
        &self.scales[block * self.copies..][..self.copies]
    }

    /// The numbers of the blocks that meet a range, and their parts in it, counted from its start.
    #[inline(always)]
    pub fn within(&self, Range { start, end }: Range<usize>) -> impl Iterator<Item = (usize, Block)> {
        let first =
            self.index.get(start.saturating_sub(self.blocks[0].start) >> self.shift).map_or(self.blocks.len(), |&i| i);
        let meet = (first..)
            .zip(&self.blocks[first..])
            .skip_while(move |x| x.1.end <= start)
            .take_while(move |x| x.1.start < end);
        meet.map(move |(b, x)| {
            (
                b,
                Block {
                    start: x.start.max(start) - start,
                    end: x.end.min(end) - start,
                    at: x.at + start.saturating_sub(x.start),
                },
            )
        })
    }
}

/// A sum or copy: out gains the product of the factors and, if there is one, of a source that is put off too.
#[derive(Clone)]
struct Term<'a> {
    dims: Vec<usize>,
    out: View<'a>,
    source: Option<View<'a>>,
    factors: Vec<View<'a>>,
    scale: Option<&'a Json>,
}

/// What a weight on a term's output gives: a number, or blocks on its source.
struct Pulled<T> {
    total: T,
    blocks: Vec<Block>,
    scales: Vec<T>,
    table: Vec<T>,
}

impl View<'_> {
    fn each_level(&mut self, change: &impl Fn(&mut View)) {
        change(self);
        self.list.iter_mut().for_each(|(list, _)| list.each_level(change));
    }

    fn is_plain(&self) -> bool {
        self.list.is_none() && self.strides[0] == 0
    }

    /// Whether its own dims name a run of entries, each once.
    pub fn is_dense(&self, dims: &[usize]) -> bool {
        let (own, reach, each) = (self.own_dims(dims), self.reach(dims, 1), self.buffer.each);
        let forward = self.strides.iter().all(|&s| s >= 0) && (self.is_plain() || !each);
        forward && self.is_one_to_one(&own) && reach[0].len() == own[each as usize..].iter().product()
    }

    /// At most so many ranges that hold all entries which it names.
    pub fn reach(&self, dims: &[usize], most: usize) -> Vec<Range<usize>> {
        if self.list.is_some() || dims.contains(&0) {
            return vec![0..self.buffer.n];
        }
        let mut steps =
            Vec::from_iter(self.strides.iter().copied().zip(self.own_dims(dims)).filter(|step| step.0 != 0));
        steps.sort_by_key(|step| step.0.abs());
        let mut starts = vec![self.offset];
        while let Some((s, n)) = steps.pop_if(|step| step.1 * starts.len() <= most) {
            starts = starts.iter().flat_map(|x| (0..n as i64).map(move |i| x + s * i)).collect();
        }
        let [low, high] =
            [i64::min, i64::max].map(|side| steps.iter().map(|&(s, n)| side(s, 0) * (n as i64 - 1)).sum::<i64>());
        let inside = starts.iter().all(|x| x + low >= 0 && x + high < self.buffer.n as i64);
        ensure!(inside, "a view leaves {}", self.buffer.name);
        starts.iter().map(|x| (x + low) as usize..(x + high) as usize + 1).collect()
    }
}

pub fn meet(a: &Range<usize>, b: &Range<usize>) -> bool {
    a.start < b.end && b.start < a.end
}

impl<'a> Term<'a> {
    /// The source is the largest input, if it is wanted and dwarfs the others.
    fn new(memory: &'a Memory, line: &'a Line, wanted: impl Fn(&str) -> bool) -> Term<'a> {
        let json = &line.json;
        let view = |x| memory.view(x, json["dims"].list().len(), "field");
        let inputs = if line.op == "sum" { json["in"].list() } else { std::slice::from_ref(&json["in"]) };
        let (out, mut factors) = (view(&json["out"]), Vec::from_iter(inputs.iter().map(view)));
        let dims = memory.dims(json, &Vec::from_iter(once(&out).chain(&factors)));
        factors.sort_by_key(|x| x.buffer.copies * x.buffer.n);
        let small = factors
            .iter()
            .rev()
            .skip(1)
            .all(|x| 8 * x.own_dims(&dims).iter().product::<usize>() <= dims.iter().product());
        let source = factors.pop_if(|x| small && out.is_plain() && x.is_dense(&dims) && wanted(x.buffer.name));
        Term { dims, out, source, factors, scale: json.get("scale") }
    }

    fn change(&mut self, change: impl Fn(&mut View)) {
        once(&mut self.out).chain(&mut self.source).chain(&mut self.factors).for_each(|view| view.each_level(&change));
    }

    /// Whether these dims make runs along which nothing moves but the output, and the source with it.
    fn slides(&self, inner: &[usize]) -> bool {
        let steps = |size, d: usize| {
            once(&self.out).chain(&self.source).all(|x| x.strides[d] == size)
                && !self.factors.iter().any(|x| x.depends_on(d))
        };
        inner.iter().try_fold(1, |size, &d| steps(size, d).then(|| size * self.dims[d] as i64)).is_some()
    }

    /// Cuts it into parts, each with the dims that make up a tile. Tiles that are alike share most of their work.
    fn parts(mut self) -> Vec<(Term<'a>, Vec<usize>)> {
        let listed =
            |d| once(&self.out).chain(&self.factors).any(|x| x.list.as_ref().is_some_and(|list| list.0.depends_on(d)));
        let carded = |d| self.source.is_some() && self.factors.iter().any(|x| x.depends_on(0) && x.depends_on(d));
        let mut order = Vec::from_iter((1..self.dims.len()).filter(|&d| self.dims[d] > 1 && !listed(d) && !carded(d)));
        order.sort_by_key(|&d| self.out.strides[d].abs());
        let (mut size, mut span, mut width, mut outer) = (1, 1, 1, self.dims.clone());
        let mut best = (4 * outer.iter().product::<usize>(), 0, 0);
        for (count, &d) in (1..).zip(&order) {
            let (n, step, own) = (self.dims[d], self.out.strides[d], self.source.as_ref().map_or(0, |x| x.strides[d]));
            let m =
                if n * size <= ROOM || self.slides(&order[..count]) { n } else { 1 << (ROOM / size).max(1).ilog2() };
            if m == 1 || !(0..=2 * span).contains(&step) || own != 0 && own != width {
                break;
            }
            (size, span, width, outer[d]) =
                (size * m, span + step * (m as i64 - 1), width + own * (m as i64 - 1), n.div_ceil(m));
            let inner = Vec::from_iter(self.factors.iter().filter(|x| order[..count].iter().any(|&d| x.depends_on(d))));
            let kinds = |of: &[&View]| {
                (0..outer.len()).filter(|&d| of.iter().any(|x| x.depends_on(d))).map(|d| outer[d]).product::<usize>()
            };
            let (tiles, products) =
                (outer.iter().product::<usize>(), (1..=inner.len()).map(|k| kinds(&inner[..k])).sum::<usize>());
            best = best.min((
                4 * tiles + tiles.min(8 * kinds(&inner)) * (size.min(ROOM) + 64) + products * size,
                count,
                m,
            ));
            if m < n {
                break;
            }
        }
        let (_, count, m) = best;
        order.truncate(count);
        let Some(d) = order.pop_if(|d| m < self.dims[*d]) else { return vec![(self, order)] };
        let (mut rest, n) = (self.clone(), self.dims[d]);
        rest.change(|view| view.offset += view.strides[d] * (n - n % m) as i64);
        self.change(|view| view.strides.push(view.strides[d] * m as i64));
        self.dims.push(n / m);
        (self.dims[d], rest.dims[d]) = (m, n % m);
        order.push(d);
        vec![(self, order.clone()), (rest, order)]
    }

    fn pull<T: Field>(&self, inner: &[usize], weight: &Weight<T>) -> Vec<Pulled<T>> {
        let (within, others): (Vec<_>, Vec<_>) =
            self.factors.iter().partition(|x| inner.iter().any(|&d| x.depends_on(d)));
        // Cards go side by side if their tiles lie alike.
        let apart = self.out.strides[0] != 0
            || self.out.list.iter().map(|x| &*x.0).chain(within.clone()).any(|x| x.depends_on(0));
        let lanes = if apart { 1 } else { self.dims[0] };
        let (own, common): (Vec<_>, Vec<_>) = others.into_iter().partition(|x| !apart && x.depends_on(0));
        let outer = Vec::from_iter(
            (0..self.dims.len()).map(|d| if inner.contains(&d) { self.dims[d].min(1) } else { self.dims[d] }),
        );
        let tiling = Tiling::new(&[&[outer[0] / lanes], &outer[1..]].concat(), &[&self.out], 1024);
        let (own, common) =
            (products(&tiling, own, T::ONE), products(&tiling, common, self.scale.map_or(T::ONE, Json::element)));
        let walkers =
            Vec::from_iter(once(&self.out).chain(&self.source).chain(within.clone()).map(|x| tiling.walker(x)));
        let patterns = Vec::from_iter(within.iter().map(|x| x.pattern(&self.dims, inner)));
        let slides = self.slides(inner);
        let to = self.out.pattern(&self.dims, if slides { &[] } else { inner });
        let from = self.source.as_ref().filter(|_| !slides).map_or(vec![0; to.len()], |x| x.pattern(&self.dims, inner));
        let [span, width] = [&to, &from].map(|pattern| pattern.last().map_or(0, |&x| x as usize + 1));
        let span = if slides { inner.iter().map(|&d| self.dims[d]).product() } else { span };
        let below = Vec::from_iter(once(T::ZERO).chain(weight.table.iter().filter(|_| slides && span > 1).scan(
            T::ZERO,
            |x, &y| {
                *x = *x + y;
                Some(*x)
            },
        )));
        let straight = to.iter().copied().eq(0..to.len() as i64);
        let (copies, across) = self.source.as_ref().map_or((0, 0), |x| (x.buffer.copies, x.strides[0] as usize));

        tiling.batches(|tiles| {
            let mut pulled = Pulled {
                total: T::ZERO,
                blocks: vec![],
                scales: vec![],
                table: if slides { vec![] } else { vec![T::ONE] },
            };
            let nothing = Block { start: 0, end: 0, at: 0 };
            let mut known =
                vec![(0, nothing, nothing, T::ZERO); if slides { 0 } else { 2048.min(4 * tiles.len() * tiles[0].len) }];
            // The products of the first factors, which change less often.
            let (room, mut levels) = (known.len(), Vec::<Vec<T>>::new());
            let (mut kinds, mut kind, mut key, mut values) = (HashMap::new(), 0, vec![], None);
            for tile in &tiles {
                let card = tile.start[0];
                let on = |lane| own(&Tile { start: [&[card + lane], &tile.start[1..]].concat(), len: tile.len });
                let (own, common) = (Vec::from_iter((0..lanes).map(on)), common(tile));
                let entries = Vec::from_iter(walkers.iter().map(|walker| walker.entries(tile)));
                if apart && inner.is_empty() {
                    // Neighbours often lie in one block.
                    let find = |&i: &usize| {
                        weight.within(i..i + 1).next().map_or((0, T::ZERO), |(b, x)| (b, weight.table[x.at]))
                    };
                    let ((blocks, values), mut at): ((Vec<_>, Vec<_>), _) = (entries[0].iter().map(find).unzip(), 0);
                    for same in blocks.chunk_by(|a, b| a == b) {
                        let sum = T::dot(&common[at..at + same.len()], &values[at..]);
                        (pulled.total, at) =
                            (pulled.total + sum * weight.scales(same[0])[card % weight.copies], at + same.len());
                    }
                    continue;
                }
                let starts = &entries[entries.len() - within.len()..];
                for (i, &first) in entries[0].iter().enumerate() {
                    ensure!(
                        first < self.out.buffer.n && first + span <= self.out.buffer.n,
                        "a view leaves {}",
                        self.out.buffer.name
                    );
                    let new =
                        || within.iter().zip(starts).map(|(x, starts)| (card % x.buffer.copies, starts[i] as i64));
                    if !new().eq(key.iter().copied()) {
                        levels.truncate(new().zip(&key).take_while(|(a, b)| a == *b).count());
                        (key, values, kind) = (new().collect(), None, kinds.len());
                        kind = *kinds.entry(key.clone()).or_insert(kind);
                    }
                    for (b, block) in weight.within(first..first + span) {
                        let (mut shape, mut factor) = (Block { start: 0, end: 1, at: 0 }, weight.table[block.at]);
                        if slides && copies > 0 {
                            (shape, factor) = (block, T::ONE);
                        } else if slides && span > 1 {
                            factor = below[block.at + block.end - block.start] - below[block.at];
                        } else if !slides {
                            let slot = (977 * kind + 331 * block.start + block.at) % 2048;
                            let known = &mut known[if slot < room { slot } else { slot % room }];
                            if (known.0, known.1) != (kind, block) {
                                // The products of the factors within the tile, added up by the output's entry if nothing tells them apart.
                                let values = values.get_or_insert_with(|| {
                                    for (k, &(card, start)) in key.iter().enumerate().skip(levels.len()) {
                                        let run = within[k].buffer.on(card);
                                        let read = patterns[k].iter().map(|j| T::from(run.get((start + j) as usize)));
                                        levels.push(if k == 0 {
                                            read.collect()
                                        } else {
                                            read.zip(&levels[k - 1]).map(|(x, &y)| x * y).collect()
                                        });
                                    }
                                    let values = levels.pop().unwrap_or_else(|| vec![T::ONE; to.len()]);
                                    if width > 1 || straight {
                                        return values;
                                    }
                                    let mut sums = vec![T::ZERO; span];
                                    values.iter().zip(&to).for_each(|(&x, &j)| sums[j as usize] = sums[j as usize] + x);
                                    sums
                                });
                                factor = if width == 1 {
                                    T::dot(&values[block.start..block.end], &weight.table[block.at..])
                                } else {
                                    T::ONE
                                };
                                if width > 1 {
                                    let mut sums = vec![T::ZERO; width];
                                    shape = Block { start: width, end: 0, at: pulled.table.len() };
                                    for j in
                                        (0..to.len()).filter(|&j| (block.start..block.end).contains(&(to[j] as usize)))
                                    {
                                        let i = from[j] as usize;
                                        sums[i] =
                                            sums[i] + values[j] * weight.table[block.at + to[j] as usize - block.start];
                                        (shape.start, shape.end) = (shape.start.min(i), shape.end.max(i + 1));
                                    }
                                    pulled.table.extend(sums.get(shape.start..shape.end).unwrap_or_default());
                                }
                                *known = (kind, block, shape, factor);
                            }
                            (shape, factor) = (known.2, known.3);
                        }
                        let (factor, scales, mut own_here) = (factor * common[i], weight.scales(b), [T::ZERO; 8]);
                        own_here.iter_mut().zip(&own).for_each(|(x, own)| *x = own[i]);
                        let all = || match scales {
                            _ if apart => factor * scales[card % scales.len()],
                            &[scale] => factor * scale * own_here.into_iter().sum(),
                            _ => factor * T::dot(&own_here, scales),
                        };
                        match copies {
                            0 => pulled.total = pulled.total + all(),
                            _ if shape.start >= shape.end => continue,
                            1 if across == 0 => pulled.scales.push(all()),
                            _ => pulled
                                .scales
                                .extend((0..lanes).map(|card| factor * own_here[card] * scales[card % scales.len()])),
                        }
                        for first in (0..if across > 0 { lanes } else { copies.min(1) })
                            .map(|card| entries[1][i] + across * card)
                        {
                            pulled.blocks.push(Block { start: first + shape.start, end: first + shape.end, ..shape });
                        }
                    }
                }
            }
            pulled
        })
    }
}

fn target(line: &Line) -> &'static str {
    line.json.get("out").map_or("", |out| out.get_or_self("b").text())
}

/// The names that a line surely only reads, and those that it may write.
pub fn names(line: &Line) -> [Vec<&'static str>; 2] {
    let read = match line.op {
        "sum" | "copy" | "index" | "spread" | "check" | "unpack" | "coins" | "feed" | "latetape" => "in prime",
        "handover" => "outs phi",
        "eq" | "bitweights" | "powers" | "transpose" | "spell" => "r bits w x pos matrix zeta in prime",
        "sumcheck" | "lanes" | "bitfold" => "summands masks tables lambda cardw roots prime values at pads",
        "lift" => "in w",
        "weighindex" => "z matrix",
        "bitend" => "masks out",
        "bitweigh" => "tree roots",
        "unroll" | "weigh" | "clear" | "at" => "in w r y summands prime",
        "reveal" => "values k",
        "tapes" => "in card high low tables",
        "power" | "tobits" => "in base logs",
        _ => "",
    };
    let mut names = [vec![], vec![]];
    for (key, json) in line.json.members() {
        let first = names[0].len();
        json.strings(&mut |name| names[(*key != "out" && !read.split(' ').any(|x| x == *key)) as usize].push(name));
        if *key == "out" {
            let own = first + names[0][first..].iter().position(|&x| x == target(line)).unwrap();
            let own = names[0].remove(own);
            names[1].push(own);
        }
    }
    names
}

/// What must stay as it is until a line's output is weighed.
pub fn inputs<'a>(memory: &Memory, line: &'a Line) -> &'a [usize] {
    let matrix = || memory.buffers.numbering().get(line.json["matrix"].text()).map_or(&[][..], std::slice::from_ref);
    if line.op == "transpose" { matrix() } else { &line.uses[0] }
}

/// Where a line writes, and whether that is everywhere.
fn footprint(memory: &Memory, line: &Line, most: usize) -> (Vec<Range<usize>>, bool) {
    let run = |n: usize| {
        (
            View { strides: vec![line.json["out"].or("c", 0), 1], ..memory.spot(&line.json["out"], "field") },
            vec![memory.cards, n],
        )
    };
    let (out, dims) = match line.op {
        "zero" => return (vec![], true),
        "powers" => run(line.json["len"].size()),
        "eq" => run(line.json["n"].size()),
        "transpose" => run(line.json["places"].list().iter().map(Json::size).sum::<usize>() / memory.cards),
        _ => Some(Term::new(memory, line, |_| false)).map(|term| (term.out, term.dims)).unwrap(),
    };
    (out.reach(&dims, most), out.is_dense(&dims) && out.reach(&dims, 1) == [0..out.buffer.n])
}

struct Choice<'a> {
    memory: &'a Memory,
    lines: &'a [Line],
    /// By the buffers' numbers. Only large ones have uses.
    uses: Vec<Vec<usize>>,
    last_write: Vec<Option<usize>>,
    least: usize,
    /// 0 is open, 1 no and 2 yes.
    chosen: Vec<AtomicU8>,
}

/// A union of ranges, by their starts.
#[derive(Default)]
struct Spans(std::collections::BTreeMap<usize, usize>);

impl Spans {
    fn meets(&self, x: &Range<usize>) -> bool {
        self.0.range(..x.end).next_back().is_some_and(|(&start, &end)| meet(x, &(start..end)))
    }

    fn add(&mut self, Range { mut start, mut end }: Range<usize>) {
        while let Some((&first, &last)) = self.0.range(..=end).next_back().filter(|x| *x.1 >= start) {
            self.0.remove(&first);
            (start, end) = (start.min(first), end.max(last));
        }
        self.0.insert(start, end);
    }
}

impl Choice<'_> {
    fn is_lazy(&self, name: &'static str) -> bool {
        let Some(&i) = self.memory.buffers.numbering().get(name) else { return false };
        if self.chosen[i].fetch_max(1, Relaxed) == 0 && !self.uses[i].is_empty() && self.may_be_lazy(name, i) {
            self.chosen[i].store(2, Relaxed);
        }
        self.chosen[i].load(Relaxed) == 2
    }

    fn is_special(&self, i: usize) -> bool {
        self.uses[i].iter().filter_map(|&i| self.lines.get(i)).any(|x| ["powers", "transpose"].contains(&x.op))
    }

    fn may_be_lazy(&self, name: &'static str, number: usize) -> bool {
        let (memory, lines, special) = (self.memory, self.lines, self.is_special(number));
        let (mut defined, mut written, mut field) = (false, <[Spans; 2]>::default(), None); // all, and all but by transposes
        let users = || self.uses[number].iter().filter_map(|&i| lines.get(i));
        let weighed = users().all(|x| x.op == "sumcheck" || x.op == "at" || target(x) == name);
        if special && memory.buffers[name].copies * memory.buffers[name].n < 16 * self.least {
            return false;
        }
        self.uses[number].chunk_by(|a, b| a == b).all(|same| {
            let Some(line) = lines.get(same[0]) else { return false };
            let json = &line.json;
            match line.op {
                op if op != "zero" && *field.get_or_insert(json.get("prime")) != json.get("prime") => false,
                "sumcheck" | "at" => {
                    let dims = |x: &Json| {
                        Vec::from_iter(once(memory.cards).chain(x["dims"].list().iter().map(|dim| dim["n"].size())))
                    };
                    let views = json["summands"]
                        .list()
                        .iter()
                        .flat_map(|x| x["in"].list().iter().map(move |view| (view, dims(x))));
                    let fits = |(x, dims): &(&Json, Vec<_>)| {
                        !x.or("secret", false)
                            && (!special || x.or("c", 0) == 0 && memory.view(x, dims.len() - 1, "field").is_dense(dims))
                    };
                    defined && views.filter(|x| x.0["b"].text() == name).filter(fits).count() == same.len()
                }
                "sum" | "copy" if !special && target(line) != name => defined,
                _ if same.len() > 1 => false,
                "zero" | "sum" | "copy" | "powers" | "transpose" | "eq" if target(line) == name => {
                    let ((reach, whole), adds) = (footprint(memory, line, 64), json.or("add", false));
                    if whole && !adds {
                        (defined, written) = (true, Default::default());
                    }
                    let free = adds || reach.iter().all(|a| !written[0].meets(a));
                    for spans in &mut written[..1 + (line.op != "transpose") as usize] {
                        reach.iter().filter(|x| !x.is_empty()).for_each(|x| spans.add(x.clone()));
                    }
                    let fits = match line.op {
                        "copy" => {
                            Some(Term::new(memory, line, |_| false)).is_some_and(|x| x.out.is_one_to_one(&x.dims))
                        }
                        "powers" => {
                            let spots =
                                ["out", "w", "x", "pos"].map(|key| json.get(key).map(|x| memory.spot(x, "field list")));
                            let each = memory.buffers[name].copies == memory.cards || !json.or("woven", false);
                            each && (1..=json.or("n", usize::MAX)).contains(&json["len"].size())
                                && spots[0].iter().all(View::is_plain)
                                && !spots[1..].iter().flatten().any(|x| x.depends_on(0))
                        }
                        "transpose" => memory.buffers[name].copies == memory.cards,
                        "eq" => {
                            let [out, r] = ["out", "r"].map(|key| memory.spot(&json[key], "field"));
                            !special && out.is_plain() && !r.depends_on(0) && json["n"].size() > 0
                        }
                        // What shrinks its inputs had better run at once.
                        "sum" if !weighed && !special => Some(Term::new(memory, line, |_| false)).is_some_and(|x| {
                            let size = |view: &View| view.own_dims(&x.dims).iter().product::<usize>();
                            x.factors.iter().all(|factor| size(factor) <= 2 * size(&x.out))
                        }),
                        _ => true,
                    };
                    defined
                        && free
                        && fits
                        && inputs(memory, line).iter().all(|&x| self.last_write[x].is_none_or(|i| i < same[0]))
                }
                "sum" | "copy" if self.is_lazy(target(line)) => {
                    defined && Term::new(memory, line, |x| x == name).source.is_some()
                }
                // It may have a look at what only transposes have written.
                "sum" | "copy" if json.get("prime").is_none() => {
                    let seen = looks(memory, line, name);
                    defined && seen.iter().all(|a| !written[1].meets(a))
                }
                _ => false,
            }
        })
    }
}

fn looks(memory: &Memory, line: &Line, name: &str) -> Vec<Range<usize>> {
    let term = Term::new(memory, line, |_| false);
    term.factors.iter().filter(|x| x.buffer.name == name).flat_map(|x| x.reach(&term.dims, 64)).collect()
}

/// What other lines read of such operands.
pub type Looks = Map<&'static str, Vec<Range<usize>>>;

/// Marks the lines that write such operands, from so many entries on.
pub fn put_off(memory: &mut Memory, lines: &mut [Line], client: &[Line], least: usize) -> Looks {
    let n = memory.buffers.numbering().len();
    let (chosen, mut settled) = ((0..n).map(|_| 0.into()).collect(), vec![false; n]);
    let mut choice = Choice { memory, lines, least, uses: vec![vec![]; n], last_write: vec![None; n], chosen };
    let large =
        Vec::from_iter((0..n).map(|i| memory.buffers.at(i)).map(|x| x.kind == "field" && x.copies * x.n >= least));
    for (i, [read, written]) in lines.iter().chain(client).map(|line| &line.uses).enumerate() {
        written.iter().for_each(|&x| settled[x] = choice.last_write[x].replace(i).is_none());
        read.iter().chain(written).filter(|&&x| large[x]).for_each(|&x| choice.uses[x].push(i));
    }
    // Those whose answer needs no open one can be asked side by side.
    let special = parallel(n, 1024, |i| Vec::from_iter(i.map(|i| choice.is_special(i)))).concat();
    let alone = |i: usize| {
        choice.uses[i].iter().filter_map(|&j| lines.get(j)).all(|x| x.uses[1].iter().all(|&x| x == i || !special[x]))
    };
    let written = |i: &usize| choice.last_write[*i].is_some();
    let ask = |i: usize| _ = choice.is_lazy(memory.buffers.at(i).name);
    parallel(n, 256, |i| i.filter(|&i| !special[i]).filter(written).for_each(ask));
    parallel(n, 256, |i| i.filter(|&i| special[i] && alone(i)).for_each(ask));
    (0..n).filter(|&i| special[i]).for_each(ask);
    let lazy =
        parallel(lines.len(), 1024, |i| Vec::from_iter(lines[i].iter().map(|x| choice.is_lazy(target(x))))).concat();
    let mut seen = Looks::default();
    for (line, _) in lines.iter().zip(&lazy).filter(|(line, lazy)| !**lazy && ["sum", "copy"].contains(&line.op)) {
        for &i in line.uses[0].iter().filter(|&&i| special[i] && choice.chosen[i].load(Relaxed) == 2) {
            seen.entry(memory.buffers.at(i).name).or_default().extend(looks(memory, line, memory.buffers.at(i).name));
        }
    }
    let chosen = choice.chosen;
    for ranges in seen.values_mut() {
        ranges.sort_by_key(|x| x.start);
        ranges.dedup_by(|next, last| (next.start <= last.end).then(|| last.end = last.end.max(next.end)).is_some());
    }
    lines.iter_mut().zip(lazy).for_each(|(line, lazy)| line.put_off = lazy);
    seen.keys().for_each(|name| unsafe { memory.buffers.get_mut(name) }.unwrap().sparse = true);
    (0..n)
        .for_each(|i| unsafe { memory.buffers.at_mut(i) }.unwrap().settled = settled[i] && chosen[i].load(Relaxed) < 2);
    seen
}

pub struct Late {
    pub line: &'static Line,
    pub reach: Vec<Range<usize>>,
    /// What a transpose keeps of zeta.
    pub t: Vec<Vec<F>>,
    /// A sum's inputs, and whether all their entries within reach have values.
    pub inputs: Vec<&'static str>,
    pub clean: Vec<bool>,
    /// Whether it or a line behind it writes through a list, how long the chain is, and how many products it stands for.
    pub scatters: bool,
    pub depth: usize,
    pub spread: usize,
}

impl Machine {
    pub fn put_off<T: Field>(&mut self, line: &'static Line) {
        line.json.only(match line.op {
            "zero" => "out",
            "sum" => "dims out in scale add sparse prime",
            "copy" => "dims out in",
            "eq" => "out n r prime",
            "powers" => "out len t w add x pos n share woven",
            _ => "matrix zeta places block out constant",
        });
        let ((mut reach, whole), mut t) = (footprint(&self.memory, line, 1), vec![]);
        let (mut inputs, mut clean, mut scatters, anew) = (vec![], vec![], false, whole && !line.json.or("add", false));
        if self.memory.buffers[target(line)].laid.get().is_some() && !anew {
            return match line.op {
                "powers" => self.compute(line),
                "eq" => self.memory.eq::<T>(&line.json),
                "transpose" => self.transpose(&line.json),
                _ => self.sum::<T>(line),
            };
        }
        match line.op {
            "transpose" => t = self.untangle(&line.json),
            "powers" => _ = self.points(&line.json),
            "eq" => _ = self.point::<T>(&line.json),
            // Checked now, since weighing may pass over the line.
            "sum" | "copy" => {
                let (dims, out, views) = self.views(line);
                line.json.get("scale").map(Json::element::<T>);
                if dims.contains(&0) {
                    reach.clear();
                } else {
                    clean = self.check_inputs::<T>(&dims, &views, |name| self.is_late(name));
                    (inputs, scatters) = (views.iter().map(|x| x.buffer.name).collect(), out.list.is_some());
                }
                if scatters {
                    reach = vec![out.bounds(&dims, false).0];
                }
            }
            _ => {}
        }
        let mut late = Vec::from_iter(inputs.iter().map(|x| &self.memory.buffers[x]).filter(|x| self.is_late(x.name)));
        late.sort_by_key(|x| std::cmp::Reverse(x.copies * x.n));
        let (mut depth, mut spread) = (1, (line.op != "zero") as usize);
        for (k, x) in late.iter().enumerate() {
            let terms = &self.terms[x.name];
            let (below, all) =
                (terms.iter().map(|x| x.depth).fold(0, usize::max), terms.iter().map(|x| x.spread).sum::<usize>());
            if (x.copies * x.n) >> 26 == 0 && (below > 8 || all > 4096 || k > 0 && (all * spread > 16 || below > 2)) {
                self.lay::<T>(x);
            } else if self.is_late(x.name) {
                (depth, spread, scatters) =
                    (depth.max(below + 1), spread * all.max(1), scatters || self.scatters(x.name));
            }
        }
        if whole || line.op == "transpose" {
            // SAFETY: this line writes the buffer, so it runs apart from all others that use it.
            unsafe { self.memory.buffers[target(line)].clear() };
        }
        if !self.terms.contains_key(target(line)) {
            unsafe { self.terms.insert(target(line), vec![]) };
        }
        let terms = unsafe { self.terms.get_mut(target(line)) }.unwrap();
        terms.retain(|_| !whole || line.json.or("add", false));
        terms.push(Late { line, reach, t, inputs, clean, scatters, depth, spread });
    }

    /// Lays out what lines that aren't put off read of such an operand.
    pub fn show(&self, line: &Line) {
        line.json["in"].strings(&mut |name| {
            let Some(ranges) = self.looks.get(name).filter(|_| !self.memory.buffers[name].is_held()) else { return };
            self.memory.buffers[name].zero_sparsely();
            self.terms[name].iter().filter(|x| x.line.op == "transpose").for_each(|x| {
                let _s = crate::bill::enter(x.line.number);
                self.lay_out(&x.line.json, &x.t, ranges)
            });
        });
    }

    /// The pairs (w, x) of a line of powers.
    pub fn points(&self, line: &Json) -> Vec<(F, F)> {
        let read = |kind, spot| self.memory.shared_of(kind, spot, line["t"].size()).read().into_iter();
        let w = read("field", &line["w"]);
        match (line.get("x"), line.get("pos")) {
            (Some(x), None) => w.zip(read("field", x)).collect(),
            (None, Some(pos)) => w.zip(read("list", pos).map(|i| F::point(i.0 as usize, line["n"].size()))).collect(),
            _ => reject!("either x or pos is needed"),
        }
    }

    fn weigh_powers<T: Field>(&self, late: &Late, weight: &Weight<T>) -> T {
        let (points, blocks) = (self.points(&late.line.json), Vec::from_iter(weight.within(late.reach[0].clone())));
        // Each block's distance from the one before, and its run of the table, by their numbers among those that occur.
        let mut kinds = [HashMap::new(), HashMap::new()];
        let mut number = |k: usize, key| *{
            let n = kinds[k].len();
            kinds[k].entry(key).or_insert(n)
        };
        let before = once(0).chain(blocks.iter().map(|x| x.1.start));
        let blocks = Vec::from_iter(
            blocks
                .iter()
                .zip(before)
                .map(|((b, x), y)| (*b, number(0, y.min(0)..x.start - y), number(1, x.at..x.at + x.end - x.start))),
        );
        let [gaps, runs] = kinds.map(|kinds| {
            let mut kinds = Vec::from_iter(kinds);
            kinds.sort_by_key(|x| x.1);
            kinds
        });
        let share = |q: Range<usize>| {
            let (w, x) = (T::from(points[q.start].0), T::from(points[q.start].1));
            let (across, x) =
                if late.line.json.or("woven", false) { (x, x.pow(self.memory.cards as u128)) } else { (T::ONE, x) };
            let powers = |first, x, n| Vec::from_iter(successors(Some(first), |&y| Some(y * x)).take(n));
            let (own, along) = (
                powers(w, across, weight.copies),
                powers(T::ONE, x, runs.iter().map(|x| x.0.len()).fold(0, usize::max)),
            );
            let gaps = Vec::from_iter(gaps.iter().map(|gap| x.pow(gap.0.end as u128)));
            let runs = Vec::from_iter(runs.iter().map(|run| T::dot(&along, &weight.table[run.0.clone()])));
            blocks
                .iter()
                .rfold(T::ZERO, |sum, &(b, gap, run)| (sum + runs[run] * T::dot(&own, weight.scales(b))) * gaps[gap])
        };
        parallel(points.len(), 1, share).into_iter().sum()
    }

    /// The sum of an operand's entries under the total of some weights, which comes in small blocks and in large ones.
    fn weigh<T: Field>(&self, name: &str, fine: &[Weight<T>], coarse: &[Weight<T>]) -> T {
        let share = |i: Range<usize>| self.weigh_term(&self.terms[name][i.start], fine, coarse);
        parallel(self.terms[name].len(), 1, share).into_iter().sum()
    }

    pub fn weigh_term<T: Field>(&self, late: &Late, fine: &[Weight<T>], coarse: &[Weight<T>]) -> T {
        {
            let _s = crate::bill::enter(late.line.number);
            let [fine, coarse] =
                [fine, coarse].map(|x| x.iter().filter(|x| late.reach.iter().any(|y| meet(y, &x.range()))));
            match late.line.op {
                "zero" => return T::ZERO,
                "powers" => {
                    return if late.reach[0].len() < ROOM * ROOM * 4 { fine } else { coarse }
                        .map(|x| self.weigh_powers(late, x))
                        .sum();
                }
                "transpose" => return coarse.map(|x| self.weigh_transpose(&late.line.json, &late.t, x).into()).sum(),
                _ => {}
            }
            let large = |name: &str| self.memory.buffers.get(name).is_some_and(|x| x.copies * x.n >> 18 > 0);
            let term =
                Term::new(&self.memory, late.line, |name| self.is_late(name) && large(name) && !self.has_eq(name));
            term.factors.iter().filter(|x| self.is_late(x.buffer.name)).for_each(|x| self.lay::<T>(x.buffer));
            let parts = term.parts();
            let pull =
                |weight: &Weight<T>| Vec::from_iter(parts.iter().flat_map(|(term, inner)| term.pull(inner, weight)));
            let Some(source) = &parts[0].0.source else { return fine.flat_map(pull).map(|part| part.total).sum() };
            let slides = parts[0].0.slides(&parts[0].1);
            let layers = |weight: &Weight<T>| {
                let (mut blocks, mut scales, mut table) = (vec![], vec![], vec![]);
                for part in pull(weight) {
                    blocks.extend(part.blocks.iter().map(|x| Block { at: x.at + table.len(), ..*x }));
                    scales.extend(part.scales);
                    table.extend(part.table);
                }
                Weight::layers(blocks, scales, if slides { weight.table.clone() } else { table.into() })
            };
            let (fine, coarse) =
                (Vec::from_iter(fine.flat_map(layers)), Vec::from_iter(coarse.filter(|_| slides).flat_map(layers)));
            self.weigh(source.buffer.name, &fine, if slides { &coarse } else { &fine })
        }
    }
}
