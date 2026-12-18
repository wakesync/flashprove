// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The compiler runs a program's lines over cell numbers (MACHINE.md, sections 17 and 18).
//! A program without a tape compiles too, for a bill: what isn't polynomial is left out, and its checks are the outputs.
//! Beside a run of the verifier, what isn't polynomial becomes inputs, and the outputs can be compared.

mod arrays;
mod blocks;
mod cells;
mod products;
pub mod routines;
mod waiting;

use crate::field::{F, Field, bits_for};
use crate::flow::tasks;
use crate::hash::{Strings, Tag, hash, hex, number};
use crate::json::Json;
use crate::memory::Memory;
use crate::parallel::{parallel, run_tasks};
use crate::sumcheck::{Operand, only_operand, outline, rounds};
use crate::transcript::{Transcript, random};
use crate::{Line, Place, move_to, read_file};
use arrays::Arrays;
pub use blocks::Shape;
use blocks::Tape;
use cells::{Cell, Cells, made};
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::mem::take;
use std::sync::mpsc::channel;
use std::sync::{Mutex, OnceLock};
use std::thread::JoinHandle;

impl From<F> for Cell {
    fn from(x: F) -> Cell {
        Cell::constant(x)
    }
}

impl From<Cell> for F {
    fn from(_: Cell) -> F {
        unreachable!()
    }
}

impl Field for Cell {
    const ZERO: Cell = Cell::ZERO;
    const ONE: Cell = Cell::ONE;

    fn prime() -> u128 {
        F::prime()
    }

    fn decode(_: &[u8]) -> Cell {
        unreachable!()
    }

    fn coin(_: &[u8]) -> Cell {
        unreachable!()
    }

    fn from_halves(_: u128, _: u128) -> Cell {
        unreachable!()
    }

    fn times(self) -> impl Fn(Cell) -> Cell + Copy + Send + Sync {
        move |x| self * x
    }

    fn dot(a: &[Cell], b: &[impl Copy + Into<Cell>]) -> Cell {
        Cell::dot(a.iter().zip(b).map(|(&a, &b)| [a, b.into()]))
    }

    /// A toss's first coin follows its inverse.
    fn over(coins: &[Cell]) -> Cell {
        coins.iter().map(|x| Cell(x.0 - 1)).product()
    }
}

/// The numbers with which x begins.
pub fn first_inputs() -> Vec<F> {
    let powers = (0..16).map(|i| F(1 << (8 * i)));
    (0..256).map(F).chain(powers.clone()).chain(powers.map(|x| F(0) - x)).collect()
}

/// Numbers the inputs. With a transcript it also keeps their values.
struct Inputs {
    count: usize,
    pools: Option<HashMap<usize, usize>>,
    /// Where the tosses' inverses are.
    tosses: Vec<usize>,
    /// The number of the latest toss's first coin, and how many it has.
    coins: (usize, usize),
    transcript: Option<Transcript>,
    values: Vec<F>,
}

impl Inputs {
    fn fresh(&mut self, n: usize, values: impl FnOnce(&mut Transcript) -> Vec<F>) -> Vec<Cell> {
        self.values.extend(self.transcript.as_mut().map(values).into_iter().flatten());
        self.count += n;
        (self.count - n..self.count).map(Cell::input).collect()
    }

    fn toss(&mut self, work: usize, wanted: usize) {
        let m = self.pools.as_ref().map_or(wanted, |x| *x.get(&self.tosses.len()).unwrap_or(&1)).max(1);
        self.tosses.push(self.count);
        (self.coins, self.count) = ((self.count + 1, m), self.count + 1 + m);
        if let Some(transcript) = &mut self.transcript {
            transcript.toss(work);
            let coins = transcript.coins::<F>(m);
            self.values.extend([coins[0].inverse()].iter().chain(&coins));
        }
    }

    fn coins(&self, first: usize, n: usize) -> Vec<Cell> {
        ensure!(first + n <= self.coins.1, "the toss has no more than {} coins", self.coins.1);
        (self.coins.0 + first..).take(n).map(Cell::input).collect()
    }

    fn turns(&mut self, n: usize, fill: usize, work: usize, coins: usize) -> (Vec<Cell>, Vec<Cell>) {
        let mut message = vec![];
        for _ in 0..n.div_ceil(fill) {
            message.extend(self.fresh(fill, |x| x.receive(fill)));
            self.toss(work, coins);
        }
        message.truncate(n);
        (message, self.coins(0, coins))
    }
}

/// Work on arrays, with the sums that were made to plan it. It may return outputs.
struct Job {
    line: usize,
    uses: [Vec<usize>; 2],
    /// How many jobs just before it must be done.
    after: usize,
    planned: Cells,
    work: Mutex<Option<Box<dyn FnOnce(Arrays) -> Vec<Cell> + Send>>>,
}

pub struct Compiler {
    memory: &'static Memory,
    arrays: Arrays,
    jobs: Vec<Job>,
    line: usize,
    /// Buffers that were written since they were last read.
    changed: Vec<bool>,
    inputs: Inputs,
    shape: Option<Shape>,
    /// The header's shape, if another tape is to be compared. The own one then takes the room that it needs.
    other: Option<Shape>,
    /// The coins under which masks and labels are tested.
    tests: Option<(usize, usize)>,
    /// The line with the coins that tie labels to masks, the first one's input, and their number.
    ties: (usize, usize, usize),
    /// Where the feeds begin, and what fn alike finds.
    feeds: (Vec<usize>, (usize, Vec<[usize; 2]>)),
    /// The verifier's values of the outputs, and their lines.
    expected: Vec<(F, usize)>,
    /// The last line that names each buffer.
    last: Vec<usize>,
    spent: Vec<usize>,
    /// For a bill: what clear lines wrote.
    unfed: HashMap<usize, &'static Json>,
    waiting: HashSet<usize>,
    behind: HashMap<usize, Vec<usize>>,
    /// Lists that aren't known, and buffers of which a part was left out.
    partial: HashSet<&'static str>,
    /// For each line, the inputs that it adds and the terms that were left out.
    notes: Vec<[u64; 2]>,
}

impl Compiler {
    pub fn new(header: &Json, memory: Memory, lines: &'static [Line]) -> Compiler {
        let mut last = vec![0; memory.buffers.numbering().len()];
        lines.iter().for_each(|line| line.uses.iter().flatten().for_each(|&i| last[i] = line.number));
        let (waiting, behind) = waiting::choose(&memory, lines);
        let ends = Vec::from_iter(behind.iter().map(|(&out, read)| (last[out], read)));
        ends.into_iter().for_each(|(end, read)| read.iter().for_each(|&i| last[i] = last[i].max(end)));
        let lines = lines.last().map_or(0, |x| x.number) + 1;
        let pair = |x: &Json| (x.list()[0].size(), x.list()[1].size());
        let pools =
            header.get("tape").map(|_| header.get("pools").map_or(&[][..], Json::list).iter().map(pair).collect());
        let inputs =
            Inputs { count: 288, pools, tosses: vec![], coins: (0, 0), transcript: None, values: first_inputs() };
        let shape = header.get("tape").map(|x| Shape::new(x, memory.cards));
        let (jobs, line, expected, partial, unfed) = Default::default();
        let (arrays, changed, notes) = (Arrays::new(memory), vec![false; last.len()], vec![[0; 2]; lines]);
        Compiler {
            memory: Box::leak(memory.into()),
            spent: vec![],
            arrays,
            jobs,
            line,
            changed,
            inputs,
            shape,
            other: None,
            tests: None,
            ties: (0, 0, 0),
            feeds: Default::default(),
            expected,
            last,
            unfed,
            waiting,
            behind,
            partial,
            notes,
        }
    }

    fn job(&mut self, uses: [Vec<usize>; 2], after: usize, work: impl FnOnce(Arrays) -> Vec<Cell> + Send + 'static) {
        let mut push = |uses, after, work| {
            self.jobs.push(Job { line: self.line, uses, after, planned: made(), work: Some(work).into() });
        };
        for &i in uses[0].iter().filter(|&&i| take(&mut self.changed[i])) {
            let name = self.memory.buffers.at(i).name;
            push([vec![], vec![i]], 0, Box::new(move |mut x: Arrays| (vec![], x.prepare(name)).0));
            assert!(after == 0);
        }
        uses[1].iter().for_each(|&i| self.changed[i] = true);
        push(uses, after, Box::new(work));
    }

    fn numbers<'a>(&self, spots: impl IntoIterator<Item = &'a Json>) -> Vec<usize> {
        spots.into_iter().map(|x| self.memory.buffers.numbering()[x.get_or_self("b").text()]).collect()
    }

    fn change(&mut self, spot: &Json, work: impl FnOnce(Arrays) + Send + 'static) {
        self.job([vec![], self.numbers([spot])], 0, |x| (vec![], work(x)).0);
    }

    fn forget(&mut self, mut spent: Vec<usize>) {
        let (memory, _) = (self.memory, spent.retain(|&i| self.last[i] == self.line));
        if !spent.is_empty() {
            self.job([vec![], spent.clone()], 0, move |mut x| {
                (vec![], spent.iter().for_each(|&i| x.forget(memory.buffers.at(i).name))).0
            });
        }
    }

    fn write(&mut self, spot: &'static Json, cells: Vec<Cell>) {
        self.change(spot, move |mut x| x.write(spot, &cells));
    }

    /// Rows' values come point by point and by index, and lie row by row.
    fn answers(&mut self, spot: &'static Json, points: usize, rows: usize, cards: usize) {
        let sent = self.inputs.fresh(points * rows * cards, |x| x.receive(points * rows * cards));
        let at = |i: usize| sent[(i % points * rows + i / points % rows) * cards + i / (points * rows)];
        self.write(spot, (0..sent.len()).map(at).collect());
    }

    /// What the tape can't compute: inputs if there are values or if it is short, and else a table eq or nothing.
    fn outside(&mut self, line: &'static Line) {
        let keys = if line.json.get("out").is_some() {
            "out constant depth parent last"
        } else {
            "cols pos z answers in r phi coef maskw"
        };
        for spot in keys.split(' ').filter_map(|key| line.json.get(key)) {
            let (memory, all) = (self.memory, spot.get_or_self("b"));
            let b = &memory.buffers[all.text()];
            let (n, values) =
                (b.copies * b.n, || (0..b.copies).flat_map(|k| (0..b.n).map(move |i| b.on(k).peek(i).unwrap_or(F(0)))));
            let cells = match (b.kind, line.op, self.inputs.transcript.is_some()) {
                ("list", "open", _) => {
                    self.inputs.fresh(n, |_| values().map(|x| F::point(x.0 as usize, line.json["n"].size())).collect())
                }
                ("list", _, true) => {
                    let list = values().map(|x| x.0 as i32).collect();
                    self.change(all, |mut x| x.list(all.text(), list));
                    continue;
                }
                ("field", "coins" | "bitweights" | "spell", false) if n > 1024 => {
                    let n = line.json.or("n", b.n);
                    let point = self.inputs.fresh(bits_for(self.arrays.runs(spot)) + bits_for(n), |_| vec![]);
                    self.change(spot, move |mut x| x.tensor(spot, n as i32, &point));
                    self.notes[line.number][1] += 1;
                    continue;
                }
                ("field", op, known) if known || n == 1 || op != "transpose" => {
                    self.inputs.fresh(n, |_| values().collect())
                }
                _ => {
                    self.partial.insert(b.name);
                    continue;
                }
            };
            self.write(all, cells);
        }
    }

    /// Where something was left out, an input stands for it once the array is short.
    fn compute(&mut self, Line { op, json, number, uses, .. }: &'static Line) {
        let (memory, all) = (self.memory, json["out"].get_or_self("b"));
        let missing =
            Vec::from_iter(uses[0].iter().map(|&i| memory.buffers.at(i)).filter(|x| self.partial.contains(x.name)));
        let (out, known) = (&memory.buffers[all.text()], missing.iter().all(|x| x.kind != "list"));
        if known && (out.kind == "list" || ["const", "zero"].contains(op)) {
            self.job(uses.clone(), 0, |mut x| (vec![], x.run(op, json)).0);
        } else if known {
            let ((give, parcel), waits) = (channel(), self.waiting.contains(number));
            self.job([uses[0].clone(), vec![]], 0, move |mut x| {
                (vec![], give.send(if waits { Some(x.wait(json)) } else { x.run(op, json) })).0
            });
            self.job(uses.clone(), 1, move |mut x| (vec![], parcel.recv().unwrap().map(|y| x.store(y))).0);
        }
        self.notes[*number][1] += !known as u64;
        if !missing.is_empty() && (out.n > 64 || out.kind == "list") {
            self.partial.insert(out.name);
        } else if !missing.is_empty() {
            let (n, more) = (out.n, self.inputs.fresh(out.copies * out.n, |_| vec![]));
            self.change(all, move |mut x| {
                x.write(all, &Vec::from_iter({ x }.read(all, n).into_iter().zip(more).map(|(x, y)| x + y)))
            });
        }
    }

    fn show(&mut self, spot: &'static Json, n: usize) {
        self.job([self.numbers([spot]), vec![]], 0, move |mut x| x.read(spot, n));
        if self.inputs.transcript.is_some() {
            self.expected.extend(self.memory.runs(spot, n).iter().flat_map(|x| x.read()).map(|x| (x, self.line)));
        }
    }

    /// A public operand at a point, which is at hand or in a spot.
    fn value(&mut self, x: &Operand<'static>, r: Result<Vec<Cell>, (&'static Json, usize)>) -> Cell {
        let (view, dims, mut read) = (x.json, x.dims.clone(), self.numbers([x.json]));
        let (value, left) = (Cell::promised(self.jobs.len()), self.partial.contains(view["b"].text()));
        read.extend(
            self.behind.remove(&read[0]).into_iter().flatten().chain(self.numbers(r.as_ref().err().map(|x| x.0))),
        );
        self.spent.extend(&read);
        self.job([read, vec![]], 0, move |mut arrays| {
            let r = r.unwrap_or_else(|(spot, n)| arrays.read(spot, n));
            let dims = Vec::from_iter(dims.iter().map(|x| (x.0, &r[x.1.clone()])));
            (vec![], value.keep(arrays.at(view, &dims))).0
        });
        self.notes[self.line][1] += left as u64;
        value + self.inputs.fresh(left as usize, |_| vec![]).into_iter().sum()
    }

    fn sumcheck(&mut self, Line { op, json, .. }: &'static Line) {
        let mut fill = crate::sumcheck::fills(json);
        let exchange = |n, coins| self.inputs.turns(n, fill(n), json["work"].size(), coins);
        let end = rounds(json, outline(self.memory, op, json), exchange);
        let coef =
            end.coefficients(self.memory, json, |x| x.iter().map(|x| self.value(x, Ok(end.r.clone()))).collect());
        for (key, values) in [("r", &end.r), ("coef", &coef), ("maskw", &end.mask_weights), ("told", &end.told)] {
            json.get(key).map(|spot| self.write(spot, values.clone()));
        }
        self.change(&json["phi"], move |mut x| x.write(&json["phi"], &[end.phi({ x }.read(&json["phi"], 1)[0])]));
        if self.inputs.transcript.is_some() {
            _ = ["coef", "phi"].map(|key| self.show(&json[key], 1));
        }
    }

    /// With the transcript as the line found it, if the verifier has just run it. Returns false at the handover.
    pub fn step(
        &mut self,
        line @ Line { op, json, number, .. }: &'static Line,
        transcript: Option<Transcript>,
    ) -> bool {
        let (taped, before, size) = (self.shape.is_some(), self.inputs.count, |key| json[key].size());
        move_to(&line.place);
        (self.line, self.inputs.transcript) = (*number, transcript);
        if let Place::Line(_, _, "words/bits") = line.place {
            ensure!(
                *self.tests.get_or_insert(self.inputs.coins) == self.inputs.coins,
                "bits are tested under two tosses"
            );
        }
        if *number == self.ties.0 {
            self.ties.1 = self.inputs.coins.0 + size("first");
        }
        for i in line.uses.iter().flatten().filter(|_| !line.clear) {
            let (Some(spot), b) = (self.unfed.remove(i), self.memory.buffers.at(*i)) else { continue };
            if b.kind == "field" {
                let fed = self.inputs.fresh(b.copies * b.n, |_| vec![]);
                self.write(spot.get_or_self("b"), fed);
            } else {
                self.partial.insert(b.name);
            }
        }
        match *op {
            "feed" => {
                self.inputs.count = json.or("at", before);
                self.feeds.0.push(self.inputs.count);
                let fed = self.inputs.fresh(size("n") * self.arrays.runs(&json["in"]), |_| vec![]);
                self.write(&json["in"], fed);
                self.inputs.count = json.get("at").map_or(self.inputs.count, |_| before);
            }
            #[cfg(feature = "chain")]
            _ if self.memory.is_over_g(line) => {
                if taped && *op == "sumcheck" {
                    let pass = |n, coins| (self.inputs.toss(0, 0), (vec![F(2); n], vec![F(2); coins])).1;
                    rounds(json, crate::parallel::with_g(true, || outline(self.memory, op, json)), pass);
                }
            }
            _ if taped && line.clear => {}
            _ if line.clear && self.inputs.transcript.is_none() => {
                self.unfed.extend(line.uses[1].iter().map(|&i| (i, &json["out"])))
            }
            _ if json.get("prime").is_some() && self.inputs.transcript.is_some() => self.outside(line),
            "const" | "zero" | "sum" | "copy" | "eq" | "powers" | "spread" | "index" => self.compute(line),
            "sumcheck" if taped && json.get("prime").is_some() => {
                let pass = |n, coins| (self.inputs.turns(n, n, 0, 0), (vec![F(2); n], vec![F(2); coins])).1;
                rounds(json, outline(&self.memory, op, json), pass);
            }
            "sumcheck" | "lanes" => self.sumcheck(line),
            "at" => {
                let value = self.value(&only_operand(self.memory, json), Err((&json["r"], size("rounds"))));
                self.write(&json["out"], vec![value])
            }
            "check" if !taped => self.show(&json["in"], size("n")),
            _ if !taped => self.outside(line),
            "work" | "bitcommit" | "bitopen" | "foldcommit" => self.inputs.toss(0, 0),
            "bitfold" => (0..3).for_each(|_| self.inputs.toss(0, 0)),
            "bitend" => (0..=size("blocks")).for_each(|_| self.inputs.toss(0, 0)),
            "turns" => _ = self.inputs.turns(size("n") * size("fill"), size("fill"), 0, 0),
            "send" => {
                let sent = self.inputs.fresh(size("n") * self.arrays.runs(&json["in"]), |_| vec![]);
                self.write(&json["in"], sent)
            }
            "words" => {
                let words = (size("first")..).take(size("n")).map(|r| Cell::input(self.shape.unwrap().word(r)));
                self.write(&json["out"], words.collect())
            }
            "coins" if self.memory.buffers[json["out"].text()].kind == "field" => {
                let out = &self.memory.buffers[json["out"].text()];
                self.write(&json["out"], self.inputs.coins(size("first"), out.copies * out.n))
            }
            "take" => {
                let out = &self.memory.buffers[json["out"].text()];
                let mut taken = vec![Cell::ZERO; out.copies * out.n];
                for [at, first, n, step] in json["runs"].list().iter().map(|x| [0, 1, 2, 3].map(|i| x.list()[i].size()))
                {
                    ensure!(n == 0 || first + (n - 1) * step < self.inputs.count, "the input isn't there yet");
                    (0..n).for_each(|i| taken[at + i] = Cell::input(first + i * step));
                }
                self.write(&json["out"], taken)
            }
            "commit" => {
                let points = json.or("points", 2);
                self.inputs.toss(0, points);
                if self.inputs.coins.1 > 1 {
                    self.write(
                        &json["z"],
                        Vec::from_iter(self.inputs.coins(0, points).iter().map(|&x| x * x * F(3).into())),
                    );
                }
                let rows = json["parts"].list().iter().map(|x| x["rows"].size()).sum();
                self.answers(
                    &json["answers"],
                    points,
                    rows,
                    if json.or("woven", false) { 1 } else { self.memory.cards },
                )
            }
            "handover" => {
                let (Shape { cards, outputs: n, .. }, outs) = (self.shape.unwrap(), json["outs"].list());
                self.job(
                    [self.numbers(outs.iter().map(|x| &x["spot"]).chain([&json["phi"]])), vec![]],
                    0,
                    move |mut arrays| {
                        let (mut at, mut outputs) = (0, vec![Cell::ZERO; cards * n]);
                        for (spot, len) in outs.iter().map(|x| (&x["spot"], x["n"].size())) {
                            ensure!(at + len < n && arrays.runs(spot) == cards, "the outputs don't fit");
                            (0..)
                                .zip(arrays.read(spot, len))
                                .for_each(|(i, x)| outputs[(at + i % len) * cards + i / len] = x);
                            at += len;
                        }
                        outputs[(n - 1) * cards] = arrays.read(&json["phi"], 1)[0];
                        outputs
                    },
                );
                return false;
            }
            "tie" => self.answers(&json["in"], json.or("points", 2), size("total"), self.memory.cards),
            "batch" | "bind" | "once" | "layout" | "given" | "open" | "foldopen" | "coins" => {}
            _ => reject!("a circuit cannot hold this line"),
        }
        let spent = [line.uses.concat(), take(&mut self.spent)].concat();
        self.forget(spent);
        self.notes[*number][0] += (self.inputs.count - before) as u64;
        true
    }

    pub fn plan(&mut self, lines: &'static [Line]) {
        lines.iter().all(|line| self.step(line, None));
    }

    /// Does the jobs. Returns the sums that the outputs need, and the outputs.
    fn work(&mut self) -> (Cells, Vec<Cell>) {
        let (jobs, arrays) = (take(&mut self.jobs), self.arrays);
        let done = Vec::from_iter(jobs.iter().map(|_| OnceLock::new()));
        let work = |i: usize| {
            let (_s, start) = (crate::bill::enter(jobs[i].line), std::time::Instant::now());
            move_to(&Place::Line(jobs[i].line, "compiled", ""));
            _ = done[i].set((jobs[i].work.lock().unwrap().take().unwrap()(arrays), made()));
            if start.elapsed().as_secs() >= 2 {
                eprintln!("line {} took {} s to compile", jobs[i].line, start.elapsed().as_secs());
            }
        };
        run_tasks(&tasks(self.last.len(), jobs.iter().map(|x| (&x.uses, x.after))), &work, 1 << 15, |_, _| false);
        let (outputs, made): (Vec<_>, Vec<_>) = done.into_iter().map(|x| x.into_inner().unwrap()).unzip();
        let (mut outputs, all) =
            (outputs.concat(), jobs.into_iter().zip(made).flat_map(|(x, y)| [(x.line, x.planned), (x.line, y)]));
        (Cells::gather(all.collect(), &mut outputs), outputs)
    }

    /// Writes the tape and the bill.
    pub fn finish(mut self, folder: &str) -> Compiler {
        let ((cells, mut outputs), cards) = (self.work(), self.memory.cards);
        outputs.resize(outputs.len().next_multiple_of(cards), Cell::ZERO);
        let tape = Tape::lay(&cells, &outputs, self.inputs.count, self.notes.len());
        let rows = tape.bill.iter().zip(&self.notes).enumerate().filter(|(_, (a, b))| a[1] + b[0] + b[1] > 0);
        let bill: String = rows.map(|(i, ([a, b, c], [d, e]))| format!("{i} {a} {b} {c} {d} {e}\n")).collect();
        crate::create(&format!("{folder}/bill")).write_all(bill.as_bytes()).unwrap();
        let [products, gates] = [0, 1].map(|k| tape.bill.iter().map(|x| x[k]).sum::<u64>());
        println!("{products} products in {gates} gates, records {:?}, depth {}", tape.records(), tape.depth + 1);
        let cells = tape.records().map(|n| n.div_ceil(cards));
        if let (Some(own), true) = (&mut self.shape, self.other.is_some()) {
            (0..3).for_each(|block| own.cells[block] = own.cells[block].max(cells[block]));
        }
        tape.write(self.shape.get_or_insert(Shape { cards, cells, outputs: outputs.len() / cards, words: 0 }), folder);
        crate::bill::print();
        self
    }

    /// Compares the tape with the verifier's values, and with another tape.
    /// Without denominators two tapes differ by a polynomial of degree under 2^60, so two points do.
    /// The other compiler may use what the one-time proof shows of masks and labels. Then each row of 'masks' sets them for one point,
    /// and the two last points compare only the terms that test masks and labels.
    /// Inputs that the program and PROGRAM.thin both fill with one value are equal at all points.
    pub fn compare(self, folder: &str, other: Option<&str>, masks: Option<&[u8]>) -> ! {
        let read = |folder| ["addresses", "steps"].map(|name| read_file(&format!("{folder}/{name}")));
        let (Inputs { values, count, tosses, .. }, shape, expected, own) =
            (self.inputs, self.shape.unwrap(), self.expected, read(folder));
        let wrong = shape.run(own, &values).iter().zip(&expected).position(|(x, y)| *x != y.0);
        let place = wrong.map(|i| (expected[i].1, i - expected.partition_point(|x| x.1 < expected[i].1)));
        ensure!(wrong.is_none(), "the circuit differs in the output that has line and number {:?}", place.unwrap());
        println!("THE TAPE AGREES in {} outputs", expected.len());
        if let Some((other, seed, n)) = other.map(|x| (read(x), random(), shape.cards * shape.cells[3])) {
            ensure!(tosses.len() < 1 << 20, "there are too many tosses");
            let (places, (fed, alike)) = self.feeds;
            ensure!(places.len() == fed, "the compiler counts other feeds");
            let alike = Vec::from_iter(alike.iter().map(|x| x.map(|i| places[i])));
            ensure!(alike.iter().all(|&[a, b]| values[a] == values[b]), "inputs with one prime differ");
            println!("{} pairs of inputs hold one prime: {alike:?}", alike.len());
            let gap = |point: usize, change: &dyn Fn(&mut [F])| {
                let mut x =
                    [first_inputs(), Strings { seed, first: point * n, tag: Tag::String }.coins(288..n)].concat();
                change(&mut x);
                alike.iter().for_each(|&[a, b]| x[b] = x[a]);
                tosses.iter().for_each(|&i| x[i] = x[i + 1].pow(F::prime() - 2));
                x[count..n - shape.cards * shape.words].fill(F(0));
                Vec::from_iter(
                    shape.run(own, &x).into_iter().zip(self.other.unwrap().run(other, &x)).map(|(a, b)| a - b),
                )
            };
            let (m, rest) = masks.map_or((0, &[][..]), |x| (number(&x[8..12]) as usize, &x[12..]));
            let (places, rows) = rest.split_at(4 * m);
            let (points, (first, coins)) = (rows.len() / m.max(1), self.tests.unwrap_or_default());
            ensure!(
                masks.is_none() || points > 0 && (coins > 0 || self.ties.1 > 0),
                "it neither tests masks nor ties labels"
            );
            let differ = |&point: &usize| {
                let set = |x: &mut [F]| {
                    let row = &rows[point * m..][..m];
                    for (r, &y) in places.chunks(4).map(|r| number(r) as usize).zip(row).filter(|x| *x.1 < 3) {
                        x[shape.word(r)] = if y < 2 { F(y as u128) } else { F(1) - x[shape.word(r + 1)] };
                    }
                    if row.contains(&2) {
                        x[self.ties.1..][..self.ties.2].fill(F(0));
                    }
                };
                let again = |x: &mut [F]| {
                    x[first..first + coins]
                        .copy_from_slice(&Strings { seed: random(), first: 0, tag: Tag::String }.coins(0..coins))
                };
                match (point < points, points > 0) {
                    (true, _) => gap(point, &set).iter().any(|&y| y != F(0)),
                    (_, true) => coins > 0 && gap(point, &|_| ()) != gap(point, &again),
                    _ => gap(point, &|_| ()).iter().any(|&y| y != F(0)),
                }
            };
            let at_once = points.clamp(1, 4);
            let wrong = parallel(at_once, 1, |i| Vec::from_iter((i.start..points + 2).step_by(at_once).filter(differ)))
                .concat();
            ensure!(wrong.is_empty(), "the circuits differ at the points {wrong:?}");
            println!("THE TAPES AGREE, addresses {}", hex(&hash(&other[..1], Tag::File)));
        }
        std::process::exit(6)
    }
}

/// The number of feeds, and the pairs of them whose one entry equal lines spell from a prime, by a constant. Nothing else writes these buffers.
fn alike(memory: &Memory, lines: &[Line]) -> (usize, Vec<[usize; 2]>) {
    let mut writers = vec![vec![]; memory.buffers.numbering().len()];
    lines.iter().for_each(|line| line.uses[1].iter().for_each(|&i| writers[i].push(line)));
    let only = |op, line: &Line, key| match writers[memory.buffers.numbering()[line.json[key]["b"].text()]][..] {
        [x] if x.op == op && x.number < line.number => Some(x),
        _ => None,
    };
    let spelled = |feed: &Line| {
        let (x, b) = (only("spell", feed, "in")?, memory.spot(&feed.json.only("in n")["in"], "field").buffer);
        let whole = [b.copies, b.n, feed.json["n"].size(), x.json["n"].size()] == [1; 4] && x.json.get("prime").is_none();
        only("prime", x, "in").and(only("const", x, "w")).filter(|_| whole)?;
        Some(Vec::from_iter(x.json.members().iter().filter(|x| x.0 != "out")))
    };
    let feeds = Vec::from_iter(lines.iter().take_while(|x| x.op != "handover").filter(|x| x.op == "feed").map(spelled));
    let first = |i: usize| feeds[i].as_ref().and_then(|_| feeds[..i].iter().position(|x| *x == feeds[i]));
    (feeds.len(), (0..feeds.len()).filter_map(|i| Some([first(i)?, i])).collect())
}

static COMPILED: Mutex<Option<JoinHandle<Compiler>>> = Mutex::new(None);

impl crate::Machine {
    pub fn start_compiler(&self, folder: &'static str) {
        let (mut compiler, lines) = (Compiler::new(self.header, self.memory, self.lines), self.lines);
        compiler.other = compiler.shape.filter(|_| self.options.other.is_some());
        compiler.feeds.1 = alike(&self.memory, lines);
        if compiler.other.is_some() && !compiler.feeds.1.1.is_empty() {
            let thin = crate::text_lines(read_file(&format!("{}.thin", self.options.files[0])));
            let (memory, lines, _) = crate::load(self.memory.cards, &thin[1..]);
            ensure!(compiler.feeds.1 == alike(&memory, &lines), "PROGRAM.thin feeds other values twice");
        }
        compiler.ties =
            self.options.masks.map_or((0, 0, 0), |x| (number(&x[..4]) as usize, 0, number(&x[4..8]) as usize));
        *COMPILED.lock().unwrap() = Some(std::thread::spawn(move || (compiler.plan(lines), compiler.finish(folder)).1));
    }

    /// At the handover: the tape must give what the verifier has computed.
    pub fn compare(&self, line: &Json, folder: &str, x: &[F]) -> ! {
        let mut compiler = COMPILED.lock().unwrap().take().unwrap().join().unwrap();
        let (shape @ Shape { cards, outputs, .. }, count) = (compiler.shape.unwrap(), compiler.inputs.count);
        ensure!([x.len(), self.header["tape"].or("inputs", count)] == [count; 2], "the compiler counts {count} inputs");
        compiler.inputs.values = [x, &vec![F(0); cards * shape.cells[3] - count]].concat();
        (0..self.words.len() / 8).for_each(|r| compiler.inputs.values[shape.word(r)] = self.word(r));
        compiler.expected = vec![(F(0), 0); cards * outputs];
        for card in 0..cards {
            let outs = line["outs"].list().iter().map(|x| self.memory.own_runs(&x["spot"], x["n"].size())[card].read());
            compiler.expected[card..].iter_mut().step_by(cards).zip(outs.flatten()).for_each(|(x, y)| x.0 = y);
        }
        compiler.expected[cards * (outputs - 1)].0 = self.memory.shared(&line["phi"], 1).get(0);
        compiler.compare(folder, self.options.other.as_deref(), self.options.masks)
    }
}
