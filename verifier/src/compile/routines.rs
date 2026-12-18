// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Late tapes, which go with PROGRAM.thin (MACHINE.md, section 15).

use super::cells::{Cell, Cells};
use super::{Compiler, Json, Line, Memory};
use crate::create;
use std::collections::{BTreeMap, HashMap};
use std::io::Write;

const MATCH: usize = 6;

#[derive(Default)]
struct Routines {
    /// The latest two tapes, and all that are packed.
    numbers: Vec<i32>,
    bytes: Vec<u8>,
    /// For each line its products, these and its plain summands, and its records.
    bill: BTreeMap<u32, [usize; 3]>,
}

pub fn compile(header: &Json, memory: Memory, lines: &'static [Line], file: &str) -> ! {
    let mut all = Routines::default();
    for lines in lines.split_inclusive(|line| line.op == "latetape") {
        let (mut compiler, (last, lines)) = (Compiler::new(header, memory, lines), lines.split_last().unwrap());
        compiler.plan(lines);
        let polynomial = |op| "feed const zero sum copy eq spread index sumcheck at".split(' ').any(|x| x == op);
        ensure!(
            lines.iter().all(|x| polynomial(x.op) && compiler.notes[x.number][1] == 0),
            "a circuit cannot hold this routine"
        );
        last.json["outs"].list().iter().for_each(|x| compiler.show(x, memory.buffers[x.text()].n));
        let (cells, outputs) = compiler.work();
        let before = all.numbers.len();
        all.add(&cells, compiler.inputs.count, &outputs);
        all.pack(before);
    }
    all.write(file);
    std::process::exit(6)
}

impl Routines {
    /// Drops what no output needs, and folds sums that are only added once into their reader.
    fn add(&mut self, cells: &Cells, inputs: usize, outputs: &[Cell]) {
        let (mut uses, mut at) = (vec![0u8; cells.lines.len()], vec![0; cells.lines.len()]);
        outputs.iter().filter_map(|x| x.sum()).for_each(|i| uses[i] = 2);
        for i in (0..uses.len()).rev() {
            for gate in if uses[i] > 0 { cells.gates(i) } else { &[] } {
                let weight = if gate[0] == Cell::ONE { 1 } else { 2 };
                gate.iter().filter_map(|x| x.sum()).for_each(|j| uses[j] = uses[j].saturating_add(weight));
            }
        }
        let kept = Vec::from_iter((0..uses.len()).filter(|&i| uses[i] > 1));
        kept.iter().zip(inputs as i32..).for_each(|(&i, place)| at[i] = place);
        let (mut last, mut totals) = ([0; 3], [0; 2]);
        let mut step = |kind: usize, x: Cell| {
            let place = x.sum().map_or(x.0 as i32, |j| at[j]);
            place - std::mem::replace(&mut last[kind], place)
        };
        self.numbers.extend([inputs, kept.len()].map(|n| n as i32));
        for &i in &kept {
            let (mut products, mut plain, mut open) = (vec![], vec![], vec![i]);
            while let Some(j) = open.pop() {
                for &[a, b] in cells.gates(j) {
                    match b.sum().filter(|&j| uses[j] == 1) {
                        Some(j) => open.push(j),
                        None if a == Cell::ONE => plain.push(step(2, b)),
                        None => products.push([step(0, a), step(1, b)]),
                    }
                }
            }
            let (m, n) = (products.len(), plain.len());
            self.numbers.extend([&[m as i32, n as i32], products.as_flattened(), &plain].concat());
            self.bill.entry(cells.lines[i]).or_default().iter_mut().zip([m, m + n, 1]).for_each(|(x, y)| *x += y);
            totals = [totals[0] + m, totals[1] + n];
        }
        self.numbers.extend(outputs.iter().map(|&x| step(2, x)));
        println!(
            "{inputs} inputs, {} records of {} products and {} summands, {} outputs",
            kept.len(),
            totals[0],
            totals[1],
            outputs.len()
        );
    }

    fn pack(&mut self, before: usize) {
        let (all, mut seen, bytes) = (&self.numbers, HashMap::<_, Vec<usize>>::new(), &mut self.bytes);
        all[..before]
            .windows(8 * MATCH)
            .enumerate()
            .step_by(3)
            .for_each(|(i, key)| seen.entry(key).or_default().push(i));
        let mut put = |x: i32| {
            let mut x = (x << 1 ^ x >> 31) as u32;
            while x > 127 {
                bytes.push(x as u8 | 128);
                x >>= 7;
            }
            bytes.push(x as u8);
        };
        let (mut done, mut i, mut far) = (before, before, before);
        while i <= all.len() {
            let length = |&j: &usize| (all[j..].iter().zip(&all[i..]).take_while(|(x, y)| x == y).count(), j);
            let keys = [MATCH, 8 * MATCH].map(|n| &all[i..all.len().min(i + n)]);
            let found = keys.iter().filter_map(|key| seen.get(key)).flat_map(|x| x.iter().rev().take(64)).map(length);
            let (n, from) =
                found.chain((far > 0).then(|| length(&(i - far)))).filter(|x| x.0 >= MATCH).max().unwrap_or((0, i));
            far = if from < before { i - from } else { far };
            keys.iter().for_each(|&key| seen.entry(key).or_default().push(i));
            if n > 0 || i == all.len() {
                [&[(i - done) as i32, n as i32, (i - from) as i32], &all[done..i]]
                    .concat()
                    .into_iter()
                    .for_each(&mut put);
                done = i + n;
            }
            i += n.max(1);
        }
        self.numbers.drain(..before);
    }

    fn write(&self, file: &str) {
        let bill: String = self.bill.iter().map(|(line, [a, b, c])| format!("{line} {a} {b} {c} 0 0\n")).collect();
        create(&format!("{file}.bill")).write_all(bill.as_bytes()).and(create(file).write_all(&self.bytes)).unwrap();
    }
}
