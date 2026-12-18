// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Long products, and what follows from long constants, had better meet a sum-check's weights than be laid out.

use crate::Line;
use crate::json::Json;
use crate::lazy::meet;
use crate::memory::Memory;
use std::collections::{HashMap, HashSet};

const LONG: usize = 2048;

/// The lines that wait, and for each of their outputs the buffers that they will read.
pub fn choose<'a>(memory: &Memory, lines: &'a [Line]) -> (HashSet<usize>, HashMap<usize, Vec<usize>>) {
    let n = memory.buffers.numbering().len();
    let (mut readers, mut writer, mut dense, mut worth) = (vec![vec![]; n], vec![0; n], vec![false; n], HashSet::new());
    let plain = |line: &Line| {
        ["sum", "copy"].contains(&line.op)
            && !line.clear
            && line.uses.iter().flatten().all(|&i| memory.buffers.at(i).kind == "field")
    };
    let dims = |line: &Line| Vec::from_iter([1].into_iter().chain(line.json["dims"].list().iter().map(Json::size)));
    // Long rows of an odd length leave no short factors, and dealing to the cards may leave none.
    let odd = |(n, s): (&Json, &Json)| n.size() >= LONG && s.to::<i64>().abs().count_ones() > 1;
    let views =
        |line: &'a Line| if let Json::List(x) = &line.json["in"] { x } else { std::slice::from_ref(&line.json["in"]) };
    let divides = |line: &'a Line| {
        views(line).iter().any(|x| {
            x.or("c", 0) > 1 || line.json["dims"].list().iter().zip(x.get("s").map_or(&[][..], Json::list)).any(odd)
        })
    };
    for line @ Line { uses: [read, written], .. } in lines {
        read.iter().for_each(|&i| readers[i].push(line));
        written.iter().for_each(|&i| writer[i] = line.number);
        let &[out] = &written[..] else { continue };
        let (size, follows) =
            (memory.buffers.at(out).n, plain(line) && (read.iter().any(|&i| dense[i]) || divides(line)));
        dense[out] |= size >= LONG && (follows || line.op == "const");
        if size >= LONG && (follows || plain(line) && read.len() > 1 && dims(line).iter().product::<usize>() == size) {
            worth.insert(line.number);
        }
    }
    // A later line must not replace what a waiting one writes.
    let (mut waiting, mut behind, mut sourced) = (HashSet::new(), HashMap::<_, Vec<_>>::new(), HashMap::new());
    let mut replaced = vec![vec![]; n];
    for line @ Line { uses: [read, written], json, number, .. } in lines.iter().rev() {
        let view =
            Some(line).filter(|x| plain(x)).map(|_| memory.view(&json["out"], json["dims"].list().len(), "field"));
        let reach =
            view.filter(|x| x.strides[0] == 0 && !dims(line).contains(&0)).and_then(|x| x.reach(&dims(line), 1).pop());
        if let (Some(reach), &[out], true) = (&reach, &written[..], worth.contains(number))
            && let [reader] = readers[out][..]
            && reader.number > *number
            && !replaced[out].iter().any(|x| meet(x, reach))
            && read.iter().all(|&i| writer[i] < *number)
            && (["sumcheck", "at"].contains(&reader.op) && !reader.clear
                || waiting.contains(&reader.number) && *sourced.entry(reader.number).or_insert(out) == out)
        {
            waiting.insert(*number);
        }
        written
            .iter()
            .filter(|_| !json.or("add", false))
            .for_each(|&i| replaced[i].push(reach.clone().unwrap_or(0..usize::MAX)));
    }
    for Line { uses: [read, written], .. } in lines.iter().filter(|x| waiting.contains(&x.number)) {
        let deeper = Vec::from_iter(read.iter().filter_map(|i| behind.get(i)).flatten().chain(read).copied());
        behind.entry(written[0]).or_default().extend(deeper);
    }
    (waiting, behind)
}
