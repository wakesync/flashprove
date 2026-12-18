// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The form of a program, ahead of the proof (MACHINE.md, sections 5 and 11).
//! Checks: each tree is committed once and takes all its steps, and checks cover their buffers.

use crate::json::Json;
use crate::memory::Memory;
use crate::{Line, Place, move_to};
use std::collections::HashMap;

pub fn check(memory: &Memory, common: &[Line], client: &[Line]) {
    let seal = common.iter().any(|x| x.op == "once" && x.json["stack"].text() == "index");
    let mut trees = HashMap::<_, &[&str]>::new();
    for Line { op, json, place, .. } in common.iter().chain(client) {
        move_to(place);
        let mut step = |tree: &Json| {
            let left = trees.get_mut(tree.get_or_self("tree").text());
            assert!(left.and_then(|x| x.split_off_first()) == Some(op), "the tree isn't ready for {op}");
        };
        match *op {
            "commit" | "given" | "bitcommit" | "foldcommit" => {
                let left: &[&str] = match *op {
                    "bitcommit" => &["bitfold", "bitopen", "bitend"],
                    "foldcommit" => &["foldopen", "foldweigh"],
                    "given" if seal => &[],
                    _ => &["open"],
                };
                assert!(trees.insert(json["tree"].text(), left).is_none(), "a tree is committed twice");
            }
            "open" | "bitopen" => step(json),
            "bitfold" => json["roots"].list().iter().for_each(step),
            "bitend" | "foldopen" | "foldweigh" => json["trees"].list().iter().for_each(step),
            "check" => {
                let (spot, n) = (&json["in"], json["n"].size());
                let whole = memory.buffers.get(spot["b"].text()).is_some_and(|x| x.n == n) && spot.or("o", 0) == 0;
                assert!(n > 0 && whole, "a check leaves entries out");
            }
            _ => {}
        }
    }
    move_to(&Place::Text("the program".into()));
    assert!(trees.values().all(|x| x.is_empty()), "a tree isn't opened, or lacks a step");
    assert!(common.iter().any(|x| x.op == "check"), "the program has no check");
}
