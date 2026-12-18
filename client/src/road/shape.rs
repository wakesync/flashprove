// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a program takes, by the kit's facts, as in functions/ends/shape.py.
use crate::is_hex;
use crate::value::*;

pub struct Shape(pub Value);

impl Shape {
    pub fn reveals(&self) -> bool {
        self.0["bits"].len() > 0
    }

    pub fn size(&self, key: &str) -> usize {
        self.0[key].number().expect("the key's facts lack a number")
    }

    pub fn places(&self) -> usize {
        self.size("slots") * self.size("spans")
    }

    /// Whether a request may begin at a number. A layout goes card by card, and numbers slot by slot.
    pub fn firsts(&self, layout: Option<Vec<u8>>) -> impl Fn(&usize) -> bool {
        let ([cards, spans, ahead], all) = (["cards", "spans", "ahead"].map(|x| self.size(x)), self.places());
        let entry = move |i| 4 * (i / spans % cards * (all / cards) + i / spans / cards * spans + i % spans);
        move |&i| i < all && layout.as_ref().map_or(i < all >> ahead.min(1), |x| x.get(entry(i)..entry(i) + 2) == Some(&((i % spans) as u16).to_le_bytes()))
    }

    pub fn takes(&self, tokens: &Value) -> bool {
        tokens.numbers().is_some_and(|all: Vec<usize>| all.iter().all(|&x| x < self.size("vocabulary")))
    }

    /// A judge's request for the text of another program's, whose start token this is.
    pub fn judged(&self, r: &Value, start: &Value) -> Option<Value> {
        let mut text = [&r["prompt"].spread(), r["reply"].items()].concat();
        let (last, own) = (text.pop()?, &self.0["start"]);
        text[0] = if *start == Null || *own == Null { &text[0] } else { own }.clone();
        let ahead = (0..self.size("judge")).map(|i| Number(own.number().filter(|_| i == 0).unwrap_or(0)));
        let asked = request(ahead.chain(text).collect(), vec![last], "0".repeat(64));
        self.pieces(&asked).is_none().then_some(asked)
    }

    /// Nothing if the request can be proved, or else what the safeguard sees of it (ENDS.md, section 6).
    pub fn pieces(&self, r: &Value) -> Option<Vec<Value>> {
        let (prompt, reply, seed, most) =
            (r["prompt"].spread(), r["reply"].items(), r["seed"].text(), self.size("most"));
        if prompt.is_empty() || !self.takes(&r["prompt"]) || !self.takes(&r["reply"]) {
            return Some(vec![]);
        }
        let (start, mark) = (if self.0.has("start") { &self.0["start"] } else { &prompt[0] }, "f".repeat(64));
        let sampled = seed.len() == 64 && is_hex(seed) && seed != mark;
        let cool = r["temperature"].number().is_some_and(|t: usize| t <= self.size("hottest"));
        let fits = !reply.is_empty() && prompt[0] == *start && prompt.len() + reply.len() <= most;
        if sampled && cool && fits && (!r.has("stops") || self.takes(&r["stops"])) {
            return None;
        }
        let (prompt, width) = (&prompt[(prompt[0] == *start) as usize..], most - 1);
        let text = [prompt, if reply.is_empty() { &[Number(0)] } else { reply }].concat();
        let last = text.len().saturating_sub(width);
        let cuts = last == 0 || most >= self.0["widest"].number().unwrap_or(0); // Only the largest room of this key cuts a text.
        let piece = |at: usize| {
            let (window, cut) = (&text[at..text.len().min(at + width)], prompt.len().saturating_sub(at).min(width - 1));
            let seed = if last > 0 { mark.clone() } else { "0".repeat(64) };
            let reply = if at + cut >= prompt.len() { window[cut..].into() } else { vec![Number(0)] };
            request([&[start.clone()], &window[..cut]].concat(), reply, seed)
        };
        Some(
            (0..last)
                .step_by(3 * width / 4)
                .chain([last])
                .filter(|_| self.size("extra") > 0 && cuts)
                .map(piece)
                .collect(),
        )
    }
}

fn request(prompt: Vec<Value>, reply: Vec<Value>, seed: String) -> Value {
    Value::of([
        ("prompt", List(prompt).packed()),
        ("reply", List(reply)),
        ("seed", seed.into()),
        ("temperature", Number(0)),
    ])
}

#[test]
fn the_largest_room_cuts_texts() {
    let shape = |more: &str| {
        Shape(
            Value::read(&format!(r#"{{"most": 40, "vocabulary": 9, "hottest": 9, "extra": 3, "start": 1, {more}}}"#))
                .unwrap(),
        )
    };
    let text = |p: usize, reply: usize| request(vec![Number(1); p], vec![Number(2); reply], "0".repeat(64));
    let count = |shape: &Shape, p, reply| shape.pieces(&text(p, reply)).map(|x| x.len());
    let (large, small) = (shape(r#""widest": 40"#), shape(r#""widest": 99"#));
    assert_eq!([count(&large, 35, 5), count(&large, 36, 5)], [None, Some(2)]);
    assert_eq!([count(&small, 50, 5), count(&small, 95, 50), count(&small, 9, 0)], [Some(0), Some(0), Some(1)]);
}
