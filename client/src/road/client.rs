// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A client's check of its replies. Of each request only reply, share, number, score, bits, receipt and opening come from the provider.
use crate::groups::{OTHERWISE, RANG, bare, is, word};
use crate::hash::tagged;
use crate::proofs::{sized, with_receipt};
use crate::shape::Shape;
use crate::value::*;
use crate::{Road, Stop, Stop::*, WORDS, hex, is_hex, lines, tally, unhex, worst};
use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap};
use std::ops::Bound::*;

const SAMPLED: &str = "sampled replies pass only in a home, or as fp request has asked and taken them here, with hands and --text";
const PICKED: &str = "not under a length key that the prompt and your limit book";

/// A request or a piece of one, with its receipt.
struct Job {
    row: (usize, usize),
    piece: u64,
    request: Value,
}

struct Text {
    form: Value,
    bytes: HashMap<i64, &'static str>,
    tree: OnceCell<Tree>,
}

/// The beginnings of all tokens' bytes, numbered from the empty one. An odd number is a whole token.
struct Tree(Vec<(u32, u32)>);

impl Tree {
    fn place(&self, from: u32, byte: u8) -> (u32, usize) {
        let key = (from | 1) << 8 | byte as u32;
        let mut at = ((key as u64 * 0x9e37_79b9) >> 16) as usize & self.0.len() - 1;
        while self.0[at].0 != key && self.0[at].0 != 0 {
            at = at + 1 & self.0.len() - 1;
        }
        (key, at)
    }

    fn of(words: Vec<Vec<u8>>) -> Tree {
        let room = 1 + words.iter().map(Vec::len).sum::<usize>();
        assert!(room >> 23 == 0, "the tokens have too many bytes; check with --take-padded");
        let (mut tree, mut count) = (Tree(vec![(0, 0); room.next_power_of_two()]), 0);
        for word in words {
            let mut from = 0;
            for (i, &byte) in word.iter().enumerate() {
                let (key, at) = tree.place(from, byte);
                if tree.0[at].0 == 0 {
                    count += 2;
                    tree.0[at] = (key, count);
                }
                tree.0[at].1 |= (i + 1 == word.len()) as u32;
                from = tree.0[at].1;
            }
        }
        tree
    }
}

/// Base64 (RFC 4648).
fn decoded(text: &str) -> Vec<u8> {
    let digits = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let digit = |c| digits.iter().position(|&d| d == c).expect("text/bytes is malformed");
    let three = |four: &[u8]| {
        let word = four.iter().fold(0, |word, &c| word << 6 | digit(c) as u32);
        (word << (32 - 6 * four.len())).to_be_bytes().into_iter().take(four.len() - 1)
    };
    text.trim_end_matches('=').as_bytes().chunks(4).flat_map(three).collect()
}

/// Without broken bytes, terminal codes and signs that don't show, with one plain blank or accent for several, and plain letters for wide and mathematical ones.
fn squeezed(bytes: &[u8]) -> String {
    let (text, mut out) = (String::from_utf8_lossy(bytes), String::new());
    let accent = |c| matches!(c, 0x300..=0x36f | 0x1ab0..=0x1aff | 0x1dc0..=0x1dff | 0x20d0..=0x20ff | 0xfe20..=0xfe2f);
    let mut rest = text.chars();
    while let Some(c) = rest.next() {
        let c = if c == '\x1b' { rest.next().map_or(0, |x| 0x80 | x as u32 & 0x1f) } else { c as u32 };
        let plain = match c {
            0x9b => rest.find(|x| ('@'..='~').contains(x)).map_or(0, |_| 0),
            0x90 | 0x98 | 0x9d..=0x9f => rest.find(|x| "\x07\\\u{9c}".contains(*x)).map_or(0, |_| 0),
            10..=13 | 0x85 | 0x2028 | 0x2029 => 10,
            9 | 0xa0 | 0x1680 | 0x2000..=0x200a | 0x202f | 0x205f | 0x3000 => 32,
            0..32 | 0x7f..0xa0 | 0xad | 0x34f | 0x61c | 0x70f | 0x115f | 0x1160 | 0x17b4 | 0x17b5 | 0x180b..=0x180f => {
                0
            }
            0x200b..=0x200f | 0x202a..=0x202e | 0x2060..=0x206f | 0x2800 | 0x3164 | 0xfe00..=0xfe0f | 0xfeff => 0,
            0xffa0 | 0xfff0..=0xfffd | 0x13430..=0x1343f | 0x16fe4 | 0x1bca0..=0x1bca3 | 0x1d159 => 0,
            0x1d173..=0x1d17a | 0xe0000..=0xe0fff | 0xe000..=0xf8ff | 0xfdd0..=0xfdef | 0xf0000.. => 0,
            _ if c & 0xfffe == 0xfffe || accent(c) && out.ends_with(|x| accent(x as u32)) => 0,
            0xff01..=0xff5e => c - 0xfee0,
            0x1d400..=0x1d6a3 => [65, 71][((c - 0x1d400) % 52 / 26) as usize] + (c - 0x1d400) % 52,
            0x1d6a4..=0x1d7cd => 0x3b1,
            0x1d7ce..=0x1d7ff => 48 + (c - 0x1d7ce) % 10,
            _ => c,
        };
        if [10, 32].contains(&plain) && out.ends_with([' ', '\n']) {
            let before = out.pop().unwrap();
            out.push(before.min(plain as u8 as char));
        } else if plain > 0 {
            out.push(char::from_u32(plain).unwrap());
        }
    }
    out
}

impl Text {
    fn among(&self, key: &str, x: &Value) -> bool {
        self.form[key].items().contains(x)
    }

    /// Null is an ending that no honest reply has.
    fn ending(&self, reply: &[Value], stops: &[Value]) -> Value {
        let Some((last, rest)) = reply.split_last() else { return Null };
        let closed = self.among("closed", last);
        if rest.iter().any(|x| stops.contains(x) || self.among("closed", x)) || closed && !rest.is_empty() {
            return Null;
        }
        if stops.contains(last) {
            "finished"
        } else if closed {
            "closed"
        } else {
            "cut at length"
        }
        .into()
    }

    fn lacks(&self, x: &Value) -> bool {
        let control = || ["stops", "closed", "shown"].iter().any(|key| self.among(key, x));
        !self.bytes.is_empty() && !self.bytes.contains_key(&x.number().unwrap_or(-1)) && !control()
    }

    /// A token without bytes shows as its number, but for the stop at the end.
    fn shown(&self, r: &Value) -> Value {
        let mut out = vec![];
        for x in &r["reply"].items()[..r["reply"].len().saturating_sub((r["ending"].text() == "finished") as usize)] {
            let text = self.bytes.get(&x.number().unwrap_or(-1));
            out.extend(text.map_or(format!("\u{fffd}{x}\u{fffd}").into(), |text| decoded(text)));
        }
        String::from_utf8_lossy(&out).into()
    }

    /// The fewest tokens that spell the reply's squeezed text. Tokens without bytes part it, and count as one in all.
    fn least(&self, reply: &[Value]) -> usize {
        let tree = self.tree.get_or_init(|| Tree::of(self.bytes.values().map(|x| decoded(x)).collect()));
        let text = |x: &Value| self.bytes.get(&x.number().unwrap_or(-1));
        let spelled = |run: &[Value]| {
            let all = squeezed(&Vec::from_iter(run.iter().flat_map(text).flat_map(|x| decoded(x)))).into_bytes();
            let mut best = Vec::from_iter(0..=all.len());
            for i in 0..all.len() {
                let (mut at, next) = (0, best[i] + 1);
                best[i + 1] = best[i + 1].min(next);
                for end in i + 1..=all.len() {
                    at = tree.0[tree.place(at, all[end - 1]).1].1;
                    match at {
                        0 => break,
                        _ if at % 2 == 1 => best[end] = best[end].min(next),
                        _ => {}
                    }
                }
            }
            best[all.len()]
        };
        reply.split(|x| text(x).is_none()).map(spelled).fold(1, |all, n| all + n).min(reply.len())
    }
}

/// As in run/seeds.py.
fn seed(weights: &str, line: &Value, share: &str) -> String {
    let nonce = tagged(&[&unhex(line["mine"].text()), &unhex(share)], 36);
    let (prompt, cool) = (line["prompt"].numbers().unwrap(), line["temperature"].number().filter(|&t| t != 256));
    let numbers = [prompt.len() as u32].into_iter().chain(prompt).chain(cool).flat_map(u32::to_le_bytes);
    hex(&tagged(&[&unhex(weights), &nonce, &Vec::from_iter(numbers)], 35))
}

fn becomes(mut r: Value, state: &str, why: &str) -> Value {
    (r.set("state", state), r.set("why", why), r).2
}

/// Whether a reply, or a piece, has come without its bits.
fn untold(r: &Value) -> bool {
    let due = if is(r, "yes") { r["told"].len() < r["pieces"].number().unwrap_or(1) } else { r["reply"].len() > 0 };
    due && !is(r, "pending") && r["by"].text() != "earlier"
}

fn bits(r: &Value) -> String {
    let of = |x: &Value| if r.has("pieces") { format!(" of piece {}", x["piece"]) } else { "".into() };
    let told = r["told"].items().iter().map(|x| format!("; bits{}: {}", of(x), x["hits"].text()));
    told.chain(untold(r).then_some("; bits are lacking".into())).collect()
}

fn cut_short(why: &str) -> bool {
    ["too short", "ends too soon"].iter().any(|x| why.contains(x))
}

/// A no that may come from a cut download doesn't stay.
fn refused(r: &Value) -> bool {
    is(r, "no") && !cut_short(r["why"].text())
}

impl Road {
    pub fn records(&self, name: &str) -> Vec<Value> {
        let bytes = self.start(name, 1 << 30);
        str::from_utf8(&bytes).unwrap_or("?").lines().map(|x| Value::read(x).unwrap_or(Bool(false))).collect()
    }

    /// The names of these pins and of these requests in the notes of run/request.py.
    fn names(&self, asked: &[Value]) -> [String; 3] {
        let joined = |all: Vec<String>| crate::digest(all.join(" ").as_bytes());
        let pins = ["weights", "root", "safeguard", "kit", "text"].map(|x| self.pins[x].to_string());
        let pins = joined(pins.into_iter().chain(self.many().into_iter().map(|x| format!("\"{x}\""))).collect());
        let line = |r: &Value| {
            let seed = if r.has("hand") { "mine" } else { "seed" };
            ["hand", seed, "temperature", "limit", "stops", "prompt"].map(|x| r[x].to_string())
        };
        [pins, joined(asked.iter().flat_map(line).collect()), joined(asked.iter().map(|r| r["reply"].to_string()).collect())]
    }

    fn end(&mut self, [pins, ask, _]: &[String; 3], code: usize) {
        let here = self.text("asks").lines().any(|x| x.starts_with("asked ") && x.ends_with(&format!(" {pins} {ask}")));
        let lean = if self.case.has("klv") { "L" } else { "" };
        self.last.extend(here.then(|| ["add".into(), "asks".into(), format!("ended {ask} {code}{lean} {}", self.case["salt"].text())]));
    }

    /// A provider who may decline or fail an ask can try again. Gives the worst earlier end under this model. A later yes lifts a no, but one without Lean none that was given with it.
    fn retries(&mut self, [pins, own, _]: &[String; 3]) -> usize {
        let start = format!("asked {} ", self.pins[if self.pins.has("root") { "root" } else { "weights" }].text());
        let (mut open, mut failed, mut worse, mut ends) = (0, 0, vec![0], HashMap::<_, Vec<usize>>::new());
        let mut held = std::collections::HashSet::new();
        for (ask, rest) in self.text("asks").lines().filter_map(|x| x.strip_prefix("ended ")?.split_once(' ')) {
            let (found, lean) = (ends.entry(ask).or_default(), rest.get(1..2) == Some("L"));
            let code = rest.get(..1).and_then(|x| x.parse::<usize>().ok());
            if code == Some(1) && lean {
                held.insert(ask);
            } else if lean && [Some(0), Some(6)].contains(&code) {
                held.remove(ask);
            }
            found.extend(code);
        }
        for (under, ask) in self.text("asks").lines().filter_map(|x| x.strip_prefix(&start)?.split_once(' ')) {
            let found = ends.remove(ask).unwrap_or_default();
            open += (found.is_empty() && ask != own) as usize;
            failed += found.iter().any(|x| x % 6 > 0) as usize;
            let no = ask != own && (held.contains(ask) || found.iter().rfind(|x| [0, 1, 6].contains(x)) == Some(&1));
            let stays = if no { 1 } else { 4 * found.contains(&4) as usize };
            worse.push(if under == pins { stays } else { 2 * stays.min(1) });
        }
        if open + failed > 0 {
            self.mark(format!("asks without a checked reply: {open}, not passed: {failed}").leak());
        }
        worst(worse)
    }

    fn seed(&self, line: &Value, share: &str) -> String {
        seed(self.pins[if self.pins.has("root") { "root" } else { "weights" }].text(), line, share)
    }

    fn due(&self, line: &Value) -> bool {
        line["sent"].number().is_some_and(|sent: i64| Some(sent) < self.case["due"].number())
    }

    /// The newest findings on an ask, and the number of the next.
    fn checked(&self, ask: &str) -> (Vec<Value>, usize) {
        let start = format!("checked/{ask}.");
        let found = Vec::from_iter(
            self.files.range::<str, _>((Included(&*start), Unbounded)).take_while(|x| x.starts_with(&start)),
        );
        (found.last().map_or(vec![], |x| self.records(x)), found.len())
    }

    /// A kept yes counts only if it is by all verifiers of this call.
    pub fn counted(&self, r: &Value) -> Value {
        let other = self.case.has("klv") && r["lean"] != self.case["klv"] || r["build"].text() != self.build;
        let other = other || r["proved"] != self.proved;
        let (mut r, less) =
            (r.clone(), is(r, "yes") && (r.has("toy") && !self.toy || other && r["by"].text() != "earlier"));
        less.then(|| r.set("score", Null));
        let own = !less && r["by"].text() != "earlier";
        let read = |x: &&Value| own && (!self.case.has("klv") || x["lean"] == self.case["klv"]);
        let read = |x: &&Value| read(x) && x["proved"] == self.proved;
        r.has("told").then(|| r.set("told", List(r["told"].items().iter().filter(read).cloned().collect())));
        (!r.has("seed")).then(|| r.set("seed", ""));
        if less {
            becomes(r, "unchecked", "its yes is by another build or on other digests or programs, without Lean, or a toy's")
        } else {
            r
        }
    }

    /// The request by the client's own record, and the provider's lines that are said to prove it.
    fn claim<'a>(&self, text: &Text, line: &Value, answer: &'a Value, old: &Value) -> (Value, &'a [Value]) {
        let (mut r, reply, heard) = (line.clone(), &answer["reply"], !old["reply"].items().is_empty());
        r.set("reply", List(vec![]));
        r.set("score", Null);
        let later =
            (answer["pending"] == Bool(true) || *answer == Object(vec![])) && !self.due(line) && !is(old, "missing");
        let (lacking, waits) = if later { ("pending", "is still to come") } else { ("missing", "is withheld") };
        let words = Some(answer["refused"].text())
            .filter(|x| !x.is_empty())
            .map_or("".into(), |x| format!("; the provider says {:?}", String::from_iter(x.chars().take(200))));
        if refused(old) || (heard || *answer == Null && *old != Null) && *reply == Null && !is(old, "pending") {
            return (old.clone(), &[]);
        } else if *reply == Null
            && (later || [Null, Object(vec![])].contains(answer) || answer.has("refused") || answer.has("pending"))
        {
            return (
                if heard {
                    becomes(old.clone(), lacking, &format!("the proof {waits}"))
                } else {
                    becomes(r, lacking, &format!("the reply {waits}{words}"))
                },
                &[],
            );
        }
        let handed = line.has("hand");
        if handed && (reply.items().is_empty() || !self.shape.takes(reply)) {
            return (becomes(r, "no", "the reply is malformed"), &[]);
        }
        let stops = if line.has("stops") { &line["stops"] } else { &text.form["stops"] };
        r.set("ending", text.ending(reply.items(), stops.items()));
        r.set("cut", Bool(answer.has("ended") || reply.items().iter().any(|x| text.lacks(x))));
        r.set("reply", reply.clone());
        if line["limit"].number().is_some_and(|most: u64| reply.items().len() as u64 > most) {
            return (becomes(r, "no", "the reply is over the limit"), &[]);
        }
        if handed {
            let share = answer["share"].text();
            if share.len() != 64 || !is_hex(share) || hex(&tagged(&[&unhex(share)], 36)) != line["hand"].text() {
                return (becomes(r, "no", "the share doesn't fit its hand"), &[]);
            } else if heard && old["reply"] != *reply || !r.has("ending") {
                return (becomes(r, "no", "the reply isn't the one given before, or runs past a control token"), &[]);
            }
            r.set("seed", self.seed(line, share));
        }
        match &answer["proofs"] {
            Null if is(old, "yes") || is(old, "unchecked") => (old.clone(), &[]),
            Null => (becomes(r, lacking, &format!("the proof {waits}")), &[]),
            List(proofs) if is(old, "yes") || is(old, "unchecked") => (old.clone(), proofs),
            List(proofs) => (becomes(r, lacking, &format!("the proof {waits}")), proofs),
            _ => (becomes(r, "no", "the receipt is malformed"), &[]),
        }
    }

    /// For requests that the client lists itself, with one batch: the receipts come in their order.
    fn listed(&self, asked: &[Value]) -> Result<Vec<Value>, Stop> {
        let (given, mut answers) = (self.records("given/own/batches/0/receipts"), vec![]);
        let mut left = given.iter().cloned();
        let known = |x: &(String, Value)| {
            "prompt reply seed temperature stops limit number extra shared chat hand mine share".split(' ').any(|key| key == x.0)
        };
        if let Some(x) = asked.iter().flat_map(Value::entries).find(|x| !known(x)) {
            return Err(Unchecked(format!("no proof speaks of the key {:?} in your own requests", x.0)));
        }
        let most = self.top.0["rooms"][self.room.trim_end_matches('.')].number();
        let fits = |r: &Value| most.is_none_or(|most| r["prompt"].len() + r["reply"].len() <= most);
        let apart = |r: &Value| !fits(r) && self.book(r).is_some(); // It belongs in another room's batch.
        let more = |r: &Value| {
            (!r.has("limit") || r["limit"].number() >= Some(r["reply"].len() as u64))
                && (!r.has("stops") || self.shape.takes(&r["stops"]))
                && (apart(r) || self.shape.pieces(r).map_or(fits(r), |all| !all.is_empty()))
        };
        let typed = |r: &Value| {
            r["seed"].text().len() == 64
                && is_hex(r["seed"].text())
                && r["temperature"].number::<u32>().is_some()
                && more(r)
                && (!r.has("hand") || r["seed"].text() == self.seed(r, r["share"].text()))
        };
        if let Some(i) = asked.iter().position(|r| !typed(r)).or(asked.is_empty().then_some(0)) {
            return Err(Unchecked(format!(
                "line {} of your own requests is malformed (a seed has 64 small hex digits), or this key can't take it",
                i + 1
            )));
        }
        for r in asked {
            let here = |r: &Value| given.iter().any(|x| ["prompt", "reply", "seed"].iter().all(|key| x[key] == r[key]));
            let whole = || vec![0; (given.len() >= asked.len() || here(r) && !apart(r)) as usize];
            let pieces =
                self.shape.pieces(r).map_or_else(whole, |all| (0..all.len()).filter(|&k| here(&all[k])).collect());
            let place = |mut x: Value, k| {
                matches!(x, Object(_)).then(|| (x.set("batch", "0"), x.set("piece", Number(k as i64)), x).2)
            };
            let proofs = pieces.into_iter().filter_map(|k| left.next().map(|x| place(x, k).unwrap_or_default()));
            let [reply, share] = ["reply", "share"].map(|x| (x, r[x].clone()));
            answers.push(Value::of([reply, share, ("proofs", List(proofs.collect()))]));
        }
        match (left.next(), asked.iter().position(|r| self.shape.pieces(r).is_some())) {
            (None, _) => Ok(answers),
            (_, Some(i)) => Err(Unchecked(format!(
                "a receipt is left over, and this key can't prove line {} of your own requests",
                i + 1
            ))),
            _ => Err(No("there are more receipts than requests".into())),
        }
    }

    pub fn client(&mut self) -> Result<usize, Stop> {
        let said = self.replies();
        if let Err(No(_)) = said {
            self.end(&self.names(&self.records("requests")), 1);
        }
        said
    }

    fn replies(&mut self) -> Result<usize, Stop> {
        let bytes = self
            .text("text/bytes")
            .lines()
            .filter_map(|x| x.split_once(' '))
            .map(|x| (x.1.parse().unwrap(), x.0))
            .collect();
        let text =
            Text { form: Value::read(self.text("text/chat.json")).unwrap_or_default(), bytes, tree: OnceCell::new() };
        let (folders, plain) = (self.case["folders"].items(), self.has("requests"));
        let mut asks = Vec::from_iter(
            self.below("asked").into_iter().map(|x| (x.rsplit('.').next().unwrap(), format!("asked/{x}"))),
        );
        asks.extend(plain.then_some(("own", "requests".into())));
        let listed = self.records("requests");
        let names = self.names(&listed);
        let [pins, ask, replies] = &names;
        let (notes, start) = (self.text("asks").lines(), format!("taken {ask} "));
        let here = notes.clone().any(|x| x.starts_with("asked ") && x.ends_with(&format!(" {pins} {ask}")));
        let taken = notes.clone().find_map(|x| x.strip_prefix(&start)).filter(|_| here);
        if plain && taken.is_some_and(|x| x != replies) {
            return Err(No("the replies aren't those that were taken first".into()));
        }
        let own = !plain || taken.is_some();
        (!own).then(|| self.mark("tokens, seed and limit as given"));
        let drawn = !plain || listed.iter().any(|r| r.has("hand"));
        if drawn && self.shapes().iter().any(|x| x.0["rooted"] == Bool(true)) && !self.pins.has("root") {
            return Err(Unchecked("seeds follow the root's commitment, which isn't given".into()));
        }
        if !plain && self.pins["salt"].text().len() < 32 {
            return Err(Unchecked("this home has no secret salt for the rule".into()));
        }
        if self.shapes().iter().any(|x| x.size("judge") > 0) {
            return Err(Unchecked("this key is a judge's, which scores no reply".into()));
        }
        let given = |ask: &str| folders.contains(&ask.into());
        if asks.iter().filter(|x| given(x.0)).count() != folders.len() {
            return Err(Unchecked("each folder must be named as another ask of this home".into()));
        }
        // The open group has all asks behind the last one that was closed.
        let closed =
            Vec::from_iter(asks.iter().filter_map(|x| self.noted(&format!("closed {} ", x.0)).map(String::from)));
        let open = asks.iter().rposition(|x| self.noted(&format!("closed {} ", x.0)).is_some()).map_or(0, |i| i + 1);
        let stays = Vec::from_iter([1, 4].into_iter().filter(|&x| {
            closed.iter().any(|word| word == WORDS[x]) || !plain && self.notes.contains(["false board", "alarm"][x / 4])
        }));
        if open == asks.len() {
            self.why = Some(format!("no ask is open; closed groups: {}", tally(closed.into_iter())));
            return Ok(worst(stays.into_iter().chain([3])));
        }
        let given = |ask: &str| given(ask) && asks[open..].iter().any(|x| x.0 == ask);

        folders
            .iter()
            .filter(|x| !given(x.text()))
            .for_each(|x| self.say(format!("{x} is of a closed group, and isn't read.")));
        let (mut found, mut batches) = (vec![], BTreeMap::<_, (String, Vec<Job>)>::new());
        let (roomy, tells) = (!self.rooms.is_empty(), self.shapes().iter().any(|x| x.reveals()));
        for (a, (ask, file)) in asks.iter().enumerate() {
            let (asked, (olds, next), mut rows) = (self.records(file), self.checked(ask), vec![]);
            if let Some(i) = asked.iter().position(|x| x["prompt"].numbers::<u32>().is_none()) {
                return Err(Unchecked(format!(
                    "line {} of your own {file} has no prompt in tokens, or isn't one line of JSON with whole numbers",
                    i + 1
                )));
            }
            if given(ask) && olds.iter().any(|r| r["by"].text() == "earlier") {
                return Err(Unchecked("this ask is an earlier home's".into()));
            }
            let replies = if given(ask) { format!("given/{ask}/replies") } else { "".into() };
            let told = plain.then(|| self.text("given/own/batches/0/room").trim()); // One batch has one room.
            told.map(|x| self.enter(x)).transpose()?;
            let over = |r: &Value| r["prompt"].len() + r["reply"].len() > self.shape.size("most");
            let claimed = self.records("given/own/batches/0/receipts").len() >= asked.len();
            if plain && roomy && claimed && asked.iter().any(|r| over(r) && self.book(r).is_some()) {
                return Err(No("the batch isn't under the request's length key".into()));
            }
            let answers = if plain { self.listed(&asked)? } else { self.records(&replies) };
            for (i, line) in asked.iter().enumerate() {
                let (silent, old) =
                    (if self.has(&replies) { Null } else { Object(vec![]) }, olds.get(i).unwrap_or(&Null));
                let booked = self.book(line).or(self.rooms.last().filter(|_| plain).map(|x| x.0)).unwrap_or_default();
                let mut room = told.filter(|_| roomy).unwrap_or(booked);
                (!self.seats(line, booked, room)).then(|| self.mark(PICKED));
                let stays = !given(ask) && *old != Null && !is(old, "pending");
                (self.enter(room).is_ok() || stays)
                    .then_some(())
                    .ok_or(Unchecked("no length key holds a request of this home".into()))?;
                let (mut r, proofs) = if stays {
                    (old.clone(), &[][..])
                } else {
                    self.claim(&text, line, answers.get(i).unwrap_or(&silent), old)
                };
                if let [x] = proofs
                    && let Ok(folder) = self.folder(ask, x["batch"].text())
                    && let seat = self.text(&format!("{folder}/room")).trim()
                    && self.seats(&r, booked, seat)
                {
                    (room, _) = (seat, self.enter(seat)?);
                }
                let pieces = if proofs.is_empty() { None } else { self.shape.pieces(&r) };
                for x in proofs {
                    let piece = x["piece"].number().unwrap_or(0);
                    let own = pieces.as_ref().map_or(Some(&r).filter(|_| proofs.len() == 1 && piece == 0), |all| {
                        all.get(usize::try_from(piece).ok()?).filter(|_| proofs.len() <= all.len())
                    });
                    let (Some(request), Ok(folder)) =
                        (own.and_then(|own| with_receipt(own, x, self.shape.reveals())), self.folder(ask, x["batch"].text()))
                    else {
                        r = becomes(r, "no", "the receipt is malformed or lacks bits, or its batch has more than plain files");
                        break;
                    };
                    if roomy && !["", room].contains(&self.text(&format!("{folder}/room")).trim()) {
                        r = becomes(r, "no", "the batch isn't under the request's length key");
                        break;
                    }
                    let seen = pieces.is_none() || r["seen"].items().contains(&Number(piece as i64 + 1));
                    let whole = self.has(&format!("{folder}/proof"))
                        && (self.shape.size("spans") == 1 || self.has(&format!("{folder}/layout")));
                    let moved = |x: &(&str, &Shape)| self.seats(&r, booked, x.0) && sized(&request, x.1.places()); // Only the batch tells its key.
                    if whole && !sized(&request, self.shape.places()) && (self.has(&format!("{folder}/room")) || !self.rooms.iter().any(moved)) {
                        r = becomes(r, "no", "the receipt is malformed");
                        break;
                    }
                    let told = |x: &Value| x["piece"].number() == Some(piece + 1);
                    let news = request.has("bits") && !self.counted(&r)["told"].items().iter().any(told);
                    if whole && (news || !(seen && is(&self.counted(&r), "yes"))) {
                        let name = if self.shape.0["judges"].entries().is_empty() && x["batch"].text().len() == 64 {
                            x["batch"].text()
                        } else {
                            &folder
                        }
                        .to_string();
                        r = if is(&r, "yes") { r } else { becomes(r, "unchecked", "its check didn't end") };
                        batches.entry((name, room)).or_insert((folder, vec![])).1.push(Job {
                            row: (a, i),
                            piece,
                            request,
                        });
                    }
                }
                pieces.map(|all| r.set("pieces", Number(all.len() as i64)));
                r.set("ask", ask);
                roomy.then(|| r.set("room", booked)); // Groups and bars go by the own record.
                (!proofs.is_empty()).then(|| r.set("seat", if room == booked { Null } else { room.into() }));
                rows.push(if given(ask) { r } else { bare(&r) });
            }
            let new = given(ask) && rows != olds;
            if new && self.answers.is_empty() {
                crate::tell("keep", &format!("checked/{ask}.{next:06}"), lines(&rows)); // The replies are fixed from now on.
            }
            found.push((rows, next + new as usize));
        }
        let (mut broken, mut cut) = (false, false);
        self.sampled = batches.values().map(|x| x.1.iter().map(|job| self.drawn(&job.request)).sum()).collect();
        for ((_, room), (folder, jobs)) in &batches {
            self.enter(room)?;
            let said = self
                .check(folder, &Vec::from_iter(jobs.iter().map(|x| x.request.clone())))
                .and_then(|(yes, others)| Ok((self.hits(&yes, &others)?, yes)))
                .map_err(|stop| self.stopped(stop));
            for (k, job) in jobs.iter().enumerate() {
                let r = &mut found[job.row.0].0[job.row.1];
                match &said {
                    _ if is(r, "no") => {}
                    Ok((hits, yes)) if yes.taken[k] => {
                        if is(r, "yes") && !is(&self.counted(r), "yes") {
                            (r.set("seen", Null), r.set("batches", Null), r.set("told", Null)); // Other verifiers saw those pieces.
                        }
                        let own = yes.firsts.iter().zip(hits).find(|x| Some(*x.0) == job.request["number"].number());
                        let piece = Number(job.piece as i64 + 1);
                        let kept = is(r, "yes") && r["seen"].items().contains(&piece); // Only the bits are new.
                        if let Some((i, hits)) = own.filter(|_| !kept || r["batches"].items().contains(&(&yes.batch).into())) {
                            let unmet = if yes.unmet.contains(i) { ", too long or strange for a judge: a hit" } else { "" };
                            let hits = (hits.join(", ") + unmet).into();
                            let new = Value::of([("piece", piece), ("hits", hits), ("at", format!("{}, request {i}", yes.batch).into()), ("lean", self.case["klv"].clone()), ("proved", self.proved.clone())]);
                            let old = r["told"].items().iter().filter(|x| x["piece"] != new["piece"]);
                            r.set("told", List(old.chain([&new]).cloned().collect()));
                        }
                        if kept {
                            continue;
                        }
                        let with = |list: &Value, x: Value| {
                            List(list.items().iter().filter(|y| **y != x).chain([&x]).cloned().collect())
                        };
                        r.set(
                            "batches",
                            with(if r.has("pieces") { &r["batches"] } else { &Null }, (&yes.batch).into()),
                        );
                        r.set("seen", with(&r["seen"], Number(job.piece as i64 + 1)));
                        r.set("score", if r.has("pieces") { Null } else { job.request["score"].clone() });
                        r.set("lean", self.case["klv"].clone());
                        r.set("proved", self.proved.clone());
                        r.set("toy", if self.toy { Bool(true) } else { Null });
                        r.set("build", &self.build);
                        r.set("state", "yes");
                    }
                    Ok(_) => *r = becomes(r.clone(), "no", "Lean refuses it"),
                    Err(("unchecked", _)) if is(r, "yes") => broken |= job.request.has("bits"),
                    Err((_, why)) if is(r, "yes") && r.has("score") && cut_short(why) => cut = true, // The kept score stays.
                    Err((state, why)) => *r = becomes(r.clone(), state, why),
                }
                is(r, "no").then(|| r.set("score", Null));
                r.set("word", word(r));
            }
        }
        if !self.asked.is_empty() {
            return Err(Wait);
        }
        for r in found.iter_mut().flat_map(|x| &mut x.0).filter(|r| r["by"].text() != "earlier") {
            r.set("unlisted", if self.most(r) > self.edge + 1 { Bool(true) } else { Null }); // The edge may have moved.
            r.has("word").then(|| r.set("word", word(r)));
        }

        let (mut codes, mut whole) = (vec![], vec![]);
        let looks = !self.flag("take_padded") && !text.bytes.is_empty();
        let least = |r: &Value| if looks { Number(text.least(r["reply"].items()) as i64) } else { Null };
        let (past, mut missed) = (Vec::from_iter(found[..open].iter().flat_map(|x| &x.0)), vec![]);
        for ((ask, file), (rows, next)) in asks.iter().zip(&found).skip(open) {
            let first = whole.len();
            whole.extend(rows.iter().map(|r| self.counted(&bare(r))));
            whole[first..].iter_mut().filter(|_| self.flag("exact")).for_each(|r| r.set("exact", Bool(true)));
            whole[first..].iter_mut().filter(|_| self.unvouched()).for_each(|r| r.set("unvouched", Bool(true)));
            let spelled = |r: &&mut Value| is(r, "yes") && r.has("score") && r["by"].text() != "earlier";
            whole[first..].iter_mut().filter(spelled).for_each(|r| r.set("least", least(r)));
            if given(ask) {
                let changed = batches.values().flat_map(|x| &x.1).any(|job| asks[job.row.0].0 == *ask);
                self.last.extend(changed.then(|| ["keep".into(), format!("checked/{ask}.{next:06}"), lines(rows)]));
                (folders.len() > 1 && !self.flag("brief")).then(|| self.say(format!("{file}")));
                for (r, number) in whole[first..].iter().zip(1..).filter(|_| self.case["brief"] != Bool(true)) {
                    let room = if roomy { format!("; length key {}", r["room"].text()) } else { "".into() };
                    let room = if r.has("seat") { format!("{room}, proved under {}", r["seat"].text()) } else { room };
                    let bits = if tells && is(r, "yes") { bits(r) } else { "".into() };
                    self.say(format!("line {number}: {}, {}{room}{bits}", r["state"].text(), word(r)));
                    r["told"].items().iter().filter(|_| self.case["show"] == Bool(true)).for_each(|x| self.say(format!("  {}", x["at"].text())));
                    self.flag("show").then(|| self.say(format!("  {}", text.shown(r))));
                }
            }
            if rows.iter().filter(|r| !r.has("probe")).count() >= 30 && asks.len() > open + 1 {
                let name = file.split_once('.').map_or(&**file, |x| x.1);
                codes.push(self.part(name, &whole[first..]));
                missed.extend((![0, 5].contains(codes.last().unwrap())).then_some(name));
            }
        }
        let alone = codes.iter().filter(|&&x| x != 5).count();
        codes.push(self.group(&past, &whole, least));
        if open > 0 {
            codes.push(self.pooled(&past, &whole));
            let own = Vec::from_iter(past.iter().copied().filter(|r| r["by"].text() != "earlier"));
            (own.len() < past.len()).then(|| codes.push(self.pooled(&own, &whole))); // Earlier homes cover for nothing.
            self.marks.extend(closed.iter().any(|x| x != WORDS[0]).then_some("not every closed group"));
            self.say(format!("Closed groups: {}", tally(closed.into_iter())));
        }
        codes.push(self.remarks(&past, &whole));
        if !text.form.has("stops") && whole.iter().any(|r| !r.has("stops")) {
            self.say("Lines without stops have no end token.".into());
        }
        let lacking = whole.iter().filter(|r| tells && untold(r)).count();
        let hits = whole.iter().filter(|r| is(r, "yes")).flat_map(|r| r["told"].items()).flat_map(|x| x["hits"].text().split(", "));
        tells.then(|| self.say(format!("{lacking} replies lack bits that are due. Set bits, which bar no pass: {}", tally(hits.map(String::from)))));
        let why = |state| whole.iter().find(|r| is(r, state)).map(word);
        self.why = why("no")
            .or(stays.contains(&1).then_some("a closed group ended so, or the board was false".into()))
            .or(self.why.take())
            .or(why("unchecked"));
        stays.contains(&4).then(|| self.say("An alarm rang earlier.".into()));
        (!missed.is_empty())
            .then(|| self.say(format!("{} of {alone} asks didn't pass alone: {}", missed.len(), missed.join(", "))));
        let picked = |r: &Value| r["temperature"].number() > Some(0u32) && {
            let exact = crate::rule::reply(r).0.starts_with("exact");
            !(own && r.has("hand") && (exact || !text.bytes.is_empty()))
        };
        let picked = plain && whole.iter().any(picked);
        self.marks.extend(picked.then_some(SAMPLED));
        let (halted, rang) = (self.halted(given), codes.contains(&4) || self.marks.contains(&RANG));
        let earlier = if plain { self.retries(&names) * drawn as usize } else { 0 };
        if earlier > 0 {
            self.say("An earlier ask under this model's commitment, whoever served it, ended in a no or an alarm.".into());
            self.why = self.why.take().or(Some("an earlier ask ended so".into()));
        }
        let code = worst(codes.into_iter().chain(stays).chain([
            2 * lacking.min(1),
            2 * [PICKED, SAMPLED].iter().any(|x| self.marks.contains(x)) as usize,
            3 * (broken || self.marks.contains(&OTHERWISE)) as usize,
            halted,
            cut as usize,
        ]));
        if plain && (code == 1 || code != 3 && code != 5 && !picked) {
            let stays = if code == 1 { whole.iter().any(refused) } else { code != 4 || self.alike.contains_key("rings") };
            self.end(&names, if stays { code } else { 2 });
        }
        let code = worst([code, earlier]);
        if !asks.iter().any(|x| given(x.0)) && (code % 6 == 0 || code == 5 && self.flag("close")) {
            return Err(Unchecked("no folder of an open ask was given".into()));
        }
        if self.flag("close") && code == 3 && !whole.iter().all(|r| self.due(r)) {
            self.say("Without a verdict the group closes only once all its lines are overdue.".into());
        } else if self.flag("close") {
            let word = if code == 3 || code == 5 || code == 1 && halted != 1 && !whole.iter().any(refused) {
                WORDS[2 + 2 * rang as usize]
            } else {
                WORDS[code]
            };
            self.last.push(["add".into(), "notes".into(), format!("closed {} {word}", asks.last().unwrap().0)]);
            self.say(format!("The group is closed as {word}."));
        }
        Ok(code)
    }
}
