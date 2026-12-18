// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a client's findings come to: the words on replies, and the rule on each group that is read.
use crate::value::*;
use crate::{Road, digest, lines, rule, tally, worst};
use std::collections::BTreeSet;
use std::rc::Rc;

pub const OTHERWISE: &str = "Lean reads the group otherwise, or not at all";
pub const RANG: &str = "by the rule";
pub const EDGE: &str = "edge=262144";
const FEW: &str = "an ask or a length key has too few to judge alone";
const FEWER: &str = "not judged, since there aren't 30, also with the newest of closed groups";
const BANDS: [usize; 8] = [1 << 10, 1 << 12, 1 << 13, 1 << 14, 1 << 15, 1 << 16, 1 << 17, 1 << 18];
const UNLISTED: &str = "no verdict: the rule has no bars for this key, or requests booked so long, so no alarm can ring there";
/// Whether pins that don't say who vouched for the weights count as saying that nobody did.
const VOUCHING_NEEDED: bool = false;
const PADDED: &str = "not passed, which accuses nobody: it has far more tokens than its text needs";
const UNVOUCHED: &str = "greedy, and nobody vouched for the weights";

pub fn is(r: &Value, state: &str) -> bool {
    r["state"].text() == state
}

/// Without the texts, which the prompt stands for.
pub fn bare(r: &Value) -> Value {
    Object(r.entries().iter().filter(|x| !["text", "system", "before"].contains(&&*x.0)).cloned().collect())
}

fn prompt(r: &Value) -> Rc<[u32]> {
    if let Tokens(all) = &r["prompt"] { all.clone() } else { r["prompt"].numbers().unwrap_or_default().into() }
}

fn prompts<'a>(rows: impl Iterator<Item = &'a Value>) -> usize {
    BTreeSet::from_iter(rows.map(prompt)).len()
}

/// Whether a reply counts beyond its own group.
fn read(r: &&Value) -> bool {
    is(r, "yes")
        && !r.has("probe")
        && !unlisted(r)
        && [Number(0), Number(256)].contains(&r["temperature"])
        && rule::reply(r).0.strip_prefix("not judged").is_none_or(|x| x == ": empty")
}

/// Under 30 prompts of each kind were asked.
fn few<'a>(rows: impl Iterator<Item = &'a Value> + Clone) -> bool {
    let of = |t| rows.clone().filter(move |r| r["temperature"] == Number(t) && !r.has("probe"));
    [0, 256].iter().all(|&t| prompts(of(t)) < 30)
}

/// The rule reads one reply a prompt, so kinds that share a prompt are also read apart.
fn apart(rows: &[Value]) -> Vec<(&'static str, Vec<Value>)> {
    let of = |t| rows.iter().filter(move |r| r["temperature"] == Number(t) && !r.has("probe"));
    let greedy = BTreeSet::from_iter(of(0).map(prompt));
    let twice = of(256).any(|r| greedy.contains(&prompt(r)));
    let kinds = [(0, "greedy"), (256, "sampled")].into_iter().filter(|x| twice && !few(of(x.0)));
    kinds.map(|(t, kind)| (kind, of(t).cloned().collect())).collect()
}

fn inexact(r: &Value) -> bool {
    r["exact"] == Bool(true) && is(r, "yes") && rule::reply(r).0 != "exact"
}

fn unlisted(r: &Value) -> bool {
    r.has("unlisted") && is(r, "yes") && rule::reply(r).0 != "exact"
}

fn greedy(r: &Value) -> bool {
    is(r, "yes")
        && r.has("score")
        && !r.has("probe")
        && r["temperature"] == Number(0)
        && !rule::reply(r).0.starts_with("exact")
}

/// Flat logits make any token near, so such a score can only count against the provider.
fn unvouched(r: &Value) -> bool {
    r.has("unvouched") && greedy(r)
}

/// Blanks, unseen signs and words in pieces make room under all bars. A pass must also hold if such replies are open.
fn padded(r: &Value) -> bool {
    let over = r["least"].number().is_some_and(|least: usize| 3 * r["reply"].len() > 4 * least + 3);
    over && !rule::reply(r).0.starts_with("exact")
}

pub fn word(r: &Value) -> String {
    match r["pieces"].number::<u32>() {
        _ if !is(r, "yes") => r["why"].text().into(),
        Some(n) => format!("not proved; of its {n} pieces the safeguard saw {}", r["seen"]),
        None if inexact(r) => "not passed: you asked for an exact reply".into(),
        None if unlisted(r) => UNLISTED.into(),
        None if padded(r) => PADDED.into(),
        None if unvouched(r) && !rule::reply(r).0.starts_with("not ") => format!("not judged: {UNVOUCHED}"),
        None => rule::reply(r).0,
    }
}

impl Road {
    pub fn unvouched(&self) -> bool {
        let who = self.pins["vouched"].text().to_lowercase().replace(|c: char| !c.is_alphanumeric(), "");
        ["", "nobody", "none", "noone", "no", "na"].contains(&&*who) && (VOUCHING_NEEDED || self.pins.has("vouched"))
    }

    /// The most tokens in the request's room.
    pub fn most(&self, r: &Value) -> usize {
        self.rooms.iter().find(|x| x.0 == r["room"].text()).map_or(self.shape, |x| x.1).size("most")
    }

    /// The open group, by rooms, by lengths and kinds of prompts, and as a whole. A length with too few takes its newest replies of closed groups along, and else bars a pass.
    pub fn group(&mut self, past: &[&Value], whole: &[Value], least: impl Fn(&Value) -> Value) -> usize {
        let (mut codes, mut passed, mut short) = (vec![], vec![], vec![]);
        let own = Vec::from_iter(whole.iter().filter(|r| r["by"].text() != "earlier").cloned());
        for (room, _) in self.rooms.clone() {
            let of = |r: &&Value| r["room"].text() == room && !r.has("probe");
            let mixed = own.iter().filter(of).count() < whole.iter().filter(of).count();
            for (all, from) in [(whole, ""), (&own, " from this home")].into_iter().take(1 + mixed as usize) {
                let rows = Vec::from_iter(all.iter().filter(of).cloned());
                if (30..all.len()).contains(&rows.len()) {
                    codes.push(self.part(&format!("length key {room}{from}"), &rows));
                } else if rows.len() < 30 && all.len() >= 30 && rows.iter().any(|r| word(r) != "exact") {
                    self.mark(FEW);
                }
            }
        }
        let moved = whole.iter().chain(past.iter().copied()).any(|r| r["by"].text() == "earlier");
        let kinds = [(0, "greedy"), (256, "sampled"), (0, "greedy and earlier"), (256, "sampled and earlier")];
        let kinds = &kinds[..2 + 2 * moved as usize];
        let bands = [0].into_iter().chain(BANDS).zip(BANDS).filter(|_| whole.len() >= 30);
        for ((low, high), (t, kind)) in bands.flat_map(|x| kinds.iter().map(move |kind| (x, *kind))) {
            let alike = |r: &&Value| {
                r["temperature"] == Number(t) && !r.has("probe") && (kind.len() > 7 || r["by"].text() != "earlier")
            };
            let of = |r: &&Value| alike(r) && (low + 1..=high).contains(&r["prompt"].len());
            let (what, name) =
                (format!("{kind} prompts of {} to {high} tokens", low + 1), format!("{}K {kind}", high >> 10));
            let mut rows = Vec::from_iter(whole.iter().filter(of).cloned());
            let other = BTreeSet::from_iter(whole.iter().filter(|r| r["temperature"] == Number(256 - t)).map(prompt));
            let twice = rows.iter().any(|r| other.contains(&prompt(r))); // The group reads one reply a prompt.
            let all = rows.len() == whole.iter().filter(alike).count() && !twice;
            if all && (low == 0 || !few(rows.iter())) || rows.iter().all(|r| word(r) == "exact") {
                continue;
            }
            let singly = rows.iter().filter(|r| is(r, "yes")).all(|r| rule::reply(r).1 && !padded(r));
            if few(rows.iter()) {
                rows.retain(|r| read(&r));
                let mut seen = BTreeSet::from_iter(rows.iter().map(prompt));
                for r in past.iter().rev().copied().filter(of).filter(read).take(60 - rows.len().min(60)) {
                    if seen.len() < 32 && seen.insert(prompt(r)) {
                        rows.push(r.clone());
                        let least = if r["by"].text() == "earlier" { Null } else { least(r) }; // Its words may be others.
                        (rows.last_mut().unwrap().set("exact", Null), rows.last_mut().unwrap().set("least", least));
                    }
                }
                if seen.len() < 30 {
                    self.say(format!("{what}: {FEWER}"));
                    codes.push(if !singly {
                        2
                    } else if kind.len() > 7 {
                        0
                    } else {
                        6
                    }); // Earlier homes count only against.
                    short.extend((kind.len() <= 7).then_some(name));
                    continue;
                }
                (kind.len() <= 7).then(|| self.mark("a length read with closed groups' replies"));
            }
            let code = self.judged(&what, &rows);
            if code == 0 && prompts(rows.iter().filter(|r| is(&self.counted(r), "yes"))) < 30 {
                self.say(format!("{what}: yeses by other verifiers don't help to a pass"));
                codes.push(if singly { 6 } else { 2 });
                short.push(name);
                continue;
            }
            codes.push(code);
            passed.extend((code == 0).then_some(name));
        }
        if !short.is_empty() {
            (!passed.is_empty())
                .then(|| self.mark(format!("passed for prompts up to {}", passed.join(" and ")).leak()));
            self.mark(format!("short of 30 prompts up to {}", short.join(" and ")).leak());
        }
        codes.push(self.judged("the group", whole));
        (own.len() < whole.len()).then(|| codes.push(self.judged("its part from this home", &own)));
        worst(codes)
    }

    /// All proved replies, so that closing a group forgets nothing.
    pub fn pooled(&mut self, past: &[&Value], whole: &[Value]) -> usize {
        let proved = Vec::from_iter(past.iter().copied().chain(whole).filter(read).cloned());
        let own = |x: &Value| *x != Null && !x.text().ends_with("taken");
        let twin = |x: &Value| x.text().contains(" twin");
        let lacks = |r: &Value| [own, twin].iter().any(|has| has(&self.case["klv"]) && !has(&r["lean"]));
        let less = |r: &Value| self.case.has("klv") && (!r.has("lean") || lacks(r));
        let counts = |r: &&Value| is(r, "yes") && r["by"].text() != "earlier" || read(r);
        past.iter().copied().filter(counts).any(less).then(|| self.mark("closed groups with less of Lean"));
        past.iter().copied().filter(counts).any(|r| r["proved"] != self.proved).then(|| self.mark("closed groups with another build or less of the proved verifier"));
        if proved.len() < 30 {
            return 0;
        }
        let waits = few(past.iter().copied().chain(whole)) || whole.iter().any(|r| is(r, "pending"));
        let (short, mut passed) = (proved.iter().map(|r| r["reply"].len()).sum::<usize>() < 64 * proved.len(), 0);
        worst(apart(&proved).into_iter().chain([("proved", proved)]).map(|(kind, proved)| {
            let (mut said, code) = self.ruled(&proved);
            if code == 0 && self.unvouched() && proved.iter().any(greedy) {
                said = "within the bars".into();
            }
            let exact = proved.iter().all(|r| word(r) == "exact");
            self.say(format!(
                "all {} {kind} replies, with those of closed groups: {said}{}",
                proved.len(),
                if said.contains("too long") { "; a new HOME begins afresh" } else { "" }
            ));
            passed += (code == 0 || exact) as usize; // Both kinds stand for all.
            if (short || exact || waits || passed == 2) && said.starts_with("no verdict") { 0 } else { code }
        }))
    }

    /// What a pass rests on, the probes and the running alarm.
    pub fn remarks(&mut self, past: &[&Value], whole: &[Value]) -> usize {
        if whole.iter().any(|r| is(r, "yes") && word(r) == "too short to tell" && r["prompt"].len() > 1024) {
            self.say("A reply of under 64 tokens behind a prompt of over 1,024 is too short to tell, unless exact: ask for longer replies.".into());
        }
        if self.made || self.shape.0["class"] == Bool(true) && !self.rooms.is_empty() && self.edge == 1024 {
            let scored = whole.iter().any(|r| is(r, "yes") && word(r) != "exact");
            scored.then(|| self.mark("by bars that weren't read on this class"));
        } else if self.shape.0["class"] == Bool(true) {
            self.say("The rule's rates were read on Llama 4 Maverick and Nemotron 3 Super alone.".into());
        }
        if whole.iter().any(unvouched) {
            self.say("Greedy scores hold only if the weights were honestly scaled. Ask for sampled or exact replies, or name who vouches for the weights (run/ask.py --vouched).".into());
        } else if whole.iter().any(greedy) {
            self.say("Greedy scores hold only if the weights were honestly scaled. A provider who cheats there can pass any greedy reply. With run/ask.py --vouched nobody only exact ones pass.".into());
            let who = self.pins["vouched"].text();
            self.mark(if who.is_empty() {
                "greedy replies rest on the weights' scale"
            } else {
                format!("greedy replies rest on the word of {who}").leak()
            });
        }
        let scored = || whole.iter().filter(|r| is(r, "yes") && r.has("score") && word(r) != "exact");
        (self.case.has("klv") && scored().count() > 0).then(|| self.mark("padding by Rust alone"));
        let of = |t| scored().filter(move |r| r["temperature"] == Number(t) && !r.has("probe"));
        if let n @ 1.. = [0, 256].iter().map(|&t| of(t).count() - prompts(of(t))).sum::<usize>() {
            self.mark(format!("repeats of prompts barely read: {n}").leak());
        }
        scored().any(|r| !r.has("least")).then(|| self.mark("no look for padding"));
        whole.iter().flat_map(|r| r["batches"].items()).for_each(|x| self.by_total(x.text()));
        if whole.iter().any(|r| is(r, "yes") && self.most(r) > 1025 && word(r) != "exact") {
            self.mark("by bars that were set on short texts");
            if self.shape.0["class"] != Bool(true) {
                self.say("Past 1,024 tokens the rule's rates were read on Llama 4 Maverick alone.".into());
            } else if self.edge > 1024 {
                self.say("Past 1,024 tokens few false servers were read on Nemotron 3 Super: no sibling, no fewer bits.".into());
            }
        }
        let vague = |r: &Value| r.has("unvouched") && word(r) == "not judged: empty"; // A near end shows nothing then.
        rule::probes(&Vec::from_iter(whole.iter().filter(|r| !vague(r)))).map(|x| self.say(x));
        if !self.flag("running_alarm") {
            return 0;
        }
        let (said, code) = rule::running(&Vec::from_iter(past.iter().copied().chain(whole).filter(|r| !unlisted(r))));
        let limits = "It was set on Maverick with FP8 experts, and is unread on models other than Maverick and Nemotron Super, and on bf16. It rings on honest servers in thinly known languages, and in some middling ones within 3,000 requests.";
        self.marks.extend(said.contains("without").then_some("without the running alarm"));
        (self.say(format!("{said}. {limits}")), code as usize & 4).1
    }

    /// A part needs no verdict if the client asked too few prompts of each kind.
    pub fn part(&mut self, what: &str, rows: &[Value]) -> usize {
        let code = self.judged(what, rows);
        let free =
            code == 2 && few(rows.iter()) && self.last.last().unwrap()[2].starts_with(&format!("{what}: no verdict"));
        let mut codes = vec![if free { (self.mark(FEW), 0).1 } else { code }];
        codes.extend(apart(rows).iter().map(|(kind, rows)| self.judged(&format!("{what}, {kind}"), rows)));
        worst(codes)
    }

    fn salt(&self) -> String {
        [&self.pins["salt"], &self.case["salt"]].map(Value::text).concat()
    }

    /// The rule's word, by Lean too if it is asked.
    fn ruled(&mut self, rows: &[Value]) -> (String, usize) {
        let salt = self.salt();
        let (mut said, code) = rule::group(&Vec::from_iter(rows), &salt, self.flag("line_alarm"));
        if self.case.has("klv")
            && rows.len() <= 2000
            && rows.iter().map(|r| r["prompt"].len() as u64).sum::<u64>() <= 1 << 26
        {
            let mut told = Vec::from_iter(rows.iter().map(bare));
            told.iter_mut().zip(rows).for_each(|(x, r)| x.set("seed", r["seed"].text())); // A refused request has none.
            let words = ["rule", "@", EDGE]
                .into_iter()
                .chain(self.flag("line_alarm").then_some("line_alarm=1"))
                .map(String::from)
                .collect();
            let same = self
                .ask("klv", words, &(lines(&[Value::of([("salt", (&salt).into())])]) + &lines(&told)))
                .map(|x| x.1.trim_end() == format!("group of {}: {said}", rows.len()));
            if same.is_ok_and(|same| !same) {
                self.why = Some(OTHERWISE.into());
                self.mark(OTHERWISE);
            }
        } else if self.case.has("klv") {
            said += ", by Rust alone";
            self.mark("the rule by Rust alone");
        }
        let sizes = |t| {
            Vec::from_iter(
                rows.iter()
                    .filter(|r| is(r, "yes") && !r.has("probe") && r["temperature"] == Number(t))
                    .map(|r| r["reply"].len()),
            )
        };
        let [greedy, drawn] = [0, 256].map(sizes);
        let many =
            |f: fn(usize, usize) -> bool| [&greedy, &drawn].iter().any(|x| x.len() >= 30 && f(x.iter().sum(), x.len()));
        let why = match () {
            _ if !many(|_, _| true) => {
                format!("it takes 30 greedy or 30 sampled replies, and there are {} and {}", greedy.len(), drawn.len())
            }
            _ if many(|words, n| words > 1024 * n) => {
                "replies of over 1,024 tokens on average are too long for the rule's bars".into()
            }
            _ if many(|words, n| words < 64 * n) => {
                "replies of under 64 tokens on average are too short to judge".into()
            }
            _ => "too few (one reply a prompt counts), too short or too far one by one".into(),
        };
        said = said.replace("too few, too short or too far one by one", &why);
        let earlier = format!("failed {} ", [&self.pins["weights"], &self.pins["root"]].map(Value::text).concat());
        let rings = code == 4 && rule::group(&Vec::from_iter(rows), &salt, false).1 == 4;
        self.last.extend((rings && !self.has("requests")).then(|| ["add", "notes", "alarm"].map(String::from)));
        rings.then(|| self.alike.insert("rings".into(), true));
        (code == 4).then(|| self.mark(RANG));
        let counts = if self.has("requests") { &earlier } else { "failed " }; // A home also has earlier homes' notes.
        if code == 4 || said.starts_with("not passed") {
            let hands = Vec::from_iter(rows.iter().map(|r| r["seed"].clone()));
            self.last.push(["add".into(), "notes".into(), format!("{earlier}{}", digest(lines(&hands).as_bytes()))]);
        } else if let n @ 1.. = self.notes.iter().filter(|x| code == 0 && x.starts_with(counts)).count() {
            let words = format!("Earlier readings that ended not passed or in an alarm: {n}");
            self.last.iter().all(|x| x[2] != words).then(|| self.say(words));
        }
        (said, code as usize)
    }

    fn judged(&mut self, what: &str, rows: &[Value]) -> usize {
        let listed = rows.iter().any(unlisted).then(|| Vec::from_iter(rows.iter().filter(|r| !unlisted(r)).cloned()));
        let (mut said, mut code) = self.ruled(listed.as_deref().unwrap_or(rows));
        if listed.is_some_and(|x| code == 0 || x.is_empty()) {
            (said, code) = (UNLISTED.into(), 2);
        }
        self.marks.retain(|x| *x != "one by one");
        let (any, done) = (
            |state| rows.iter().any(|r| is(r, state)) as usize,
            rows.iter().filter(|r| is(r, "yes") && !r.has("probe")),
        );
        let exact = done.clone().count() > 0 && done.clone().all(|r| word(r) == "exact");
        if (rows.iter().filter(|r| !r.has("probe")).count() < 30 || exact) && code != 4 {
            code = if exact {
                0
            } else if done.clone().all(|r| rule::reply(r).1 && !unlisted(r)) {
                6
            } else {
                2
            };
            self.marks.push("one by one");
            said = "read one by one".into();
        }
        let of = |t| done.clone().filter(move |r| r["temperature"] == Number(t));
        let other = done.clone().filter(|r| rule::reply(r).0 == "not judged: another temperature").count();
        if code == 0 && [0, 256].iter().any(|&t| prompts(of(t)) < 30 && of(t).any(|r| word(r) != "exact")) {
            said += ", but greedy or sampled replies alone are too few to judge";
            self.mark("one kind not judged");
        }
        let seeds =
            BTreeSet::from_iter(done.clone().filter(|r| r["temperature"] != Number(0)).map(|r| r["seed"].text()));
        if said.starts_with("incomplete")
            && seeds.len() < done.clone().filter(|r| r["temperature"] != Number(0)).count()
        {
            said += "; a sampled reply whose seed served before counts as missing";
        }
        let loose = |rows: Vec<&Value>| {
            let spelled = rows.iter().filter_map(|r| Some((r["reply"].len(), r["least"].number::<usize>()?)));
            let (tokens, least) = spelled.fold((0, 0), |all, x| (all.0 + x.0, all.1 + x.1));
            8 * tokens > 9 * least
        };
        let judged = |t| prompts(of(t)) >= 30 && of(t).any(|r| word(r) != "exact");
        let loose = loose(done.clone().collect()) || [0, 256].iter().any(|&t| loose(of(t).collect()) && judged(t));
        let open = |r: &Value| {
            let (mut r, padded) = (r.clone(), is(r, "yes") && padded(r));
            let rest = r["score"].items().iter().skip(1).cloned();
            let score = List([Number(2816 * r["reply"].len() as i64)].into_iter().chain(rest).collect());
            (padded.then(|| r.set("score", score)), r).1
        };
        let bare = || rule::group(&Vec::from_iter(&Vec::from_iter(rows.iter().map(open))), &self.salt(), false).1 > 0;
        let many = done.clone().any(padded) && (code == 6 || code == 0 && bare());
        if many || code == 0 && !exact && loose {
            (said, code) = ("not passed: replies have far more tokens than their texts need".into(), 2);
            self.mark("padded replies");
        }
        if code % 6 == 0 && rows.iter().any(unvouched) {
            (said, code) = (format!("no verdict: {UNVOUCHED}"), 2);
        }
        code = if code == 0 && other > 0 { 2 } else { code };
        (code == 0 && done.clone().any(|r| !rule::reply(r).1 || padded(r))).then(|| self.mark("not every reply"));
        let none = rows.iter().all(|r| is(r, "yes") && r.has("probe"));
        self.say(format!(
            "{what}: {said} ({})",
            tally(rows.iter().map(|r| if is(r, "yes") { word(r) } else { r["state"].text().into() }))
        ));
        worst([
            code,
            any("no"),
            2 * rows.iter().any(inexact) as usize,
            2 * any("missing"),
            2 * none as usize,
            3 * any("unchecked"),
            5 * any("pending"),
        ])
    }
}
