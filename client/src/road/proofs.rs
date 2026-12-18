// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Which proofs a batch rests on, and what the verifiers say of them.
use crate::groups::EDGE;
use crate::shape::Shape;
use crate::value::*;
use crate::{Road, Stop, Stop::*, digest, hash::tagged, hex, joined, lines};
use std::collections::{BTreeMap, BTreeSet};

pub const STACKS: [[&str; 3]; 2] = [["weights", "ranges", "link"], ["safeguard", "guard", "guard-link"]];

/// What a yes on a batch says.
pub struct Yes {
    pub batch: String,
    /// For each request, whether all verifiers take it.
    pub taken: Vec<bool>,
    pub bits: BTreeMap<usize, u128>,
    /// The own numbers whose bits are all told.
    pub firsts: Vec<usize>,
    /// Own requests that a judge can't take.
    pub unmet: Vec<usize>,
    pub stacks: [&'static str; 2],
    index: String,
    /// Lean has kept the program without a spec of the key.
    untied: bool,
}

/// The texts under this key in the outermost object, as the verifiers read them.
pub fn outermost<'a>(head: &'a str, key: &str) -> Vec<&'a str> {
    let (mut found, mut depth, mut last, mut before, mut at) = (vec![], 0, "", b' ', 0);
    while let Some(&c) = head.as_bytes().get(at) {
        if c == b'"' {
            let mut escaped = false;
            let end = head[at + 1..].bytes().position(|c| (c == b'"' && !escaped, escaped = c == b'\\' && !escaped).0);
            let text = &head[at + 1..end.map_or(head.len(), |n| at + 1 + n)];
            if depth == 1 && before != b':' {
                last = text;
            } else if depth == 1 && last == key {
                found.push(text);
            }
            at += text.len() + 1;
        }
        depth += b"{[".contains(&c) as i32 - b"}]".contains(&c) as i32;
        before = if c.is_ascii_whitespace() { before } else { c };
        at += 1;
    }
    found
}

/// Whether the program's commit key for this stack names the key's texts.
fn names_text(head: &str, texts: &[Value], i: usize) -> bool {
    let names = |due: &Value| matches!(outermost(head, ["model", "safeguard"][i])[..], [x] if x.strip_prefix(due.text()).is_some_and(|x| x.len() == 64));
    texts.get(i).is_none_or(names)
}

pub fn head_of(file: &str) -> String {
    String::from_utf8_lossy(crate::host::start_of(file, 1 << 22).split(|&c| c == b'\n').next().unwrap()).into()
}

/// The rests of the lines that begin so.
pub fn after<'a>(said: &'a str, start: &str) -> impl Iterator<Item = &'a str> {
    said.lines().filter_map(move |line| line.strip_prefix(start))
}

/// A stack's ID and its head's digest.
pub fn named<'a>(said: &'a str, stack: &str) -> &'a str {
    after(said, &format!("{stack} ")).next().unwrap_or_default()
}

pub fn id(named: &str) -> &str {
    named.split(' ').next().unwrap()
}

pub fn scored(r: &Value) -> String {
    format!("G {}, K {}, E {}", r["score"].items()[0], r["score"].items()[1], r["score"].items()[2])
}

/// Lean has its own copy of the seal. With another one its word says nothing of the provider.
fn same_index(code: i64, said: &str, word: &str, index: &str) -> Result<(), Stop> {
    let own = id(named(said, word));
    let same = own == index || own.is_empty() && ![0, 2].contains(&code) && !said.contains(" YES, ");
    same.then_some(()).ok_or(Unchecked("Lean has kept another index than the key's; run/lean.py keep it again".into()))
}

fn ended(code: i64, last: &str) -> Stop {
    Unchecked(format!("Lean ended with code {code}: {last}; --lean off checks without it"))
}

impl Road {
    /// The batch's own file of this name, or else the client's.
    pub fn kept(&self, folder: &str, name: &str) -> String {
        Some(format!("{folder}/keep/{name}")).filter(|x| self.has(x)).unwrap_or(format!("keep/{name}"))
    }

    pub fn head(&self, folder: &str, name: &str) -> String {
        Some(self.kept(folder, &format!("{name}.link")))
            .filter(|x| self.has(x))
            .unwrap_or(self.kept(folder, &format!("{name}.proof")))
    }

    /// On a file from elsewhere Lean's no accuses nobody.
    pub fn refused(&self, why: String) -> Stop {
        if self.case["klv"].text().ends_with("taken") { Unchecked(why + ", on a file taken on trust") } else { No(why) }
    }

    pub fn published_root(&self) -> bool {
        include_str!("../../kits.txt").lines().any(|x| x.starts_with(self.pins["root"].text()))
    }

    /// Lean's small file for twins, which all rooms share. check.py gives its digest only if it fits. Its theorem leaves out roots under the published PRF key.
    pub fn small_twin(&self) -> Option<&'static str> {
        if self.published_root() {
            return None;
        }
        self.files.iter().copied().find(|x| x.starts_with("lean-") && x.ends_with("/twin.small") && self.case.has(x))
    }

    /// The same by Lean, if 'home' has a kept file for it, or else on the taken one.
    fn lean_twin(&mut self, home: &str, folder: &str, ids: [&str; 2]) -> Result<(), Stop> {
        let kept = format!("{home}/twin");
        let small = self.small_twin().filter(|_| !self.has(&kept));
        let file = small.unwrap_or(&kept);
        let sum = self.case[file].text();
        let by = digest(self.case["klv"].text().as_bytes());
        let note = format!("{} {by} {sum} {}", self.grounds, ids.join(" "));
        if self.has(file) && (self.flag("once") || self.noted(&note).is_none()) {
            let first = self.first.entry(note.clone()).or_insert(folder.into()).clone();
            let words = |road: &Self, once: &str| {
                let mut words = vec!["kept".into(), file.into(), format!("kept={sum}")];
                words.extend([format!("root={}", ids[0]), format!("own={}", ids[1])]);
                words.extend(road.twin_files(once));
                words
            };
            // As for klv, the own files go first.
            let (own, beside) = (words(self, ""), words(self, &first));
            let early = (small.is_some() && own != beside && self.has("keep")).then(|| self.ask("klo", own, ""));
            let (code, said) = match early {
                Some(said @ (Ok((0 | 2, _)) | Err(Wait))) => said,
                _ => self.ask("klo", beside, ""),
            }?;
            same_index(code, said, "oindex", &self.index_of("ranges"))?;
            let last = said.lines().last().unwrap_or_default();
            match code {
                0 | 2 if last.starts_with("YES") && (code == 0 || self.pins.has("weights")) => self.note(note), // 2 is for rows alone.
                1 if last.starts_with("NO") => return Err(self.refused(format!("Lean refuses the twin: {last}"))),
                _ => return Err(ended(code, last)),
            }
        }
        Ok(())
    }

    pub fn twin_files(&self, once: &str) -> Vec<String> {
        let files = [
            ("weights", "weights.proof"),
            ("names", "twin.names"),
            ("gweights", "root.proof"),
            ("gnames", "root.names"),
            ("glinked", "root.link"),
            ("batch", "twin.proof"),
            ("receipts", "twin.receipt"),
        ];
        let files = files.map(|(key, name)| (format!("{key}="), self.kept(once, name)));
        files.into_iter().filter(|x| self.has(&x.1)).map(|x| x.0 + &x.1).collect()
    }

    /// The digest of all that the check of a commit proof reads of the key.
    fn commit_key(&mut self, [stack, name, _]: [&str; 3]) -> Result<String, Stop> {
        let file = self.program(name);
        let start = file.rsplit_once('.').unwrap().0;
        let rest = ["thin.late", "bound", "seal"].map(|end| digest(self.bytes(&format!("{start}.{end}"))));
        let own = digest((self.summed(&file) + &rest.concat()).as_bytes());
        let named = own == self.shape.0["commit"][stack].text()
            && names_text(&head_of(&file), self.shape.0["framed"].items(), (stack != "weights") as usize);
        named.then_some(own).ok_or(Unchecked(format!("the key's facts name another commit key of {stack}")))
    }

    pub fn first_visit(&mut self) -> Result<(), Stop> {
        if !(self.pins.has("weights") || self.pins.has("root")) || !self.pins.has("safeguard") {
            return Err(Unchecked("without a batch both commitments must be given".into()));
        }
        let rooms = if self.rooms.is_empty() { vec![("", self.top)] } else { self.rooms.clone() };
        let (mut keys, mut own, mut all) = (BTreeSet::new(), "", vec![]);
        joined(Vec::from_iter(rooms.iter().map(|room| {
            self.enter(room.0)?;
            for x in STACKS {
                keys.insert(format!("commit key of {}: {}", x[0], self.commit_key(x)?));
            }
            Ok(own = if self.proved == Null { self.tool_commits() } else { self.commits() }?)
        })))?;
        keys.into_iter().for_each(|x| self.say(x));
        self.pins.has("root").then(|| self.twin("", "program", own)).transpose()?;
        for (room, (name, _)) in rooms.iter().flat_map(|x| x.1.0["judges"].entries().iter().map(|y| (x.0, y))) {
            self.enter(room)?;
            let of = format!("judge-{name}.");
            let said = if self.proved == Null { self.tool_judge_commits(&of) } else { self.judge_commits(&of) };
            let other = No(format!("the commit proofs for {name} are about other commitments"));
            all.push(said.and_then(|ids| (ids == self.outer(name).concat()).then_some(()).ok_or(other)));
        }
        joined(all)
    }

    /// By key, Lean's words for its kept file, whole or split.
    pub fn files_of_keys(&self) -> Option<Vec<(&'static str, Vec<String>)>> {
        let rooms = if self.rooms.is_empty() { vec![("", self.top)] } else { self.rooms.clone() };
        let words = |home: String| {
            let (kept, own, on) = (format!("{home}/kept"), format!("{home}/own"), &self.case[&*format!("{home}/on")]);
            if self.has(&kept) {
                return Some(vec![kept.clone(), format!("kept={}", self.case[&*kept].text())]);
            }
            let base = self.files.iter().find(|x| x.starts_with("lean-") && x.ends_with("/base") && self.case[**x] == *on)?;
            let sums = [format!("kept={}", on.text()), format!("own={own}"), format!("owned={}", self.case[&*own].text())];
            self.has(&own).then(|| [&[base.to_string()], &sums[..]].concat())
        };
        rooms.iter().map(|x| Some((x.0, words(format!("lean-{}", x.1.0["program"].text()))?))).collect()
    }

    pub fn lean_commits(&mut self, room: &str, file: &[String]) -> Result<(), Stop> {
        self.enter(room)?;
        let spec = Some(format!("kit/{}spec", self.room)).filter(|x| self.has(x));
        joined([0, 1].map(|i| {
            let stack = STACKS[i][0];
            let name = format!("{}={}", ["id", "gid"][i], id(self.pins[stack].text()));
            let mut words = [&["commit".into()], file, &[name]].concat();
            words.push(format!("weights={}", self.kept("", &format!("{stack}.proof"))));
            words.extend(spec.iter().map(|x| format!("spec={x}")));
            let (code, said) = self.ask("klv", words, "")?;
            if code < 2 {
                self.same_indexes(code, said, "")?;
            }
            said.contains(", programs from the text").then(|| self.mark("Lean's file written from readable/"));
            let last = said.lines().last().unwrap_or_default();
            match code {
                0 if last.starts_with("YES, ") => match self.untied(said)? {
                    true if self.made => Err(Unchecked("Lean has kept this key without its spec".into())),
                    true => Ok(self.mark("not tied to a spec by Lean")),
                    false => Ok(()),
                },
                1 if last.starts_with("NO") => Err(self.refused(format!("Lean refuses the commit proof of {stack}"))),
                _ => Err(ended(code, last)),
            }
        }))
    }

    /// Checks a batch, or a judge's, for these requests, or without any for those that come without texts.
    fn batch(&mut self, [keep, folder, judge]: [&str; 3], shape: &Shape, requests: &[Value], texts: &[Value]) -> Result<Yes, Stop> {
        let of = if judge.is_empty() { "".into() } else { format!("judge-{judge}.") };
        let total = self.has(&format!("{folder}/total")); // The provider says that this program proved the batch.
        if total && !shape.0.has("total") {
            return Err(No("the key has no total program".into()));
        }
        let [program, fact] = if total { ["total"; 2] } else { ["proof", "program"] };
        let file = self.program(&format!("{of}{program}"));
        if !self.has(&file) {
            return Err(Unchecked(format!("the key lacks {file}")));
        }
        let head = head_of(&file);
        if outermost(&head, "states").concat() != shape.0["states"].text() {
            return Err(Unchecked(format!("your own {file} names another spec than the key has")));
        }
        if !(0..2).all(|i| names_text(&head, shape.0["framed"].items(), i)) {
            return Err(Unchecked(format!("the commit keys in {file} name another model or other safeguards than the key has")));
        }
        if self.summed(&file) != shape.0[fact].text() {
            return Err(Unchecked(format!("the key's facts name another program than {file}")));
        }
        let (stacks, batch) = match judge {
            _ if self.proved == Null => self.tool_batch([keep, folder, judge, &of, program], shape, requests),
            "" => self.proved_batch([folder, fact], requests),
            _ => self.proved_judge([keep, folder, judge, &of], requests, texts),
        }?;
        let claims = if requests.is_empty() { &self.records("committed")[..] } else { requests };
        let bits = BTreeMap::from_iter(claims.iter().filter_map(|r| r["number"].number().zip(r["bits"].number())));
        let layout = (shape.size("spans") > 1).then(|| format!("{folder}/layout"));
        let begins = shape.firsts(layout.as_ref().map(|x| self.start(x, 4 * shape.places())));
        let mut yes = Yes {
            firsts: bits.keys().copied().filter(begins).collect(),
            batch: format!("batch {}", batch.as_ref().unwrap_or(&"")),
            taken: vec![true; requests.len()],
            bits,
            unmet: vec![],
            stacks,
            index: if self.case.has("klv") { self.index_of(&format!("{of}{program}")) } else { "".into() },
            untied: false,
        };
        let mut all = vec![batch.map(drop)];
        if judge.is_empty() {
            let home = format!("lean-{}", shape.0[fact].text());
            if self.pins.has("root") {
                all.extend([self.twin(keep, fact, id(stacks[0])), self.lean_twin(&home, keep, [self.pins["root"].text(), id(stacks[0])])]);
            }
            all.extend(
                self.case.has("klv").then(|| self.lean(&home, folder, stacks, requests, layout, &mut yes)),
            );
        }
        joined(all)?;
        Ok(yes)
    }

    /// The digest of a file that this call of Lean's verifier writes.
    fn held(&mut self, of: &str, file: &str, words: Vec<String>) -> Result<&'static str, Stop> {
        if let Some(sum) = Some(self.case[file].text()).filter(|x| !x.is_empty()) {
            return Ok(sum);
        }
        let ((code, said), (home, name)) = (self.ask("klv", words, "")?, file.split_once('/').unwrap());
        if code < 2 {
            self.same_indexes(code, said, of)?;
        }
        let sum = said.lines().last().unwrap_or_default();
        match code {
            0 if sum.len() == 64 => Ok((crate::tell("add", home, format!("{name} {sum}")), sum).1),
            1 if sum.split(':').next() == Some("NO") => {
                Err(self.refused(format!("Lean refuses a commit proof or link: {sum}")))
            }
            _ => Err(ended(code, sum)),
        }
    }

    /// Lean's verifier checks the one-time proofs and links of a copy once, and holds what batches need of them. 'home' has its files for the batch's program.
    fn lean(
        &mut self,
        home: &str,
        folder: &str,
        stacks: [&str; 2],
        requests: &[Value],
        layout: Option<String>,
        yes: &mut Yes,
    ) -> Result<(), Stop> {
        if !self.has(home) {
            return Err(Unchecked(
                "Lean has kept no file for the batch's program: keep one, or give --lean off".into(),
            ));
        }
        let (own, held) = (format!("{home}/own"), format!("{home}/held.{}", digest(stacks.join(" ").as_bytes())));
        let mut always = vec![format!("id={}", id(stacks[0])), format!("gid={}", id(stacks[1]))];
        always.extend(
            Some(format!("kit/{}spec", self.room)).filter(|x| self.has(x)).map(|x| format!("spec={x}")),
        );
        let mut sum = self.case[&*held].text();
        if sum.is_empty() {
            // Batches on one copy share this, and so do rooms whose kept files are split.
            let split = self.has(&own) && !self.has(&format!("{home}/kept"));
            let on = &self.case[&*format!("{home}/on")];
            let base = |x: &&&str| split && x.starts_with("lean-") && x.ends_with("/base") && self.case[**x] == *on;
            let kept = self
                .files
                .iter()
                .filter(base)
                .max_by_key(|x| x.starts_with(home))
                .map_or(format!("{home}/kept"), |x| x.to_string());
            // Without it the one that the home has taken serves.
            let small = |x: &&&str| !self.has(&kept) && x.starts_with("lean-") && x.ends_with("/small");
            let small = self.files.iter().find(small).copied();
            let heads = if split {
                let shared = small.unwrap_or(&kept).rsplit_once('/').unwrap().0;
                format!("{shared}/held.{}", digest(stacks.concat().as_bytes()))
            } else {
                held.clone()
            };
            let first = self.first.entry(heads.clone()).or_insert(folder.into()).clone();
            let rest = &always[..if split { 2 } else { always.len() }];
            let words = |road: &Self, once: &str| {
                let file = small.unwrap_or(&kept);
                let sum = road.case[file].text();
                let start = vec!["pair".into(), file.into(), format!("kept={sum}"), format!("hold={heads}")];
                [&start, &road.one_time(once, &first), rest].concat()
            };
            // The own files go first, so that those beside a batch can't make a visit fail.
            let (home, beside) = (words(self, ""), words(self, &first));
            let early = (small.is_some() && home != beside && self.has("keep")).then(|| self.held("", &heads, home));
            sum = match early {
                Some(said @ (Ok(_) | Err(Wait))) => said,
                _ => self.held("", &heads, beside),
            }?;
            if split {
                let words = [
                    "join".into(),
                    own.clone(),
                    heads,
                    held.clone(),
                    format!("own={}", self.case[&*own].text()),
                    format!("held={sum}"),
                ];
                let unfit = |stop| {
                    if let No(why) = stop {
                        Unchecked(format!("your own files of Lean don't fit: {why}"))
                    } else {
                        stop
                    }
                };
                sum = self.held("", &held, [&words, &always[..]].concat()).map_err(unfit)?;
            }
        }
        let mut words = vec!["pair".into(), held, format!("held={sum}"), format!("batch={folder}/proof")];
        words.extend(layout.map(|x| format!("packed={x}")));
        let (kinds, given) = match requests {
            [] => (&["committed=@"][..], self.without_texts("number bits opening")),
            _ => (&["receipts=@", "requests=@", EDGE][..], lines(requests)),
        };
        words.extend(kinds.iter().map(|x| x.to_string()));
        let (code, said) = self.ask("klv", [words, always].concat(), &given)?;
        same_index(code, said, "index", &yes.index)?;
        said.contains(", programs from the text").then(|| self.mark("Lean's file written from readable/"));
        self.same_indexes(code, said, "")?;
        if said.contains(" YES, ") || code == 0 {
            yes.untied = self.untied(said)?;
        }
        let (slots, last) = (Vec::from_iter(after(said, "slot ")), said.lines().last().unwrap_or_default());
        if let Some(why) = after(said, "NO: ").next().filter(|_| code == 1) {
            return Err(self.refused(format!("Lean refuses the batch: {why}")));
        }
        if requests.is_empty() {
            return match code {
                0 | 2 if slots.iter().copied().eq(self.records("committed").iter().map(veiled)) => Ok(()),
                1 => Err(self.refused("Lean refuses a request".into())),
                _ => Err(ended(code, last)),
            };
        }
        if ![0, 1, 2].contains(&code)
            || !last.contains(" YES, ")
            || slots.len() != requests.len()
        {
            return Err(ended(code, last));
        }
        let good =
            requests.iter().map(|r| format!("{}: YES, m {}, {}, ", r["number"], r["reply"].items().len(), scored(r)));
        yes.taken = slots.iter().zip(good).map(|(said, good)| said.starts_with(&good)).collect();
        if let (true, stop @ Unchecked(_)) = (yes.taken.contains(&false), self.refused("Lean refuses a request".into()))
        {
            return Err(stop);
        }
        if !requests.iter().zip(&slots).zip(&yes.taken).all(|((r, said), taken)| !taken || said.ends_with(&shown(r))) {
            return Err(Unchecked("the verifiers print unlike bits".into()));
        }
        let alike = |(r, said): (&Value, &&str)| {
            said.ends_with(&format!("{}, {}{}", scored(r), crate::rule::reply(r).0, shown(r)))
        };
        if !requests.iter().zip(&slots).zip(&yes.taken).all(|x| !x.1 || !x.0.0.has("ending") || alike(x.0)) {
            return Err(Unchecked("Lean reads a reply otherwise".into()));
        }
        Ok(())
    }

    /// The ID of a one-time program's index, by the key's files.
    pub fn index_of(&self, program: &str) -> String {
        let file = self.program(program);
        let head = crate::host::start_of(&file, 1 << 22);
        let head = Value::read(&String::from_utf8_lossy(head.split(|&c| c == b'\n').next().unwrap())).unwrap_or_default();
        let seal = tagged(&[self.bytes(&format!("{}.seal", file.trim_end_matches(".thin")))], 9);
        if head.has("index") { hex(&tagged(&[head["index"].text().as_bytes(), &seal], 7)) } else { "none".into() }
    }

    /// By the note of the kept file.
    pub fn untied(&self, said: &str) -> Result<bool, Stop> {
        let states = said.lines().find_map(|x| x.strip_prefix("build ")?.split(", ").nth(2)?.strip_prefix("states "));
        match self.shape.0["states"].text() {
            "" => Ok(!self.has("klv/klt")),
            own if states == Some(own) => Ok(false),
            _ => Err(Unchecked("Lean has kept the program under another spec".into())),
        }
    }

    fn same_indexes(&self, code: i64, said: &str, of: &str) -> Result<(), Stop> {
        let same = |i: usize| same_index(code, said, ["oindex", "gindex"][i], &self.index_of(&(of.to_string() + STACKS[i][1])));
        joined([0, 1].map(same))
    }

    /// Lean's words for the one-time proofs and links.
    pub fn one_time(&self, once: &str, folder: &str) -> Vec<String> {
        let files = ["", "g"].into_iter().zip(STACKS).flat_map(|(g, [stack, ..])| {
            [["weights", "proof", once], ["names", "names", folder], ["linked", "link", folder]]
                .map(|[key, end, of]| (format!("{g}{key}="), self.kept(of, &format!("{stack}.{end}"))))
        });
        files.filter(|x| self.has(&x.1)).map(|x| x.0 + &x.1).collect()
    }

    /// A judge's batches by Lean.
    fn lean_judge(
        &mut self,
        [name, folder, home, index]: [&str; 4],
        stacks: [&str; 2],
        requests: &[Value],
        asked: &[Vec<Value>],
        bits: &[bool],
    ) -> Result<(), Stop> {
        let (kept, held) = (format!("{home}/kept"), format!("{home}/held.{}", digest(stacks.join(" ").as_bytes())));
        let always = [
            format!("id={}", id(stacks[0])),
            format!("gid={}", id(stacks[1])),
            format!("spec=kit/judge-{name}.spec"),
        ];
        let first = self.first.entry(held.clone()).or_insert(folder.into()).clone();
        let words =
            ["judge".into(), kept.clone(), format!("kept={}", self.case[&*kept].text()), format!("hold={held}")];
        let sum = self.held(&format!("judge-{name}."), &held, [&words[..], &self.one_time(&first, &first), &always].concat())?;
        let line = |(k, asked): (usize, &Vec<Value>)| format!("batch={folder}/{k}/proof {}\n", heard(asked));
        let batches = String::from_iter(asked.iter().enumerate().filter(|x| !x.1.is_empty()).map(line));
        let words = [
            "judge".into(),
            held,
            format!("held={sum}"),
            format!("served=kit/{}spec", self.room),
            format!("name={name}"),
            "batches=@".into(),
            format!("requests={}", made(lines(&counted(requests)))),
        ];
        let (code, said) = self.ask("klv", [&words[..], &always].concat(), &batches)?;
        same_index(code, said, "index", index)?;
        self.same_indexes(code, said, &format!("judge-{name}."))?;
        let line = |(r, i): (&Value, usize)| format!("{i}: YES, bit {}", bits[r["number"].number::<usize>().unwrap()] as u8);
        match (code, said.lines().last().unwrap_or_default()) {
            (0, _) if said_bits(said).eq(requests.iter().zip(0..).map(line)) => Ok(()),
            (0, _) => Err(Unchecked("the verifiers print unlike bits".into())),
            (1, last) if last.contains("NO") => Err(self.refused(format!("Lean refuses the batches for {name}"))),
            (_, last) => Err(ended(code, last)),
        }
    }

    /// Checks a batch with those of its judges (ENDS.md, section 11). Gives also the judges' bits by place.
    pub fn check(&mut self, folder: &str, requests: &[Value]) -> Result<(Yes, Vec<(&'static str, Vec<bool>)>), Stop> {
        let (shape, mut bits, mut unmet) = (self.shape, vec![], false);
        let mut left = vec![];
        let (yes, mut others) = (self.batch([folder, folder, ""], shape, requests, &[]), vec![]);
        for (name, told) in shape.0["judges"].entries() {
            let (own, home) = (self.facts(&format!("judge-{name}."))?, format!("{folder}/{name}"));
            if own.0.has("far") {
                return Err(Unchecked("long bf16 is no judge".into()));
            }
            let (most, model) = (told.number().unwrap_or(0), format!("  {name} = Judge(model = file(0x{})", own.0["blocks"]["model"].text()));
            let item = |file: &str| self.text(file).lines().find(|x| x.starts_with(&model));
            let start = item("kit/constraints").and_then(|x| x.split_once(", start_token = ")?.1.split([',', ')']).next()?.parse().ok());
            if item("kit/constraints").is_none_or(|x| Some(x) != item(&format!("kit/judge-{name}.constraints"))) || start != own.0["start"].number::<u32>() {
                return Err(Unchecked(format!("the key for {name} has another spec")));
            }
            if most != own.size("most") + own.size("extra") {
                return Err(Unchecked("the judge's key reads another number of tokens".into()));
            }
            let pairs = Value::read(self.text(&format!("{home}/pairs"))).unwrap_or_default();
            let batches = Vec::from_iter(self.text(&format!("{home}/batches")).lines());
            let place = |x: &Value| {
                x.numbers().filter(|x: &Vec<usize>| x.len() == 2 && x[0] < batches.len() && x[1] < own.places())
            };
            if pairs.items().len() != shape.places()
                || batches.len() > shape.places()
                || pairs.items().iter().any(|x| *x != Null && place(x).is_none())
            {
                return Err(No(format!("the pairs for {name} don't fit the batches")));
            }
            let (mut asked, mut found, mut stacks) = (vec![vec![]; batches.len()], BTreeMap::new(), None);
            for (i, r) in requests.iter().enumerate() {
                match (
                    pairs.items().get(r["number"].number::<usize>().unwrap()).and_then(place),
                    own.judged(r, &shape.0["start"]),
                ) {
                    (Some(at), Some(r)) => {
                        let mut given =
                            self.text(&format!("{home}/{}/receipts", at[0])).lines().filter_map(Value::read);
                        let receipt = given
                            .find(|x| x["number"].number() == Some(at[1]))
                            .and_then(|x| with_receipt(&r, &x, true))
                            .filter(|x| sized(x, own.places()))
                            .filter(|x| scored(x) == "G 2816, K 1, E 0" && x["receipt"].text().get(2..10) == Some(&hex(&(at[1] as u32).to_le_bytes())));
                        let mut receipt = receipt.ok_or(No(format!("a receipt of {name} is lacking or malformed")))?;
                        receipt.set("of", Number(i as i64));
                        asked[at[0]].push(receipt);
                    }
                    (None, None) => left.extend(r["number"].number::<usize>()),
                    _ => return Err(No(format!("a request didn't meet {name}"))),
                }
            }
            for (k, asked) in asked.iter().enumerate().filter(|x| !x.1.is_empty()) {
                let met = |r: &Value| place(&pairs.items()[r["number"].number::<usize>().unwrap()]).is_none_or(|at| at[0] == k);
                let texts = Vec::from_iter(counted(requests).into_iter().zip(requests).filter(|x| met(x.1)).map(|x| x.0));
                let said = self.batch([&home, &format!("{home}/{k}"), name], &own, asked, &texts);
                let same = |x: Yes| {
                    stacks = Some((x.stacks, x.index));
                    (x.batch == batches[k])
                        .then(|| drop(found.insert(k, x.bits)))
                        .ok_or(No(format!("the batches for {name} have other names")))
                };
                others.push(said.and_then(same));
            }
            let bit = |x| place(x).and_then(|at| found.get(&at[0])?.get(&at[1])).is_none_or(|x| x & 1 == 1);
            let told = Vec::from_iter(pairs.items().iter().map(bit));
            let lean = format!("lean-{}", own.0["program"].text());
            unmet |= stacks.is_none();
            if let Some((stacks, index)) = stacks
                .filter(|_| self.has(&lean) && self.rooms.is_empty() && yes.is_ok() && others.iter().all(Result::is_ok))
            {
                others.push(self.lean_judge([name, &home, &lean, &index], stacks, requests, &asked, &told));
            }
            bits.push((&**name, told));
        }
        let (others, mut yes, name) = (joined(others), yes?, folder.rsplit('/').next().unwrap());
        let name = self.below("named").pop_first().unwrap_or(name); // without a HOME
        if name.len() == 64 && yes.batch != format!("batch {name}") {
            return Err(No("the folder has another batch's name".into()));
        }
        others?;
        yes.unmet = left;
        self.has(&format!("{folder}/total")).then(|| self.note(format!("total {}", yes.batch)));
        unmet.then(|| self.note(format!("unmet {}", yes.batch)));
        yes.untied.then(|| self.note(format!("untied {}", yes.batch)));
        Ok((yes, bits))
    }

    pub fn by_total(&mut self, batch: &str) {
        self.notes.contains(&format!("total {batch}")).then(|| self.mark("with the total program"));
        self.notes.contains(&format!("unmet {batch}")).then(|| self.mark("no verifier on texts that met no judge"));
        let untied = self.case.has("klv") && self.notes.contains(&format!("untied {batch}"));
        untied.then(|| self.mark("not tied to a spec by Lean"));
    }
}

/// For Lean, which reads the slot from the receipt.
fn counted(requests: &[Value]) -> Vec<Value> {
    let mut all = requests.to_vec();
    all.iter_mut().zip(0..).for_each(|(r, i)| r.set("number", Number(i)));
    all
}

/// The word for a judge's receipts, under the numbers that this gives.
pub fn heard(asked: &[Value]) -> String {
    let own = |r: &Value| Value::of([("number", "of"), ("receipt", "receipt"), ("bits", "bits"), ("opening", "opening")].map(|x| (x.0, r[x.1].clone())));
    format!("receipts={}", made(lines(&Vec::from_iter(asked.iter().map(own)))))
}

pub fn said_bits(said: &str) -> impl Iterator<Item = &str> {
    after(said, "request ").map(|x| x.split(", without a proof").next().unwrap())
}

/// How both verifiers end a request's line.
pub fn shown(r: &Value) -> String {
    if r.has("bits") { format!(", bits {}", r["bits"]) } else { "".into() }
}

/// Their line on a request without texts.
pub fn veiled(r: &Value) -> String {
    format!("{}: YES, bits {}, commitment {}", r["number"], r["bits"], r["commitment"].text())
}

/// A file with this text, for a call that needs several.
pub fn made(text: String) -> String {
    let key = digest(text.as_bytes());
    crate::tell("made", &key, text);
    format!("made/{key}")
}

/// The client's own request with the number, score and receipt of the provider's line, and under safeguards its bits and opening.
pub fn with_receipt(r: &Value, given: &Value, reveals: bool) -> Option<Value> {
    let whole = given["number"].number::<u32>().is_some() && given["score"].numbers::<u32>()?.len() == 3;
    let of = |x: &Value, keys: &str| Vec::from_iter(keys.split(' ').map(|key| (key.to_string(), x[key].clone())));
    let hex = |key: &str| given[key].text().len() >> 12 == 0 && crate::is_hex(given[key].text());
    let shown = !reveals || given["bits"].number::<u64>().is_some() && hex("opening");
    let keys = if reveals { "number score receipt bits opening" } else { "number score receipt" };
    let all = [of(r, "prompt reply seed temperature"), of(given, keys), of(r, "ending limit cut")].concat();
    (whole && shown && hex("receipt")).then_some(Object(all))
}

/// Whether receipt and opening have the lengths for its number among so many.
pub fn sized(r: &Value, places: usize) -> bool {
    let levels = std::iter::successors(r["number"].number().zip(Some(places)), |x: &(usize, _)| (x.1 > 1).then_some((x.0 / 2, x.1.div_ceil(2))));
    let path = 64 * levels.filter(|x| x.0 ^ 1 < x.1).count();
    r["number"].number() < Some(places) && [("receipt", 370), ("opening", 232)].iter().all(|x| !r.has(x.0) || r[x.0].text().len() == x.1 + path)
}
