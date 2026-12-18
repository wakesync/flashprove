// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The verifier (proved/README.md): which of its plans serve the key, and what it says of the proofs.
use crate::proofs::{STACKS, after, head_of, heard, id, made, named, outermost, said_bits, scored, shown, veiled};
use crate::value::*;
use crate::{Road, Stop, Stop::*, digest, hash::hash, hex, joined, lines};
use std::collections::BTreeSet;

/// The commitments, each by ID and head's digest, and the batch's name.
pub type Said = Result<([&'static str; 2], Result<&'static str, Stop>), Stop>;

impl Road {
    /// A plan's digest, the note of the file that Lean has kept, and whether it is taken on trust. None if it is neither listed nor made here, but for a toy where no tool is lent.
    fn plan(&self, name: &str) -> Option<(String, &'static str, bool)> {
        let text = self.text(&format!("fv-{name}/plan"));
        let sum = hex(&hash(text.as_bytes()));
        let row = |x: &str| x.starts_with(&format!("{sum} plan ")) && x.ends_with(&format!(" {name}"));
        let made = self.case["lowered"].items().contains(&format!("{sum} {name}").into());
        let known = (made || self.toys && !self.lent && text.lines().nth(5).is_some_and(|x| x.starts_with("build TOY ") || x.starts_with("TOY twin")) || self.text("programs.sums").lines().any(row)) && id(text) == id(self.case["fv"].text());
        known.then_some((sum, text.lines().nth(5)?, !made))
    }

    /// The name of a twin's or judge's plan beside this batch program.
    fn beside(&mut self, fact: &str, program: &str) -> String {
        let file = self.program(program);
        format!("{}.{}", self.shape.0[fact].text(), if self.has(&file) { self.summed(&file) } else { "".into() })
    }

    /// The same, if it has the indexes of these programs.
    fn indexed(&self, name: &str, of: &str, programs: &[&str]) -> Option<(String, &'static str, bool)> {
        let index = |x: String| if self.has(&self.program(&x)) { self.index_of(&x) } else { "?".into() };
        let end = String::from_iter(["o", "g", ""][3 - programs.len()..].iter().zip(programs).map(|(o, x)| format!(", {o}index {}", index(format!("{of}{x}")))));
        self.plan(name).filter(|x| x.1.ends_with(&end))
    }

    /// The digests of the plans for a batch program, and what the last line says of them. None without those for the key's indexes and spec.
    fn serves(&mut self, [name, fact]: [&str; 2]) -> Option<(String, [bool; 5])> {
        let facts = &self.shape.0;
        let mut all = vec![self.indexed(self.shape.0[fact].text(), "", &["ranges", "guard", name]).filter(|_| self.shape.reveals())?];
        let twin = if self.pins.has("root") { Some(self.beside(fact, "twin")).and_then(|x| self.plan(&x))? } else { Default::default() };
        for of in facts["judges"].entries().iter().map(|x| format!("judge-{}.", x.0)) {
            all.push(Some(self.beside("program", &format!("{of}proof"))).and_then(|x| self.indexed(&x, &of, &["ranges", "guard", "proof"]))?);
        }
        let toy = all.iter().any(|x| x.1.contains("TOY "));
        (toy || self.shape.0.has("spec")).then_some(())?;
        let text = all.iter().chain([&twin]).any(|x| x.1.split(", ").any(|x| x == "programs from the text"));
        let marks = [twin.2 || all.iter().any(|x| x.2), toy, self.untied(all[0].1).ok()? && !toy, self.pins.has("root") && self.published_root(), text];
        Some((String::from_iter(all.into_iter().chain([twin]).map(|x| x.0)), marks))
    }

    /// It needs plans for all batch programs of a key, with their twins and judges. Gives the words for the last line.
    pub fn proved_marks(&mut self) -> Result<Vec<&'static str>, Stop> {
        let (mut all, before) = (vec![], (self.shape, self.room.clone()));
        for (room, shape) in if self.rooms.is_empty() { vec![("", self.top)] } else { self.rooms.clone() } {
            self.enter(room)?;
            all.extend([["proof", "program"], ["total"; 2]].into_iter().filter(|x| shape.0.has(x[1])).map(|x| self.serves(x)));
        }
        (self.shape, self.room) = before;
        let Some(all) = Option::<Vec<_>>::from_iter(all).filter(|x| !x.is_empty()) else {
            return Ok(vec![crate::WITHOUT]); // What needs no proof is still found.
        };
        let any = |i: usize| all.iter().any(|x| x.1[i]);
        self.proved = digest(format!("{} {all:?}", self.case["fv"]).as_bytes()).into();
        let on = "with the proved verifier on all proofs";
        let more = [crate::TAKEN, "its theorem leaves out toys", "not tied to a spec by Lean", "its theorem leaves out this root's twin", "its programs written from readable/"];
        let apart = (all.len() > 1 && !self.case.has("klv")).then_some("its programs not compared here");
        let fast = self.case["fv"].text().ends_with(", with fast/").then_some("its fast build in part unproved");
        Ok([on].into_iter().chain((0..5).filter(|&i| any(i)).map(|i| more[i])).chain(apart).chain(fast).collect())
    }

    /// A stack's commit text, the digest of a batch's schedule, or a listed program's label.
    fn in_head(&mut self, file: &str, of: &str) -> String {
        let key = match of { "batch" => "texts", "safeguard" | "written" => of, _ => "model" };
        self.once_a_check(&format!("{key} {file}"), || outermost(&head_of(file), key).concat())
    }

    /// Its words behind a yes. The programs that ran must bind those of the key, for weights and safeguard, with their links, and batch.
    fn fv(&mut self, words: Vec<String>, given: &str, [start, what]: [&str; 2], binds: [&str; 3]) -> Result<&'static str, Stop> {
        let yes = if words.contains(&"toy=yes".into()) { [4, 5] } else { [0, 2] };
        let (kit, marks) = (self.below("kit"), [r#""toy":true"#, r#""uncertified":true"#]);
        let marked = || kit.iter().filter(|x| x.ends_with(".thin")).map(|x| head_of(&format!("kit/{x}"))).any(|x| marks.iter().any(|y| x.contains(y))).to_string();
        if !self.toy && (yes[0] > 0 || self.once_a_check("marked", marked) != "false") {
            return Err(Unchecked("the verifier key is a toy's or uncertified, which needs --toy".into()));
        }
        let second = if words[0] == "twin" { self.pins.has("weights") } else { words[0] == "check" };
        let lacks = words.iter().filter_map(|x| x.split_once("=given/")).find(|x| !self.has(&format!("given/{}", x.1)));
        lacks.map_or(Ok(()), |x| Err(No(format!("{} is lacking", x.1))))?;
        let (code, said) = self.ask("fv", words, given)?;
        let last = said.lines().last().unwrap_or("nothing");
        for (name, file) in ["weights", "safeguard", "batch"].into_iter().zip(binds).filter(|x| !x.1.is_empty()) {
            let [link, file] = [&file.strip_suffix("ranges").map_or(format!("{file}-link"), |x| format!("{x}link")), file].map(|x| self.program(x));
            let link = if name == "batch" { "".into() } else if self.has(&link) { self.summed(&link) } else { "?".into() };
            let (sum, text, label) = (self.summed(&file), self.in_head(&file, name), self.in_head(&file, "written"));
            let listed = |x: &str, kind| include_str!("labelled.txt").contains(&format!("\n{x} {kind} {label}\n"));
            let sum = if listed(&sum, "program") && (link.is_empty() || listed(&link, "link")) { label } else { sum + &link };
            let (frame, own) = if name == "batch" { ("".into(), sum.clone() + &text) } else { (digest(text.as_bytes()), self.text(&file.replace(".thin", ".bound")).trim().into()) };
            let ran = after(said, &format!("{name}.program binds ")).next().map(|x| x.strip_prefix(&frame).unwrap_or_default());
            if ran.map_or(code == 1 || yes.contains(&code), |x| !own.starts_with(&sum) || own.len() % 64 > 0 || x.strip_prefix(&own).is_none_or(|x| x.len() > 31)) {
                return Err(Unchecked(format!("the verifier's programs aren't those of {file}{}", if name == "batch" { "" } else { " and its link" })));
            }
        }
        let why = format!("of {what} the verifier says {last}");
        match code {
            1 if last.starts_with("NO: ") => Err(No(why)),
            _ if yes[..1 + second as usize].contains(&code) && last.starts_with(start) => Ok(said), // for rows alone, or a reply that doesn't pass
            _ => Err(Unchecked(why)),
        }
    }

    /// A check that batches share. The own files go first, so that those beside a batch can't make a visit fail, and then the first batch's.
    fn shared(&mut self, key: &str, [own, folder]: [&str; 2], what: [&str; 2], binds: [&str; 3], words: impl Fn(&Self, &str, &str) -> Vec<String>) -> Result<&'static str, Stop> {
        let first = self.first.entry(key.into()).or_insert(folder.into()).clone();
        for [a, b] in [[own, &first], [&*first; 2]].into_iter().skip((own == folder || !self.has("keep/weights.proof")) as usize) {
            if let said @ (Ok(_) | Err(Wait)) = self.fv(words(self, a, b), "", what, binds) {
                return said;
            }
        }
        self.fv(words(self, folder, folder), "", what, binds)
    }

    /// The words for plan and IDs. Empty ones stand for the proofs' own. A judge's files begin with 'of'.
    fn always(&self, mode: &str, [name, of]: [&str; 2], ids: &[&str]) -> Vec<String> {
        let (plan, note, _) = self.plan(name).unwrap();
        let mut words = vec![mode.into(), format!("fv-{name}"), format!("plan={plan}")];
        words.extend(ids.iter().zip(["", "g"]).map(|(id, g)| format!("{g}id={id}")));
        let spec = self.program(&format!("{of}proof")).replace("proof.thin", "spec");
        words.extend(self.has(&spec).then(|| format!("spec={spec}")));
        words.extend(note.starts_with("build TOY ").then(|| "toy=yes".into()));
        words
    }

    /// The same for one-time proofs, with a name. Plans with the same programs for these share a call.
    fn one_call(&mut self, mode: &str, plan: [&str; 2], ids: [&str; 2]) -> (String, Vec<String>) {
        let words = self.always(mode, plan, &ids);
        let name = format!("{:?} {:?}", Vec::from_iter(self.text(&format!("{}/plan", words[1])).lines().take(3)), &words[3..5]);
        let words = self.first.entry(name.clone()).or_insert(words.join("\n")).lines().map(String::from).collect();
        (name, words)
    }

    /// A twin shows that the weights have the rows of the root, which stands in the safeguard's place.
    pub fn twin(&mut self, folder: &str, fact: &str, own: &str) -> Result<(), Stop> {
        let root = self.pins["root"].text();
        if self.proved == Null {
            return self.tool_twin(folder, [root, own]);
        }
        let (name, mut always) = (self.beside(fact, "twin"), self.always("twin", [self.shape.0[fact].text(), ""], &[own, root]));
        always.extend([format!("beside=fv-{name}"), format!("twin={}", self.plan(&name).unwrap().0)]);
        let note = format!("twin {}", digest(format!("{} {} {always:?}", self.case["fv"], self.build).as_bytes()));
        if self.flag("once") || !self.notes.contains(&note) {
            let words = |road: &Self, once: &str, _: &str| [&always[..], &road.twin_files(once)].concat();
            self.shared(&note, ["", folder], ["TWIN: ", "the twin"], ["ranges", "root", "twin"], words)?;
            self.note(note);
        }
        Ok(())
    }

    /// The own commit proofs and links alone. Gives the ID of the weights.
    pub fn commits(&mut self) -> Result<&'static str, Stop> {
        let mut words = self.one_call("commit", [self.shape.0["program"].text(), ""], STACKS.map(|x| self.pins[x[0]].text())).1;
        words.extend(self.one_time("", "").into_iter().filter(|x| !x.ends_with(".names")));
        words.iter().any(|x| x.ends_with(".link")).then(|| self.mark("its theorem leaves out links alone"));
        let said = self.fv(words, "", ["COMMITTED: ", "the commit proofs"], ["ranges", "guard", ""])?;
        Ok(id(named(said, "weights")))
    }

    /// The same for a judge. Gives both IDs in a row.
    pub fn judge_commits(&mut self, of: &str) -> Result<String, Stop> {
        let name = self.beside("program", &format!("{of}proof"));
        self.mark("its theorem leaves out a judge's commit proofs alone");
        let words = [self.always("commit", [&name, of], &[""; 2]), vec!["weights=keep/judge.weights.proof".into(), "gweights=keep/judge.safeguard.proof".into()]];
        let said = self.fv(words.concat(), "", ["COMMITTED: ", "a judge's commit proofs"], [&format!("{of}ranges"), &format!("{of}guard"), ""])?;
        Ok(STACKS.map(|x| id(named(said, x[0]))).concat())
    }

    /// A judge's batch. 'texts' are the served requests, with those that met no batch, and 'asked' has the receipts.
    pub fn proved_judge(&mut self, [keep, folder, judge, of]: [&str; 4], asked: &[Value], texts: &[Value]) -> Said {
        let name = self.beside("program", &format!("{of}proof"));
        let (held, stacks) = self.heads_held(keep, [&name, of], self.outer(judge))?;
        let more = [format!("served=kit/{}spec", self.room), format!("name={judge}"), format!("batch={folder}/proof"), heard(asked), "requests=@".into()];
        let said = self.fv([&self.always("judge", [&name, of], &stacks.map(id))[..], &held, &more].concat(), &lines(texts), ["JUDGED", "a judge's batch"], ["", "", &format!("{of}proof")])?;
        let bit = |r: &Value| asked.iter().find(|x| x["of"] == r["number"]).is_none_or(|x| x["bits"].number::<u64>().unwrap() & 1 == 1);
        let alike = said_bits(said).eq(texts.iter().map(|r| format!("{}: YES, bit {}", r["number"], bit(r) as u8)));
        Ok((stacks, alike.then_some(named(said, "batch")).ok_or(Unchecked("the verifier prints other bits".into()))))
    }

    /// The digest of the bytes that tell one head from another: seal, copy and points.
    fn front(&mut self, file: &str) -> Result<String, Stop> {
        file.starts_with("given/").then(|| self.ask("true", vec![file.into(); 2], "")).transpose()?; // The host lays what a call names.
        Ok(if self.has(file) { self.once_a_check(&format!("front {file}"), || digest(&crate::host::start_of(file, 98))) } else { "".into() })
    }

    /// It checks the commit proofs and links of a copy once, and writes their heads. Gives the words for these, and the commitments.
    fn heads_held(&mut self, folder: &str, [name, of]: [&str; 2], ids: [&str; 2]) -> Result<([String; 2], [&'static str; 2]), Stop> {
        let (name, mut always) = self.one_call("hold", [name, of], ids);
        let files = STACKS.map(|x| self.head(folder, x[0]));
        let [a, b] = files.each_ref().map(|x| self.front(x));
        let (fronts, names) = ([a?, b?], STACKS.map(|x| self.start(&self.kept(folder, &format!("{}.names", x[0])), 64)));
        let heads = format!("heads/{}", digest(format!("{} {} {name} {} {fronts:?} {names:?}", self.case["fv"], self.grounds, self.program(&format!("{of}ranges")) + &self.program(&format!("{of}guard"))).as_bytes()));
        let mut note = format!("{heads} {} ", hex(&hash(self.bytes(&heads))));
        if self.noted(&note).is_none() {
            let same = |i: usize| files[i].ends_with(".link") || self.front(&format!("keep/{}.proof", STACKS[i][0])).is_ok_and(|x| x == fronts[i]);
            let own = if of.is_empty() && (0..2).all(same) { "" } else { folder };
            always.push(format!("heads={heads}"));
            let words = |road: &Self, once: &str, first: &str| [&always[..], &road.one_time(once, first)].concat();
            let said = self.shared(&heads, [own, folder], ["HELD: ", "commit proofs and links"], [&format!("{of}ranges"), &format!("{of}guard"), ""], words)?;
            note = format!("{heads} {} ", after(said, "held=").last().unwrap_or_default());
            self.note(note.clone() + &STACKS.map(|x| named(said, x[0])).join(","));
        }
        let (weights, guard) = self.noted(&note).unwrap().to_string().leak().split_once(',').unwrap();
        Ok(([format!("heads={heads}"), format!("held={}", note[heads.len()..].trim())], [weights, guard]))
    }

    /// How many calls fit side by side, by the megabytes that one takes in a browser.
    pub fn lanes(&self) -> usize {
        let long = self.shape.0.has("far") || self.shape.size("rows") > 8192;
        let takes = if long { 3000 } else if self.shape.0["class"] == Bool(true) { 1900 } else if self.shape.size("spans") > 1 { 700 } else { 500 };
        (self.case["memory"].number().unwrap_or(0) / takes).min(self.case["lanes"].number().unwrap_or(1)).max(1)
    }

    /// Sampled tokens cost the most (with --toy all tokens count).
    pub fn drawn(&self, r: &Value) -> usize {
        if r["temperature"] == Number(0) && !self.toy { 0 } else { r["reply"].len() }
    }

    /// A plain build has one thread, so calls side by side share a batch, such that all batches end soon. Its yes is on each request by itself.
    fn parts<'a>(&self, requests: &'a [Value]) -> Vec<&'a [Value]> {
        let (sampled, lanes, start) = (|r: &Value| self.drawn(r), self.lanes(), if self.toy { 1 } else { 1024 }); // A call's start costs as much as so many tokens.
        let (all, most) = (requests.iter().map(sampled).sum::<usize>(), self.sampled.iter().max().map_or(1, |&x| x.max(1)));
        let turns = |part: usize| self.sampled.iter().map(|x| x.div_ceil(part).max(1)).sum::<usize>().div_ceil(lanes);
        let part = (1..=lanes).map(|n| most.div_ceil(n)).min_by_key(|&x| turns(x).saturating_mul(x + start)).unwrap();
        let calls = all.div_ceil(part).min(all / start);
        let mut seen = 0;
        let ends = |r: &Value| {
            seen += sampled(r);
            seen < all && seen * calls / all > (seen - sampled(r)) * calls / all
        };
        if calls > 1 { requests.split_inclusive(ends).collect() } else { vec![requests] }
    }

    pub fn proved_batch(&mut self, [folder, fact]: [&str; 2], requests: &[Value]) -> Said {
        let program = if fact == "total" { fact } else { "proof" };
        if STACKS.iter().any(|x| self.in_head(&self.program(program), x[0]) != self.in_head(&self.program(x[1]), x[0])) {
            return Err(Unchecked("the key's programs have unlike commit texts".into()));
        }
        let plan = [self.shape.0[fact].text(), ""];
        let (held, stacks) = self.heads_held(folder, plan, STACKS.map(|x| self.pins[x[0]].text()))?;
        let mut words = [&self.always("check", plan, &stacks.map(id))[..], &held, &[format!("batch={folder}/proof"), "digest=no".into()]].concat();
        words.extend((self.shape.size("spans") > 1).then(|| format!("packed={folder}/layout")));
        let line = |r: &Value| {
            let word = if !r.has("ending") { "" } else if crate::rule::reply(r).1 { "passed" } else { "NOT PASSED" };
            format!("{}: YES, m {}, {}, {word}", r["number"], r["reply"].len(), scored(r))
        };
        let mut names = BTreeSet::new();
        let all = joined(Vec::from_iter(self.parts(requests).into_iter().map(|requests| {
            let sent = |r: &Value| lines(&[Value::of(["number", "score", "receipt", "bits", "opening"].map(|x| (x, r[x].clone())))]);
            let (kinds, given) = match requests {
                [] => (vec!["committed=@".into()], self.without_texts("number commitment bits opening")),
                _ => (vec![format!("receipts={}", made(BTreeSet::from_iter(requests.iter().map(sent)).into_iter().collect())), "requests=@".into()], lines(requests)),
            };
            let said = self.fv([&words[..], &kinds].concat(), &given, ["YES: ", "the batch"], ["", "", program])?;
            let slots = Vec::from_iter(after(said, "slot "));
            names.insert(named(said, "batch"));
            let alike = match requests {
                [] => slots.into_iter().eq(self.records("committed").iter().map(veiled)),
                _ => slots.len() == requests.len() && slots.iter().zip(requests).all(|(said, r)| said.starts_with(&line(r)) && said.ends_with(&shown(r))),
            };
            let alike = alike && names.len() == 1 && names.iter().all(|x| x.len() == 64);
            alike.then_some(()).ok_or(Unchecked("the verifier prints other names, slots, scores, bits or readings".into()))
        })));
        Ok((stacks, all.map(|_| names.pop_first().unwrap())))
    }
}
