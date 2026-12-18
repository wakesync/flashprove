// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The provider's tool, verifier/. With --toy or --unkept check.py lends it for what the verifier has no programs for.
use crate::proofs::{STACKS, after, head_of, id, named, outermost, scored};
use crate::shape::Shape;
use crate::value::*;
use crate::{Road, Stop, Stop::*, joined, lines};
use std::collections::BTreeSet;

impl Road {
    pub fn thin(&mut self, program: &str, proof: &str, more: &[String], given: &str) -> Result<&'static str, Stop> {
        if !self.lent {
            return Err(Unchecked(format!("the verifier lacks programs for {program}: run/call.py HOME lean, or run/lean.py accept, takes listed ones; toys and --unkept want ./build.sh verifier")));
        }
        let (file, misfit) = (self.program(program), Unchecked(format!("{program} is a link in another's place, or names a digest; key and verifier don't fit")));
        if self.has(&file) && Some(head_of(&file)).is_some_and(|x| x.len() >> 22 > 0 || !outermost(&x, "plan").is_empty()) {
            return Err(misfit);
        }
        let words = [&[file, proof.into()], more, &vec!["--toy".into(); self.toy as usize]].concat();
        let (code, said) = self.ask("thin", words, given)?;
        let last = said.lines().last().unwrap_or("nothing");
        let why = format!("of {} the verifier says {last}", proof.rsplit('/').next().unwrap());
        match code {
            // The tool holds a proof's first byte to the header link.
            0 if last.starts_with("YES") => (crate::host::start_of(proof, 1) == [program.ends_with("link") as u8]).then_some(said).ok_or(misfit),
            1 if [
                "unknown key",
                "header is malformed",
                "bad kind or size",
                " instruction ",
                "other late circuits",
                "the index record",
            ]
            .iter()
            .any(|x| last.contains(x)) =>
            {
                Err(Unchecked(why + "; key and verifier don't fit"))
            }
            1 if last.starts_with("NO: ") => Err(No(why)),
            _ if last
                .split_once("cannot read given/")
                .is_some_and(|x| !self.has(&format!("given/{}", x.1.split([':', ' ']).next().unwrap()))) =>
            {
                Err(No(why))
            }
            _ => Err(Unchecked(why)),
        }
    }

    /// 'wanted' is the ID, and perhaps the head's digest. A yes is kept.
    pub fn once(&mut self, program: &str, proof: &str, stack: &str, wanted: &str) -> Result<(), Stop> {
        let note = format!("{} {} ", self.grounds, self.program(program));
        if self.noted(&(note.clone() + wanted)).is_none() {
            let alike = self.alike.get(&(note.clone() + wanted)).copied();
            let said = if alike == Some(true) { Err(Wait) } else { self.thin(program, proof, &[], "") };
            self.alike.entry(note.clone() + wanted).or_insert(matches!(said, Err(Wait))); // Batches on one copy share a link.
            self.note(note.clone() + named(said?, stack));
        }
        let name = proof.rsplit('/').next().unwrap();
        self.noted(&(note + wanted)).map(drop).ok_or(No(format!("{name} is about other commitments")))
    }

    /// The format holds for an ID, and a tie only for its head.
    fn tie(&mut self, [name, first, link]: [&str; 3], folder: &str, stack: &str, wanted: &str) -> Result<(), Stop> {
        let (head, proof) = (self.head(folder, name), self.kept(folder, &format!("{name}.proof")));
        let format = self.once(first, &proof, stack, if head == proof { wanted } else { id(wanted) });
        joined([format, if head == proof { Ok(()) } else { self.once(link, &head, stack, wanted) }])
    }

    fn heads(&self, folder: &str, heads: [String; 2], names: [&str; 2]) -> Vec<String> {
        let words =
            |i: usize| [("--head", heads[i].clone()), ("--names", self.kept(folder, &format!("{}.names", names[i])))];
        (0..2)
            .flat_map(|i| words(i).map(|(key, file)| [key.into(), format!("{}={file}", STACKS[i][0])]))
            .flatten()
            .collect()
    }

    pub fn tool_twin(&mut self, folder: &str, ids: [&str; 2]) -> Result<(), Stop> {
        let note = format!("{} {}twin {}", self.grounds, self.room, ids.join(" "));
        if self.noted(&note).is_none() {
            let first = self.kept(folder, "weights.proof");
            let heads = self.heads(folder, [first.clone(), self.head(folder, "root")], ["twin", "root"]);
            let said = self.thin("twin", &self.kept(folder, "twin.proof"), &heads, "")?;
            let [old, new] = ["safeguard", "weights"].map(|x| named(said, x));
            ([id(old), id(new)] == ids).then_some(()).ok_or(No("the twin is about other commitments".into()))?;
            joined([
                self.tie(["root", "root", "root-link"], folder, "safeguard", old),
                self.once("ranges", &first, "weights", new),
            ])?;
            self.note(note);
        }
        Ok(())
    }

    /// Under a root alone a link is held to the ID of the commit proof.
    pub fn tool_commits(&mut self) -> Result<&'static str, Stop> {
        let [own, other] = STACKS.map(|x| {
            let first = self.kept("", &format!("{}.proof", x[0]));
            let own = if self.pins.has(x[0]) { self.pins[x[0]].text() } else { id(named(self.thin(x[1], &first, &[], "")?, x[0])) };
            self.tie(x, "", x[0], own).map(|_| own)
        });
        let id = *own.as_ref().unwrap_or(&"");
        joined([own.map(drop), other.map(drop)]).map(|_| id)
    }

    pub fn tool_judge_commits(&mut self, of: &str) -> Result<String, Stop> {
        let said = STACKS.map(|[stack, first, _]| Ok(id(named(self.thin(&format!("{of}{first}"), &format!("keep/judge.{stack}.proof"), &[], "")?, stack))));
        let ids = String::from_iter(said.iter().flatten().copied());
        joined(said.map(|x| x.map(drop))).map(|_| ids)
    }

    pub fn tool_batch(&mut self, [keep, folder, judge, of, program]: [&str; 5], shape: &Shape, requests: &[Value]) -> crate::proved::Said {
        let proved = requests.iter().map(|r| Object(r.entries()[..7 + 2 * shape.reveals() as usize].into())); // The rest is for the reading.
        let (kind, given) = match requests {
            [] => ("committed", self.without_texts("number commitment bits opening")),
            _ => ("receipts", lines(&Vec::from_iter(proved))),
        };
        let layout = (shape.size("spans") > 1).then(|| format!("{folder}/layout"));
        let mut more = self.heads(keep, STACKS.map(|x| self.head(keep, x[0])), STACKS.map(|x| x[0]));
        more.extend(
            layout.iter().flat_map(|x| ["--layout".into(), x.clone()]).chain([format!("--{kind}"), "@".into()]),
        );
        let file = self.program(&format!("{of}{program}"));
        let seal = format!("{}.seal", file.trim_end_matches(".thin")); // The index comes from the kit alone.
        if !self.has(&seal) {
            return Err(Unchecked(format!("the key lacks {seal}")));
        }
        more.extend(["--seal".into(), seal]);
        let said = self.thin(&format!("{of}{program}"), &format!("{folder}/proof"), &more, &given);
        let early = said.as_ref().map_or("", |x| x); // At a first visit all proofs are checked side by side.
        let stacks = STACKS.map(|x| named(early, x[0]));
        let pinned = |i: usize| ["", id(stacks[i])].contains(&self.pins[STACKS[i][0]].text());
        if said.is_ok()
            && if judge.is_empty() { !pinned(0) || !pinned(1) } else { self.outer(judge) != stacks.map(id) }
        {
            return Err(No("the proof is about other commitments".into()));
        }
        let tie = |i: usize| {
            self.tie(
                [STACKS[i][0], &(of.to_string() + STACKS[i][1]), &(of.to_string() + STACKS[i][2])],
                keep,
                STACKS[i][0],
                stacks[i],
            )
        };
        let (ties, said) = (joined([0, 1].map(tie)), said?);
        let scores = requests.iter().map(|r| format!("{}: {}", r["number"], scored(r)));
        let claims = if requests.is_empty() { &self.records("committed")[..] } else { requests };
        let bits = BTreeSet::from_iter(claims.iter().filter(|r| r.has("bits")).map(|r| format!("{}: bits {}", r["number"], r["bits"])));
        let told = |bits| after(said, "request ").filter(move |x| x.contains(": bits ") == bits);
        if !scores.eq(told(false)) || !bits.iter().eq(BTreeSet::from_iter(told(true))) || stacks.contains(&"") {
            return Err(Unchecked("the tool prints other scores or bits".into()));
        }
        Ok((stacks, ties.map(|_| named(said, "batch"))))
    }
}
