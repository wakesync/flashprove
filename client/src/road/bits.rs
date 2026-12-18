// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The names of revealed bits, and what a folder brings beside its batches.
use crate::proofs::Yes;
use crate::value::*;
use crate::{Road, Stop, Stop::*, worst};

/// A policy's value.
fn holds(x: &Value, hits: &[&str]) -> bool {
    match x.items() {
        [] => *x == Bool(true) || hits.contains(&x.text()),
        [_, a] => !holds(a, hits),
        [op, rest @ ..] if op.text() == "and" => rest.iter().all(|a| holds(a, hits)),
        [_, rest @ ..] => rest.iter().any(|a| holds(a, hits)),
    }
}

impl Road {
    /// The folder of a batch with this name, if it has plain files alone.
    pub fn folder(&self, ask: &str, name: &str) -> Result<String, Stop> {
        let folder = format!("given/{ask}/batches/{name}");
        let plain = |name: &str| {
            (1..99).contains(&name.len()) && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-')
        };
        let odd = |x: &Value| {
            format!("{folder}/").starts_with(&format!("{}/", x.text())) || x.text().starts_with(&format!("{folder}/"))
        };
        plain(ask).then_some(()).ok_or(Unchecked("a folder's name has more than letters, digits, - and _".into()))?;
        let good = plain(name) && !self.case["odd"].items().iter().any(odd);
        good.then_some(folder).ok_or(No("a batch has a strange name, or more than plain files".into()))
    }

    /// The names of each request's hits. Lean too works out a policy on other proofs.
    pub fn hits(&mut self, yes: &Yes, others: &[(&'static str, Vec<bool>)]) -> Result<Vec<Vec<&'static str>>, Stop> {
        let (facts, text) = (&self.shape.0, format!("kit/{}spec", self.room));
        let (mut all, mut rows) = (vec![], String::new());
        for &i in &yes.firsts {
            if yes.bits[&i] >> facts["bits"].len() > 0 {
                return Err(Unchecked("the key's facts name fewer bits than its program reveals".into()));
            }
            let own = facts["bits"].items().iter().enumerate().filter(|x| yes.bits[&i] >> x.0 & 1 == 1);
            let mut hits = Vec::from_iter(own.map(|x| x.1.text()).chain(others.iter().filter(|x| x.1[i]).map(|x| x.0)));
            let policy = facts.has("policy") && holds(&facts["policy"], &hits);
            let bits = Object(others.iter().map(|x| (x.0.into(), Bool(x.1[i]))).collect());
            rows += &format!("{{\"bits\": {}, \"others\": {bits}, \"policy\": {policy}}}\n", yes.bits[&i]);
            hits.extend(policy.then_some("policy"));
            let mute = facts["bits"].len() <= 1 && others.is_empty();
            hits.extend((mute || hits.is_empty()).then_some(if mute { "the key shows no safeguard's" } else { "none set" }));
            all.push(hits);
        }
        let joins = others.iter().any(|x| facts["policy"].to_string().contains(&format!("\"{}\"", x.0)));
        if self.case.has("klv") && joins && self.has(&text) && !all.is_empty() {
            let (code, said) = self.ask("klv", vec!["policy".into(), "@".into(), format!("spec={text}")], &rows)?;
            if code != 0 || !said.lines().last().is_some_and(|x| x == format!("{} YES, 0 NO", all.len())) {
                return Err(Unchecked("Lean reads the policy otherwise".into()));
            }
        }
        Ok(all)
    }

    /// Whoever fetched a folder may have left counts there, and objections, which hold until they are set aside.
    pub fn halted(&mut self, open: impl Fn(&str) -> bool) -> usize {
        let mut code = 0;
        for ask in self.case["folders"].items().iter().map(Value::text).filter(|x| open(x)) {
            let [told, halt] = ["told", "halt"].map(|x| self.text(&format!("given/{ask}/{x}")));
            [told, halt]
                .iter()
                .filter(|x| !x.is_empty())
                .for_each(|x| self.say(format!("{ask}: {:?}", x.trim().chars().take(400).collect::<String>())));
            (!told.is_empty()).then(|| self.mark("with notes on the board"));
            if halt.lines().any(|x| x.starts_with("NO: the board's ")) && !self.has("requests") {
                self.last.push(["add", "notes", "false board"].map(String::from));
            }
            for (no, heard) in halt
                .lines()
                .map(|x| (x.starts_with("NO: "), format!("heard {ask} {}", crate::digest(x.as_bytes()))))
                .filter(|x| !self.notes.contains(&x.1))
            {
                code = worst([code, 2 - no as usize]);
                self.last.extend((self.case["close"] == Bool(true)).then(|| ["add".into(), "notes".into(), heard]));
            }
        }
        (code == 1).then(|| self.why = Some("the board is false".into()));
        self.noted("heard ").is_some().then(|| self.mark("with objections that were set aside"));
        code
    }

    /// The state and its reason. The last line gives the first reason of the worst kind.
    pub fn stopped(&mut self, stop: Stop) -> (&'static str, String) {
        let (state, why) = match stop {
            No(_) if let Some(why) = self.changed() => ("unchecked", why),
            No(why) => ("no", why),
            Unchecked(why) => ("unchecked", why),
            Wait => ("unchecked", "".into()),
        };
        if self.why.is_none() || state == "no" && self.alike.insert("no".into(), true).is_none() {
            self.why = Some(why.clone());
        }
        (state, why)
    }
}
