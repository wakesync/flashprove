// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What ties a safeguard's patterns and vocabulary to one's own copies.
use crate::shape::Shape;
use crate::value::Value;
use crate::{Road, Stop, Stop::*, digest};
use std::collections::BTreeSet;

impl Road {
    pub fn changed(&self) -> Option<String> {
        let mut sums = self.text("keep/sums").lines().filter_map(|x| x.split_once(' '));
        sums.find(|x| x.0.starts_with("keep/") && (!self.has(x.0) || crate::sum(x.0) != x.1))
            .map(|x| format!("your own {} has changed since the home was opened", x.0))
    }

    /// Public expressions run on a file of the tokens' bytes, which must be that of the own tokenizer.
    pub fn hold(&mut self) -> Result<(), Stop> {
        let (named, own) = (
            Vec::from_iter(self.shapes().iter().map(|x| x.0["token_bytes"].text())),
            self.has("text/bytes").then(|| digest(self.bytes("text/bytes"))),
        );
        if own.as_ref().is_some_and(|own| named.iter().any(|x| !["", own].contains(x))) {
            return Err(Unchecked("the patterns read other bytes than your own tokenizer's".into()));
        }
        let text = || {
            digest(&crate::unhex(
                &["tokenizer.json", "chat.json", "bytes"].map(|x| crate::sum(&format!("text/{x}"))).concat(),
            ))
        };
        if self.answers.is_empty()
            && (self.has("text/chat.json")
                || self.pins.has("text") && (!self.below("text").is_empty() || !self.flag("once") && !self.has("committed")))
            && (self.below("text").len() < 3 || text() != self.pins["text"].text())
        {
            return Err(Unchecked("your own tokenizer and chat form are missing, or don't have the given digest".into()));
        }
        (self.pins.has("text") && self.below("text").is_empty()).then(|| self.mark("the text's digest unread"));
        let reads = !self.flag("once") && self.shapes().iter().any(|x| x.reveals());
        let whole = named.contains(&"") || own.is_none();
        reads.then(|| self.mark(if whole { "the safeguard on trust" } else { "its secret parts on trust" }));
        let names = |x: &&'static Shape| {
            let others = x.0["judges"].entries().iter().map(|x| &*x.0);
            Vec::from_iter(x.0["bits"].items().iter().map(Value::text).chain(others).chain(x.0.has("policy").then_some("policy")))
        };
        for all in BTreeSet::from_iter(self.shapes().iter().map(names)).into_iter().filter(|_| reads) {
            (all.len() <= 1).then(|| self.mark("no safeguard's bit is revealed"));
            self.say(format!("revealed bits: {}", all.join(", ")));
        }
        if reads && self.shapes().iter().any(|x| !x.0["judges"].entries().is_empty()) {
            self.marks.push("the judge on trust");
        }
        Ok(())
    }
}
