// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Requests that are given by their commitments and bits, without texts.
use crate::value::*;
use crate::{Road, Stop, Stop::*};

impl Road {
    /// Such lines, each with these keys alone.
    pub fn without_texts(&self, keys: &str) -> String {
        let only = |r: Value| Object(keys.split(' ').map(|key| (key.into(), r[key].clone())).collect());
        crate::lines(&Vec::from_iter(self.records("committed").into_iter().map(only)))
    }

    pub fn committed(&mut self) -> Result<usize, Stop> {
        let (all, folder) = (self.records("committed"), self.folder("own", "0")?);
        let hex = |r: &Value| ["commitment", "opening"].iter().all(|x| crate::is_hex(r[x].text()));
        let good = |r: &Value| r.entries().len() == 4 && hex(r) && r["number"].number::<u32>().and(r["bits"].number::<u64>()).is_some();
        if all.is_empty() || !all.iter().all(good) {
            return Err(Unchecked("each line must have number, commitment, bits and opening alone".into()));
        }
        if std::collections::BTreeSet::from_iter(all.iter().map(|r| r["commitment"].text())).len() < all.len() {
            return Err(No("a commitment comes twice".into()));
        }
        self.enter(self.text(&format!("{folder}/room")).trim())?;
        if !self.shape.reveals() || !self.shape.0["judges"].entries().is_empty() || self.shape.size("judge") > 0 {
            return Err(Unchecked("requests without texts take a key with bits, without judges".into()));
        }
        let (yes, others) = self.check(&folder, &[])?;
        let hits = self.hits(&yes, &others)?;
        let whole = yes.bits.len() == self.shape.places();
        self.by_total(&yes.batch);
        self.say(yes.batch);
        yes.firsts.iter().zip(hits).for_each(|(i, hits)| self.say(format!("request {i}: bits: {}", hits.join(", "))));
        self.mark("bits count only where the text's holder has checked this batch at that number");
        (!whole).then(|| self.mark("not all numbers of the batch"));
        Ok(if whole { 6 } else { 2 })
    }
}
