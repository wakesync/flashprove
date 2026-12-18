// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines once and tie, and the stacks that a batch takes (MACHINE.md, section 5). In: heads, names and the index record.
//! From a one-time proof: the seal's root and the index. Checks: seal, sample, names and index fit. It computes the IDs.

use crate::commitments::{Salt, deal_rows, row_runs};
use crate::hash::{Digest, Tag, chain, hash, hex};
use crate::json::Json;
use crate::{Machine, read_file, start_of};

/// A head is the options, the root of the master's seal, the hash of the copy's root and, from here on, the index.
const INDEX: usize = 66;

#[derive(Clone, Copy)]
pub struct Stack {
    pub root: &'static [u8],
    pub z: &'static [u8],
    pub answers: &'static [u8],
    pub salt: Option<Salt>,
}

/// The header's key for a stack's frame, and the chain's names for its one-time proof, its link and its sample.
fn words(stack: &str) -> [&'static str; 4] {
    match stack {
        "weights" => ["model", "weights", "link", "sample"],
        "safeguard" => ["safeguard", "safeguard", "link2", "sample2"],
        "index" => ["index", "index", "index", "sample3"],
        _ => reject!("there is no stack {stack}"),
    }
}

impl Machine {
    pub fn frame(&self, stack: &str) -> &'static [u8] {
        self.header.get(words(stack)[0]).map_or("", Json::plain_text).as_bytes()
    }

    /// A stack's rows, by the first line of this kind that names it.
    fn height(&self, op: &str, stack: &str) -> usize {
        let line = self.lines.iter().find(|line| line.op == op && line.json["stack"].text() == stack);
        let line = &line.unwrap_or_else(|| reject!("{stack} has no {op}")).json;
        self.memory.cards * line["total"].size()
    }

    /// The stack's ID and its head's hash, which are printed beside a yes.
    fn identify(&mut self, stack: &'static str, head: &[u8]) -> [Digest; 2] {
        let hashes = [hash(&[self.frame(stack), &head[2..34]], Tag::Id), hash(&[head], Tag::File)];
        self.ids.insert(stack, hashes);
        hashes
    }

    pub fn described(&self) -> &'static [u8] {
        self.header.get("described").map_or(self.frame("index"), |x| x.plain_text().as_bytes())
    }

    pub fn once(&mut self, line: &Json) {
        let name = line["stack"].text();
        let ([_, first, link, sampling], frame) = (words(name), self.frame(name));
        if name == "index" {
            let file = read_file(&self.options.files[0]);
            let lines = &file[file.iter().position(|&x| x == b'\n').map_or(0, |i| i + 1)..];
            let digest = |x: &[u8]| hex(&hash(&[x], Tag::File));
            let taped = self.header.get("taped").map_or("none".into(), |x| digest(x.to_string().as_bytes()));
            let frame = self.described();
            let named = frame.starts_with(format!("taped as {taped}; ").as_bytes());
            ensure!(
                named && frame.ends_with(format!(", laid as {}", digest(lines)).as_bytes()),
                "the description names another index"
            );
            let id = self.statement(name);
            return self.transcript.begin(first, &[&id[..32]]);
        }
        let rows = self.height("tie", name);
        let [_, index, salt, root, z, answers] =
            [64, 32 * (1 + rows), 32, 32, 32, 32 * rows].map(|n| self.transcript.read(n));
        let head = &self.transcript.proof[..INDEX + index.len()];
        ensure!(line.or("bound", false), "the challenges are not bound to the program");
        let kind = if self.header.or("link", false) { link } else { first };
        let (plan, public) = (self.plan(), self.header.get("index").map_or(vec![], |_| self.statement("index")));
        self.transcript.begin(kind, &[plan.as_bytes(), &public, frame, &head[..INDEX]]);

        let sample = hash(&[&chain(&[0; 32], sampling, &[root, frame]), &[0; 8]], Tag::Sample);
        let blind = crate::transcript::is_blind();
        ensure!(blind || sample == z, "the first table's sample is not that of its root");
        ensure!(
            blind || hash(&[root, z, answers, salt, &[0; 6]], Tag::Leaf) == head[2..34],
            "the inner digest does not fit its root"
        );
        self.identify(name, head);
        self.stacks.insert(format!("master/{name}"), Stack { root, z, answers, salt: Some(Salt::Master) });
        self.index = Some((name, index));
    }

    pub fn tie(&mut self, line: &Json) {
        let total = line["total"].size();
        let answers = self.transcript.receive_bytes(32 * self.memory.cards * total);
        crate::tape::sent(answers);
        let z = [0, 1].map(|point| self.memory.shared(&line["z"], 2).get(point).0.to_le_bytes());
        let index = [z.as_flattened(), answers].concat();
        ensure!(
            crate::transcript::is_blind() || self.index == Some((line["stack"].text(), &index)),
            "the head has another index"
        );
        deal_rows(answers.chunks(answers.len() / 2), &(0..total), &row_runs(&self.memory, line, "in", 2 * total));
    }

    /// Reads the index record, which is the caller's own file, and returns ID and sample.
    fn seal(&mut self) -> Vec<u8> {
        let beside = self.options.beside("seal");
        let kept = self.header.or("toy", false) && !std::path::Path::new(&beside).exists();
        let usual = if kept { format!("{}/index.seal", self.options.keep) } else { beside };
        let (seal, frame) = (read_file(self.options.seal.as_ref().unwrap_or(&usual)), self.frame("index"));
        let fits = |n| if self.header.or("link", false) { n >= 64 } else { n == 64 + 32 * self.height("given", "index") };
        assert!(fits(seal.len()), "the index record has another length"); // A link opens nothing.
        let (root, (z, answers)) = (&seal[..32], seal[32..].split_at(32));
        let sample = hash(&[&chain(&[0; 32], words("index")[3], &[root, frame]), &[0; 8]], Tag::Sample);
        assert!(sample == z || crate::transcript::is_blind(), "the index record does not fit its description");
        self.stacks.insert("index".into(), Stack { root, z, answers, salt: None });
        let file = hash(&[seal], Tag::File);
        let id = hash(&[frame, &file], Tag::Id);
        self.ids.insert("index", [id, file]);
        [&id, z].concat()
    }

    /// Reads a copy's head and names, and returns its statement. The index's is its ID and sample.
    pub fn statement(&mut self, name: &'static str) -> Vec<u8> {
        let public = name == "index";
        if crate::transcript::is_blind() && self.options.tape.is_some() {
            let rows = if self.header.or("link", false) { 0 } else { self.height("given", name) };
            let (z, answers) = self.transcript.proof[1 << 25..][..32 * (1 + rows)].split_at(32);
            self.stacks.insert(name.into(), Stack { root: z, z, answers, salt: (!public).then_some(Salt::Copy) });
            return vec![0; if public { 64 } else { 96 }];
        }
        if public {
            return self.seal();
        }
        let (keep, length) = (&self.options.keep, INDEX + 32 * (1 + self.height("given", name)));
        let head = start_of(self.options.heads.get(name).unwrap_or(&format!("{keep}/{name}.index")), length);
        let names = start_of(self.options.names.get(name).unwrap_or(&format!("{keep}/public/{name}.names")), 37);
        ensure!(head.len() == length && head[0] <= 1 && head[1] == 0, "the head of {name} is malformed");
        ensure!(names.len() == 36 && names[..4] == [1, 0, 0, 0], "the names of {name} are malformed");
        let root = &names[4..];
        ensure!(hash(&[root], Tag::Copy) == head[34..INDEX], "the names of {name} do not fit its head");
        let (z, answers) = head[INDEX..].split_at(32);
        self.stacks.insert(name.into(), Stack { root, z, answers, salt: Some(Salt::Copy) });
        [self.identify(name, head).as_flattened(), &hash(&[names], Tag::File)].concat()
    }
}
