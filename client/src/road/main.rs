// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The client's road from files to a verdict (README.md). It runs no verifier itself: it names the calls that it
//! still needs, and its host, check.py or check.mjs, runs them and starts it again with the answers.
mod bits;
mod client;
mod committed;
mod groups;
mod hash;
mod hold;
mod host;
mod proofs;
mod proved;
mod rule;
mod shape;
mod stated;
mod tool;
mod value;

use shape::Shape;
use std::collections::{BTreeSet, HashMap};
use std::ops::Bound::*;
use value::*;

const UNKEPT: &str = "an unlisted verifier key: not shown sound until Lean keeps it";
const WITHOUT: &str = "without the proved verifier";
const TAKEN: &str = "its programs taken on trust";
/// The names of trusted digests, in code and for people.
const NAMES: [[&str; 2]; 3] = [["weights", "model"], ["safeguard", "safeguards"], ["kit", "vk"]];
/// These have a digest for each block or judge.
const WORDS: [&str; 7] =
    ["PASSED", "NO", "NOT PASSED", "NO VERDICT", "ALARM", "PENDING", "CONSISTENT, too few to judge"];

pub enum Stop {
    No(String),
    Unchecked(String),
    Wait,
}
use Stop::*;

pub struct Road {
    case: &'static Value,
    pins: &'static Value,
    shape: &'static Shape,
    /// A kit with a plan for each length has these, the shortest first. Their names stand ahead of those of their files.
    rooms: Vec<(&'static str, &'static Shape)>,
    /// The facts of such a kit.
    top: &'static Shape,
    room: String,
    /// The longest room for which the rule has bars.
    edge: usize,
    made: bool,
    /// Rooms with whole places up to this length were shown to score alike.
    tied: usize,
    files: BTreeSet<&'static str>,
    toy: bool,
    /// Whether the provider's tool may be asked.
    lent: bool,
    /// Whether toys are allowed, and the key is one.
    toys: bool,
    /// What a kept yes rests on: the verifiers and the kit.
    grounds: String,
    /// The same with the pins, for a yes on a batch.
    build: String,
    /// The verifier's build and plans, if it has them.
    proved: Value,
    /// The sampled tokens of each batch that is checked.
    sampled: Vec<usize>,
    notes: BTreeSet<String>,
    answers: HashMap<&'static str, &'static Value>,
    asked: BTreeSet<String>,
    alike: HashMap<String, bool>,
    first: HashMap<String, String>,
    /// What the host does once no call is left.
    last: Vec<[String; 3]>,
    marks: Vec<&'static str>,
    why: Option<String>,
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().flat_map(|x| [x >> 4, x & 15]).map(|x| b"0123456789abcdef"[x as usize] as char).collect()
}

fn is_hex(text: &str) -> bool {
    !text.is_empty() && hex(&unhex(text)) == text
}

fn unhex(text: &str) -> Vec<u8> {
    let digit = |c: u8| (c as char).to_digit(16).unwrap_or(0) as u8;
    text.as_bytes().as_chunks().0.iter().map(|&[a, b]| 16 * digit(a) + digit(b)).collect()
}

fn digest(bytes: &[u8]) -> String {
    hex(&hash::tagged(&[bytes], 9))
}

fn sum(name: &str) -> String {
    hex(&hash::tagged_file(host::open(name), 9).expect("the verifier key can't be read"))
}

fn turned(name: &str, from: usize) -> &str {
    NAMES.iter().find(|x| x[from] == name).map_or(name, |x| x[1 - from])
}

fn lines(all: &[Value]) -> String {
    all.iter().map(|x| format!("{x}\n")).collect()
}

/// A no counts at once, and all else once nothing waits.
fn joined(all: impl IntoIterator<Item = Result<(), Stop>>) -> Result<(), Stop> {
    all.into_iter()
        .min_by_key(|x| [matches!(x, Ok(_)), matches!(x, Err(Unchecked(_))), matches!(x, Err(Wait))])
        .unwrap_or(Ok(()))
}

fn worst(codes: impl IntoIterator<Item = usize>) -> usize {
    codes.into_iter().max_by_key(|&x| [0, 6, 3, 4, 5, 2, 1][x]).unwrap_or(2)
}

fn tally(words: impl Iterator<Item = String>) -> String {
    let mut counts: Vec<(usize, String)> = vec![];
    for word in words {
        match counts.iter_mut().find(|x| x.1 == word) {
            Some(x) => x.0 += 1,
            None => counts.push((1, word)),
        }
    }
    counts.sort_by_key(|x| !x.0);
    Vec::from_iter(counts.iter().map(|(n, word)| format!("{n} {word}"))).join("; ")
}

fn tell(kind: &str, name: &str, x: impl Into<Value>) {
    let x = x.into();
    assert!(kind != "add" || x.text().bytes().all(|c| (32..127).contains(&c)), "a name has strange signs");
    host::say(List(vec![kind.into(), name.into(), x]).to_string())
}

impl Road {
    fn has(&self, name: &str) -> bool {
        self.files.contains(name)
    }

    fn start(&self, name: &str, most: usize) -> Vec<u8> {
        if self.has(name) { host::start_of(name, most as _) } else { vec![] }
    }

    fn bytes(&self, name: &str) -> &'static [u8] {
        Box::leak(self.start(name, 1 << 30).into())
    }

    fn text(&self, name: &str) -> &'static str {
        str::from_utf8(self.bytes(name)).unwrap_or("?")
    }

    /// The names in a folder.
    fn below(&self, folder: &str) -> BTreeSet<&'static str> {
        let start = format!("{folder}/");
        self.files
            .range::<str, _>((Included(&*start), Unbounded))
            .map_while(|x| x.strip_prefix(&start)?.split('/').next())
            .collect()
    }

    fn flag(&self, key: &str) -> bool {
        self.case[key] == Bool(true)
    }

    fn say(&mut self, text: String) {
        self.last.push(["say".into(), "".into(), text]);
    }

    fn mark(&mut self, words: &'static str) {
        self.marks.extend((!self.marks.contains(&words)).then_some(words));
    }

    /// The facts of all batch programs.
    fn shapes(&self) -> Vec<&'static Shape> {
        if self.rooms.is_empty() { vec![self.top] } else { self.rooms.iter().map(|x| x.1).collect() }
    }

    fn many(&self) -> BTreeSet<String> {
        self.pins["judges"].entries().iter().map(|x| format!("judges {} {}", x.0, x.1.text())).collect()
    }

    fn noted(&self, start: &str) -> Option<&str> {
        self.notes.range(start.to_string()..).next()?.strip_prefix(start)
    }

    fn note(&mut self, line: String) {
        self.notes.insert(line.clone()).then(|| tell("add", "notes", line));
    }

    /// A verifier's exit code and words. The sign @ stands for a file with the given text.
    fn ask(&mut self, tool: &str, words: Vec<String>, given: &str) -> Result<(i64, &'static str), Stop> {
        let key = digest(format!("{tool} {words:?} {given}").as_bytes());
        if let Some(x) = self.answers.get(&*key) {
            return Ok((x["code"].number().unwrap_or(-1), x["said"].text()));
        }
        if self.asked.insert(key.clone()) {
            let words = List(
                words
                    .iter()
                    .map(|x| x.strip_suffix('@').map_or(x.clone(), |x| format!("{x}made/{key}")).into())
                    .collect(),
            );
            let lanes = Number(if tool == "fv" { self.lanes() as i64 } else { 0 });
            tell("call", &key, Value::of([("tool", tool.into()), ("words", words), ("given", given.into()), ("lanes", lanes)]));
        }
        Err(Wait)
    }

    /// The facts of the kit's batch program, or of a judge's. They must name the key's texts, as in statement/keys.py, and get the commit keys' words ahead of the layout.
    fn facts(&self, of: &str) -> Result<Shape, Stop> {
        let mut facts = Value::read(self.text(&format!("kit/{of}facts")))
            .ok_or(Unchecked("the verifier key lacks its facts".into()))?;
        if facts.has("bits") && !matches!(&facts["bits"], List(all) if all.iter().all(|x| !x.text().is_empty())) {
            return Err(Unchecked("the verifier key's facts have no names of bits".into()));
        }
        let shared = of.find("judge-").map_or("", |i| &of[i..]);
        let file = |name: &str| [of, shared].map(|x| format!("kit/{x}{name}")).into_iter().find(|x| self.has(x));
        let text = |name: &str| file(name).map_or("", |x| self.text(&x));
        if !facts.has("spec") {
            let bare = of.is_empty() && !facts["rooms"].entries().is_empty() || !facts.has("states") && ["model", "par", "spec"].iter().all(|x| file(x).is_none());
            return bare.then_some(Shape(facts)).ok_or(Unchecked("the verifier key has texts that its facts don't name".into()));
        }
        let tagged = |x: &str| Value::from(digest(format!("spec 3\n{x}").as_bytes()));
        let names = Vec::from_iter(["model", "prove", "constraints"].into_iter().filter(|x| file(x).is_some()));
        let items = || text("constraints").lines().map(|x| (x, x.trim_start().split_once(" = ").unwrap_or_default()));
        let apart = items().filter(|x| x.1.1.starts_with(char::is_uppercase)).count() > 1; // A judge's own key has it alone.
        let mut left = Vec::from_iter(items().filter(|x| apart && x.1.1.starts_with("Judge(")).map(|x| x.1.0));
        let reads = |x: &str| x.split([' ', '(', ')']).any(|x| left.contains(&x));
        items().any(|x| x.1.0 == "flag" && reads(x.1.1)).then(|| left.push("flag"));
        let served = String::from_iter(items().filter(|x| !left.contains(&x.1.0)).map(|(line, (key, x))| {
            let shown = Vec::from_iter(x.trim_matches(['[', ']']).split(", ").filter(|x| !left.contains(x))).join(", ");
            if key == "reveal" { format!("  reveal = [{shown}]\n") } else { format!("{line}\n") }
        }));
        let name = of.strip_suffix('.').filter(|_| shared.is_empty()).map_or("".into(), |x| format!("name = \"{x}\", "));
        let par = String::from_iter(text("par").lines().filter_map(|line| match line.trim_start().split_once(" = ").unwrap_or_default() {
            ("linked", _) => None,
            ("shown", _) => Some(line.replace(", roots", "") + "\n"),
            ("keys", all) => all.split("Key(").skip(1).find_map(|x| Some(format!("  keys = [Key({})]\n", x.strip_prefix(&name)?.rsplit_once(')')?.0))),
            _ => Some(format!("{line}\n")),
        }));
        let whole = String::from_iter(names.iter().map(|x| text(x)));
        let same = facts["spec"] == List(vec![digest(format!("spec 3 whole\n{whole}").as_bytes()).into(), tagged(text("par"))])
            && facts["blocks"].entries().len() == names.len()
            && names.iter().all(|x| facts["blocks"][*x] == tagged(text(x)))
            && (file("prove").is_none() || (1..100).any(|k| text("prove") == format!("prove M.V{k}\n")))
            && facts["states"] == digest(text("spec").as_bytes()).into()
            && par.contains("\n  keys = [Key(length = ")
            && text("spec") == format!("spec 3\n{whole}{par}");
        let made = par.lines().find_map(|x| x.strip_prefix("  commitment = ")).unwrap_or_default();
        let frame = |of: String, x| format!("{of}, commitment {}, generator 1, states {}, laid as ", tagged(made).text(), tagged(x).text()).into();
        if let Some(fact) = stated::odd(&facts, text("model"), text("constraints"), &par) {
            return Err(Unchecked(format!("the verifier key's fact {fact} doesn't follow from its texts")));
        }
        facts.set("proves", text("prove"));
        facts.set("framed", List(vec![frame("model".into(), text("model")), frame(format!("constraints, for {}", tagged(text("model")).text()), &served)]));
        same.then_some(Shape(facts)).ok_or(Unchecked("the verifier key has other texts than its facts name".into()))
    }

    /// The told commitments for a judge, to its weights and to its prompt.
    pub fn outer(&self, name: &str) -> [&'static str; 2] {
        ["", ".prompt"].map(|x| self.pins["judges"][&*format!("{name}{x}")].text())
    }

    /// The least room that holds prompt and limit, as in run/rooms.py. The reply counts only in own lists without a limit.
    fn book(&self, line: &Value) -> Option<&'static str> {
        let (prompt, limit) = (line["prompt"].len(), line["limit"].number().unwrap_or(line["reply"].len() as u64));
        self.rooms.iter().find(|x| Some(prompt as u64 + limit) <= self.top.0["rooms"][x.0].number()).map(|x| x.0)
    }

    /// Whether a request that was booked so may lie in this room. Among rooms that score alike a smaller one that holds the reply will do.
    fn seats(&self, r: &Value, booked: &str, room: &str) -> bool {
        let most = |name: &str| self.top.0["rooms"][name].number();
        room == booked
            || most(booked) <= Some(self.tied)
                && !r.has("booked")
                && Some(r["prompt"].len() + r["reply"].len()) <= most(room)
                && most(room) < most(booked)
    }

    fn enter(&mut self, name: &str) -> Result<(), Stop> {
        if !self.rooms.is_empty() {
            self.shape =
                self.rooms.iter().find(|x| x.0 == name).ok_or(No("the batch names no length key of the set".into()))?.1;
            self.room = format!("{name}.");
        }
        Ok(())
    }

    /// The room's program, or else the one that all rooms share.
    fn program(&self, name: &str) -> String {
        let [own, shared] = [&*self.room, ""].map(|of| format!("kit/{of}{name}.thin"));
        if self.has(&shared) && !self.has(&own) { shared } else { own }
    }

    fn once_a_check(&mut self, name: &str, new: impl Fn() -> String) -> String {
        let told = || self.answers.get(name).map_or_else(|| Some(new()).inspect(|x| tell("answer", name, x)).unwrap(), |x| x["said"].text().into());
        self.first.entry(name.into()).or_insert_with(told).clone()
    }

    fn summed(&mut self, name: &str) -> String {
        self.once_a_check(name, || sum(name))
    }

    /// As record.folder_sum.
    fn kit(&mut self) -> String {
        digest(String::from_iter(self.below("kit").into_iter().map(|x| format!("{x} {}\n", self.summed(&format!("kit/{x}"))))).as_bytes())
    }

    fn walk(&mut self) -> Result<usize, Stop> {
        let (kit, pins) = (self.kit(), self.pins);
        let plain = |c: u8| c.is_ascii_alphanumeric() || b" .-_/&@'".contains(&c); // So a name spells no marks of the last line.
        let id = |x: &Value| x.text().len() == 64 && is_hex(x.text());
        let known = |(key, x): &(String, Value)| {
            key == "salt"
                || key == "judges" && matches!(x, Object(all) if all.iter().all(|x| id(&x.1) && x.0.bytes().all(plain)))
                || key == "vouched" && (1..80).contains(&x.text().trim().len()) && x.text().bytes().all(plain)
                || ["weights", "root", "safeguard", "kit", "text"].contains(&&**key) && id(x)
        };
        if self.below("kit").iter().any(|x| !x.bytes().all(|c| c.is_ascii_graphic())) {
            return Err(Unchecked("a file of the verifier key has a strange name".into()));
        }
        if !["", &kit].contains(&pins["kit"].text()) {
            return Err(Unchecked("the verifier key doesn't have the given digest".into()));
        }
        self.shape = Box::leak(self.facts("")?.into());
        for (name, _) in self.shape.0["rooms"].entries() {
            self.rooms.push((name, Box::leak(self.facts(&format!("{name}."))?.into())));
        }
        self.top = self.shape;
        self.rooms.sort_by_key(|x| x.1.size("most"));
        let far = self.shapes().iter().filter(|x| x.0.has("far")).count();
        if far % self.shapes().len() > 0 || self.shapes().iter().any(|x| x.0["spec"] != self.shapes()[0].0["spec"]) {
            return Err(Unchecked("the verifier key's programs have two functions or specs".into()));
        }
        let rooted = pins.has("root") && self.shapes().iter().all(|x| x.0["rooted"] == Bool(true));
        let reads = self.shapes().iter().any(|x| x.reveals());
        if !(pins.has("weights") || rooted) || reads && !pins.has("safeguard") || !pins.entries().iter().all(known) {
            return Err(Unchecked("the model's commitment must be given, and the safeguards' if the key has bits, each by 64 small hex digits, a voucher by plain letters without commas or brackets, and nothing unknown".into()));
        }
        let due = self.shapes()[0].0["judges"].entries().iter().flat_map(|x| [x.0.clone(), format!("{}.prompt", x.0)]);
        if BTreeSet::from_iter(due) != pins["judges"].entries().iter().map(|x| x.0.clone()).collect() {
            return Err(Unchecked("two commitments must be given for each judge of the key, and none for another".into()));
        }
        if self.has("committed") && (["once", "close", "exact"].iter().any(|x| self.flag(x)) || self.has("requests") || self.has("asked")) {
            return Err(Unchecked("requests without texts are checked alone".into()));
        }
        if self.has("requests") && self.flag("close") {
            return Err(Unchecked("closing a group needs a HOME".into()));
        }
        let builds = format!("{}{} {kit}", self.case["road"].text(), self.case["thin"].text());
        let proved = Object(pins.entries().iter().filter(|x| x.0 != "vouched").cloned().collect());
        (self.build, self.grounds) =
            (digest(format!("{builds} {proved}").as_bytes()), format!("{builds} {}", self.toy));
        let listed = |pin: &str| include_str!("../../kits.txt").lines().find_map(|x| x.strip_prefix(pin).filter(|x| x.starts_with(' ')));
        let published = listed(&kit);
        let head = |file: &str, most| {
            Value::read(str::from_utf8(host::start_of(file, most).split(|&c| c == b'\n').next()?).ok()?)
        };
        let formats = Vec::from_iter(self.below("kit").into_iter().filter(|x| {
            x.rsplit('.').nth(1) == Some("ranges")
                && !x.contains("judge-")
                && x.ends_with(".thin")
        }));
        let toys = self.toy
            && !formats.is_empty()
            && formats.iter().all(|x| head(&format!("kit/{x}"), 1 << 22).is_some_and(|x| x["toy"] == Bool(true)));
        if !pins.has("kit") && !toys {
            let name = published.map_or("it isn't listed".into(), |x| format!("it is listed as{x}"));
            return Err(Unchecked(format!(
                "the digest of the verifier key must be given: this one has {kit}, and {name}"
            )));
        }
        (self.lent, self.toys) = (self.case.has("thin") && (toys || published.is_none()), toys);
        (published.is_none() && !toys).then(|| self.mark(UNKEPT));
        let stated = self.shapes().iter().all(|x| x.0.has("spec"));
        (!stated).then(|| self.mark("the key has no spec"));
        self.shapes().iter().any(|x| x.0["judge"].number() > Some(0)).then(|| self.mark("a judge's own key, which scores no reply"));
        let says = if stated { "; its spec says what is proved (fp spec)" } else { "; it has no spec, so only its programs say what is proved" };
        self.say(format!("verifier key {kit}{}{says}", published.unwrap_or_default()));
        if stated {
            let variant = self.shapes()[0].0["proves"].text().trim().rsplit_once(".V").map_or("".into(), |x| format!(", variant {} of its model", x.1));
            self.say(format!("spec {}{variant}", self.shapes()[0].0["spec"].items()[0].text()));
        }
        pins.entries()
            .iter()
            .filter(|x| !["salt", "kit", "vouched", "judges"].contains(&&*x.0))
            .for_each(|x| self.say(format!("{} {}{}", turned(&x.0, 0), x.1.text(), listed(x.1.text()).unwrap_or_default())));
        self.many().into_iter().for_each(|x| self.say(x));
        pins.has("vouched").then(|| self.say(format!("vouched for by {}, as you say", pins["vouched"].text())));
        let notes = self.below("kit").into_iter().filter(|x| x.rsplit('.').next() == Some("note"));
        notes.for_each(|x| {
            self.say(
                x.strip_suffix(".note").map_or("its maker notes: ".into(), |of| format!("of {of} alone its maker notes: "))
                    + self.text(&format!("kit/{x}")).trim(),
            )
        });
        self.hold()?;
        let frame = Some(self.program("ranges")).filter(|x| self.has(x)).and_then(|x| head(&x, 1 << 16));
        let rules = frame.as_ref().and_then(|x| x["form"].text().rsplit_once(", rules ")).map_or("", |x| x.1);
        let rules = rules.split(',').next().unwrap();
        let rules = if far > 0 { rules } else { rules.split(" far ").next().unwrap() };
        rules.contains(" hybrid ").then(|| self.mark("state space drops old tokens, and floors and clamps go untold"));
        rules.contains(" planes ").then(|| self.mark("approximate attention"));
        let long = self.shapes().iter().any(|x| x.size("most") > 8193);
        (long && rules.contains(" joined ")).then(|| self.mark("past 8K: faint keys weighed roughly"));
        (long && rules.contains(" dealt ")).then(|| self.mark("past 8K: faint keys weighed roughly, and old tokens may count for nothing"));
        (far > 0).then(|| self.mark("long bf16: another function of these weights than up to 8K"));
        let scores = BTreeSet::from_iter(self.shapes().iter().map(|x| x.0["score"].to_string()));
        let texts = BTreeSet::from_iter(self.shapes().iter().map(|x| format!("{} {} {}", x.0["start"], x.0["blocks"]["model"].text(), x.0["blocks"]["prove"].text())));
        let read = if toys { format!("toy {rules}") } else { Vec::from_iter(texts).join("+").trim().into() }; // Rates were read on listed models alone.
        let rules = format!("score {} {read}", Vec::from_iter(scores).join("+"));
        let of = |list: &str| list.lines().find_map(|x| x.split(" # ").next()?.split_once(' ').filter(|x| x.1 == rules)?.0.parse().ok());
        self.made = !toys && !include_str!("edges.txt").contains(&format!("score 1 {read} # "));
        self.edge = of(include_str!("edges.txt")).unwrap_or(1024 * rules.starts_with("score 1 ") as usize);
        let plain = |x: &&Shape| x.size("spans") == 1 && x.size("ahead") == 0 && x.0["judges"].entries().is_empty();
        let usual = include_str!("ties.txt").split(' ').next().unwrap();
        let seats = Some(self.top.0["seats"].text()).filter(|x| !x.is_empty()).unwrap_or(usual);
        let whole = seats == "length" && self.shapes().iter().all(plain);
        self.tied = of(include_str!("ties.txt")).filter(|_| whole).unwrap_or(0);
        if self.tied > 0 && !self.rooms.is_empty() {
            self.say(format!("seats by length: up to {} tokens a shorter key than booked may prove", self.tied));
        }
        let programs =
            Vec::from_iter(self.shapes().iter().flat_map(|x| [&x.0["program"], &x.0["total"]]).filter(|x| **x != Null));
        let kept = |kind: &str| {
            let mut homes = programs.iter().map(|x| format!("lean-{}", x.text())).filter(|x| self.has(x));
            homes.all(|x| self.has(&format!("{x}/{kind}")))
        };
        let named = |kind: &str| Vec::from_iter(self.shapes().iter().flat_map(|x| x.0[kind].entries()).map(|x| &x.0));
        let home = |of: Shape| self.has(&format!("lean-{}", of.0["program"].text()));
        let whole = (!pins.has("root") || kept("twin") || self.small_twin().is_some())
            && named("judges")
                .iter()
                .all(|x| self.rooms.is_empty() && self.facts(&format!("judge-{x}.")).is_ok_and(home));
        let lean = if !self.case.has("klv") {
            "without Lean"
        } else if self.has("klv/klt") {
            "with Lean's tool for toys"
        } else {
            "with Lean"
        };
        let lean = if whole || !self.case.has("klv") { lean } else { format!("{lean} on the batches alone").leak() };
        let one = programs.len() == 1 && self.rooms.is_empty();
        let alike = one || programs.iter().all(|x| self.case["roster"].items().contains(x));
        self.marks.extend((self.case.has("klv") && !alike).then_some("Lean hasn't compared the key's programs"));
        let taken = self.case["klv"].text().ends_with("taken");
        self.marks.extend(taken.then_some("Lean's file taken on trust"));
        let homes = !programs.is_empty() && programs.iter().all(|x| self.has(&format!("lean-{}", x.text())));
        let sound = lean == "with Lean" || toys && lean == "with Lean's tool for toys";
        let made = self.case["made"].items().iter().any(|x| x.text() == kit);
        // Alone, Lean checks commit proofs on each key's own files.
        let linked = pins.has("root") || self.has("keep/weights.link") || self.has("keep/safeguard.link");
        let further = |x: &&Shape| x.0.has("total") || !x.0["judges"].entries().is_empty();
        let plain = !linked && pins.has("weights") && pins.has("safeguard") && !self.shapes().iter().any(further);
        let alone = Some(()).filter(|_| self.flag("once") && plain && self.case.has("klv")).and_then(|_| self.files_of_keys());
        if sound && homes && made && alike && !taken && (!self.flag("once") || alone.is_some()) {
            self.marks.iter_mut().filter(|x| **x == UNKEPT).for_each(|x| *x = "an unlisted verifier key");
        } else if published.is_none()
            && (self.flag("kept") || include_str!("unkept.txt").starts_with("refused") && !toys && !self.flag("unkept"))
        {
            let way = if self.flag("once") { ", and check the commit proofs with a request's proof" } else { "" };
            let or = if self.flag("kept") { "" } else { "; --unkept checks without shown soundness" };
            return Err(Unchecked(format!(
                "this verifier key isn't listed, and wasn't both made and kept by Lean here: make it yourself (fp index --from, or run/kit.py make and run/lean.py keep){way}{or}"
            )));
        }
        match self.case["folders"].items() {
            _ if self.flag("once") && self.flag("needed") && alone.is_none() => {
                Err(Unchecked("Lean checks this key's commit proofs only with a batch".into()))
            }
            [_, ..] if self.flag("once") => Err(Unchecked("--once takes no answers or batches".into())),
            _ if self.flag("once") => {
                self.marks.push(if alone.is_some() { format!("the commit proofs alone, {lean}").leak() } else { "the commit proofs alone, without Lean" });
                self.proved_marks()?.into_iter().for_each(|x| self.mark(x));
                joined([self.first_visit(), alone.map_or(Ok(()), |x| joined(Vec::from_iter(x.iter().map(|(room, file)| self.lean_commits(room, file)))))]).map(|_| 0)
            }
            _ => {
                [lean].into_iter().chain(self.proved_marks()?).for_each(|x| self.mark(x));
                if self.has("committed") { self.committed() } else { self.client() }
            }
        }
    }
}

fn main() {
    std::panic::set_hook(Box::new(|why| {
        tell("say", "", format!("{}: {}", WORDS[3], why.payload_as_str().unwrap_or_default()));
        host::exit(3)
    }));
    host::shut();
    if host::arguments() == ["--version"] {
        return host::say(env!("CARGO_PKG_VERSION").into());
    }
    if let [file] = &host::arguments()[..] {
        host::exit((rule::trial(host::text(file)).into_iter().for_each(host::say), 0).1)
    }
    let read = |text| &*Box::leak(Value::read(text).unwrap_or_default().into());
    let case: &Value = read(host::text("case"));
    let (rooms, room, grounds, build, asked, alike, first, last, marks, why) = Default::default();
    let (files, toy) = (case["files"].items().iter().map(Value::text).collect(), case["toy"] == Bool(true));
    let notes = host::text("notes").lines().map(String::from).collect();
    let answers = host::text("answers").lines().map(read).map(|x: &Value| (x["key"].text(), x)).collect();
    let pins = read(host::text("pins")).entries().iter().map(|x| (turned(&x.0, 1).into(), x.1.clone()));
    let (pins, shape) = (read(Object(pins.collect()).to_string().leak()), &Shape(Null)); // A name twice reads as none.
    let mut road = Road {
        case,
        pins,
        shape,
        rooms,
        top: shape,
        room,
        edge: 0,
        made: false,
        tied: 0,
        files,
        toy,
        lent: false,
        toys: false,
        grounds,
        build,
        proved: Null,
        sampled: vec![],
        notes,
        answers,
        asked,
        alike,
        first,
        last,
        marks,
        why,
    };
    let code = road.walk().unwrap_or_else(|stop| match stop {
        No(why) => (road.why = Some(why), 1).1,
        Unchecked(why) => (road.why = Some(why), 3).1,
        Wait => 3,
    });
    if road.asked.is_empty() {
        road.last.retain(|x| code != 3 || x[0] != "add" || !x[2].starts_with("heard "));
        road.marks.extend(toy.then_some("toys allowed"));
        let marks = if road.marks.is_empty() { "".into() } else { format!(" ({})", road.marks.join(", ")) };
        let marks = if code % 6 == 0 { marks } else { marks.replace(" on all proofs", " on each yes") }; // Some may be missing.
        let unkept = String::from_iter([UNKEPT, TAKEN, WITHOUT].iter().filter(|x| code == 1 && road.marks.contains(x)).map(|x| format!(" ({x})")));
        let rest = road.why.take().filter(|_| code == 1 || code == 3).map_or(marks, |why| format!(": {why}{unkept}"));
        let word = match code {
            6 if road.has("committed") => "CONSISTENT, without texts",
            _ => WORDS[code],
        };
        road.say(format!("{word}{rest}"));
        road.last.iter().for_each(|[kind, name, text]| tell(kind, name, text));
    }
    host::exit(if road.asked.is_empty() { code as i32 } else { 9 })
}
