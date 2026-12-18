// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The command line round fv::verifier::verify. It reads files, turns lines of JSON into clients as klv does (KL/Main.lean and
//! KL.Entry.client), and prints. Nothing here is translated or proved.
#![feature(cfg_overflow_checks)]
use fv::files::{Batch, Client, Committed, Programs, Veiled};
use fv::reading::{Ending, Own};
use fv::{byte_io::take, par::map, sections::section};
use std::collections::{BTreeSet, HashMap};

#[cfg(target_family = "wasm")]
#[macro_use]
#[path = "../web/host.rs"]
mod host;

#[cfg(not(target_family = "wasm"))]
mod host {
    pub use std::{env::args, process::exit};

    /// No other thread prints behind this line.
    pub fn last(line: &str, code: i32) -> ! {
        let _others_wait = std::io::stdout().lock();
        exit((println!("{line}"), code).1)
    }

    /// It follows no link.
    pub fn write(path: &str, bytes: &[u8]) -> std::io::Result<()> {
        let _ = std::fs::remove_file(path);
        std::io::Write::write_all(&mut std::fs::File::create_new(path)?, bytes)
    }

    /// No core file, and no tracing by the account's other programs.
    #[cfg(target_os = "linux")]
    pub fn shut() {
        // SAFETY: this is the C library's signature, and the call reads no memory.
        unsafe extern "C" {
            fn prctl(what: i32, ...) -> i32;
        }
        if unsafe { prctl(4, 0usize) } != 0 {
            crate::wrong("core files can't be turned off")
        }
    }

    pub fn size(path: &str) -> Option<u64> {
        std::fs::metadata(path).ok().filter(|m| m.is_file()).map(|m| m.len())
    }

    pub fn read(path: &str, from: u64, to: &mut [u8]) -> std::io::Result<()> {
        std::os::unix::fs::FileExt::read_exact_at(&std::fs::File::open(path)?, to, from)
    }
}

#[cfg(fast)]
#[path = "../fast/heap.rs"]
mod heap;
#[cfg(all(fast, unix))]
#[path = "../fast/cpu.rs"]
mod cpu;

const USAGE: &str = "usage: fv verify PLAN IDS ONCE BATCH
       fv hold PLAN IDS ONCE heads=FILE               checks the one-time proofs, writes their heads, and prints held=
       fv check PLAN IDS heads=FILE held=HEX BATCH    checks a batch behind such heads, and prints its name
       fv commit PLAN IDS ONCE                        checks the one-time proofs alone, without names
       fv twin PLAN IDS ONCE beside=FOLDER twin=HEX batch=FILE receipts=FILE
           checks the plan's twin, which Lower wrote as a plan, with the root in the safeguard's place. 2 is for rows alone, perhaps of some tensors
       fv judge PLAN IDS heads=FILE held=HEX served=FILE name=NAME requests=FILE [batch=FILE receipts=FILE]
           gives the bits of a judge, whose plan this is, on requests under the served spec. A receipt has its request's number
       fv sources                                     prints the checksum that a plan must begin with
PLAN    FOLDER plan=HEX [spec=FILE] [toy=yes], where Lower wrote the folder and printed plan=
IDS     id=HEX gid=HEX. Without digits hold and commit take the proof's own, and print it
ONCE    weights=FILE names=FILE gweights=FILE gnames=FILE [linked=FILE] [glinked=FILE]
BATCH   batch=FILE [packed=FILE] [receipts=FILE requests=FILE] [committed=FILE] [digest=no]; the last file has requests without their texts,
        which end 2 at best. The caller compares the printed commitments
The exit codes are klv's: 0 if all proofs are accepted and each reply passes the client's rule, 2 if they are accepted and a reply
doesn't pass, 1 if one is refused, and 3 for a wrong call or program. That honest proofs pass is only tested. The prover picks the scores, so a reply that doesn't pass may be made up.
To pass, a request needs \"stops\" or \"ending\", as for klv. The guarantee says nothing of toys: with toy=yes, 4 and 5 stand for 0 and 2.
The files behind plan= and held= are trusted, and whoever made them can have anything accepted. So take each digest from
one's own run, or from a publisher who isn't the prover.";
const ALWAYS: [&str; 5] = ["plan", "spec", "toy", "id", "gid"];
const ONCE: [&str; 6] = ["weights", "linked", "gweights", "glinked", "names", "gnames"];
const BATCH: [&str; 6] = ["batch", "packed", "receipts", "requests", "committed", "digest"];
/// The checksum of the Rust and of Lower's Lean (sh build.sh sources). The guarantee is about the two together.
const SOURCES: &str = env!("FV_SOURCES");
const _: () = assert!(usize::BITS == 64 && cfg!(overflow_checks));
const BUILD: &str = env!("FV_BUILD");
const SPACE: [char; 3] = [' ', '\t', '\r'];
/// Panics that no given file causes.
const OWN: [&str; 14] = ["capacity ", "noise past", "not a mod", "failed ", "no such instr", "no such group", "no such nest", "not a table", "not a trans", "not bytes", "not numbers", "neither ", "the number of in", "there is no request"];
const TOY: [&str; 2] = ["", ", on a toy, which proves nothing"];
/// The length in tokens up to which the client's rule has bars.
const EDGE: usize = 1 << 18;

fn wrong(why: &str) -> ! {
    host::last(&format!("NO VERDICT: {why}"), 3)
}

/// A plain file of at most 2^bits bytes. The limits are klv's.
fn read(path: &str, bits: u32) -> Vec<u8> {
    let Some(size) = host::size(path).filter(|_| !["", "-"].contains(&path)) else { wrong(&format!("{path} isn't a plain file")) };
    (size > 1 << bits).then(|| wrong(&format!("{path} is too large")));
    let mut bytes = vec![0; size as usize];
    let parts = Vec::from_iter(bytes.chunks_mut(1 << 22).map(std::sync::Mutex::new));
    map(parts.len(), |i| host::read(path, (i as u64) << 22, &mut parts[i].lock().unwrap()).unwrap_or_else(|e| wrong(&format!("{path}: {e}"))));
    bytes
}

fn unhex(text: &str) -> Option<Vec<u8>> {
    let digit = |c: u8| b"0123456789abcdef".iter().position(|&d| d == c).map(|d| d as u8);
    text.as_bytes().chunks(2).map(|c| Some(16 * digit(c[0])? + digit(*c.get(1)?)?)).collect()
}

fn hex(digest: [u8; 32]) -> String {
    String::from_iter(digest.map(|b| format!("{b:02x}")))
}

fn digest(bytes: &[u8]) -> String {
    hex(fv::hash::plain(bytes))
}

/// What follows the string of JSON with which the text begins.
fn after_string(text: &str) -> Option<&str> {
    let mut rest = text.strip_prefix('"')?.chars();
    loop {
        match rest.next().filter(|&c| c >= ' ')? {
            '"' => return Some(rest.as_str()),
            '\\' => rest.next().filter(|&c| "\"\\/bfnrt".contains(c) || c == 'u' && rest.by_ref().take(4).all(|d| d.is_ascii_hexdigit()))?,
            c => c,
        };
    }
}

/// The same for a short number.
fn after_number(text: &str) -> Option<&str> {
    fn digits(text: &str, most: usize) -> Option<&str> {
        Some(text.trim_start_matches(|c: char| c.is_ascii_digit())).filter(|rest| (1..=most).contains(&(text.len() - rest.len())))
    }
    let rest = text.strip_prefix('-').unwrap_or(text);
    let rest = rest.strip_prefix('0').or(digits(rest, 80))?;
    let rest = rest.strip_prefix('.').map_or(Some(rest), |r| digits(r, 80))?;
    rest.strip_prefix(['e', 'E']).map_or(Some(rest), |r| digits(r.strip_prefix(['+', '-']).unwrap_or(r), 3))
}

/// Passes over spaces, and over c if it comes next.
fn skip(rest: &mut &str, c: char) -> bool {
    rest.trim_start_matches(SPACE).strip_prefix(c).map(|r| *rest = r).is_some()
}

/// Takes a value of JSON from the rest, and gives its text and its keys. It takes less than klv does (KL.Main.json), so that the two
/// can't read a line differently: a key has no escapes and comes once.
fn value<'a>(rest: &mut &'a str, depth: u32) -> Option<(&'a str, Line<'a>)> {
    let (text, mut keys) = (rest.trim_start_matches(SPACE), HashMap::new());
    if let Some((open, close)) = [('[', ']'), ('{', '}')].into_iter().find(|b| depth < 16 && skip(rest, b.0)) {
        let mut more = !skip(rest, close);
        while more {
            let item = value(rest, depth + 1)?.0;
            if open == '{' {
                let key = item.strip_prefix('"')?.strip_suffix('"').filter(|key| !key.contains('\\') && skip(rest, ':'))?;
                keys.insert(key, value(rest, depth + 1)?.0).is_none().then_some(())?;
            }
            more = skip(rest, ',');
            (more || skip(rest, close)).then_some(())?;
        }
    } else {
        *rest = after_string(text).or(after_number(text)).or_else(|| ["true", "false", "null"].iter().find_map(|w| text.strip_prefix(w)))?;
    }
    Some((&text[..text.len() - rest.len()], Line(keys)))
}

/// The keys of a line of JSON, each with the text of its value. A number that is read has to be in plain digits.
struct Line<'a>(HashMap<&'a str, &'a str>);

impl<'a> Line<'a> {
    fn parse(mut rest: &'a str) -> Option<Line<'a>> {
        Some(value(&mut rest, 0)?.1).filter(|_| rest.trim_matches(SPACE).is_empty())
    }

    fn has(&self, key: &str) -> bool {
        self.0.get(key).is_some_and(|&text| text != "null")
    }

    fn number(&self, key: &str) -> Option<u64> {
        self.0.get(key)?.parse().ok()
    }

    fn numbers<T: std::str::FromStr>(&self, key: &str) -> Option<Vec<T>> {
        self.0.get(key)?.strip_prefix('[')?.strip_suffix(']')?.trim().split_terminator(',').map(|x| x.trim().parse().ok()).collect()
    }

    fn bytes(&self, key: &str) -> Option<Vec<u8>> {
        unhex(self.0.get(key)?.strip_prefix('"')?.strip_suffix('"')?)
    }
}

fn lines(text: &str) -> impl Iterator<Item = Option<Line<'_>>> {
    let lines = Vec::from_iter(text.split('\n').filter(|l| !l.trim_matches(SPACE).is_empty()).take((1 << 16) + 1));
    assert!(lines.len() <= 1 << 16, "a file has too many lines");
    map(lines.len(), |i| Line::parse(lines[i])).into_iter()
}

/// The prover's lines by number.
fn sent(receipts: &str) -> HashMap<u64, Line<'_>> {
    let mut sent = HashMap::new();
    for line in lines(receipts).map(|l| l.expect("a receipt can't be read")).filter(|l| l.has("number")) {
        assert!(sent.insert(line.number("number").expect("a receipt's number can't be read"), line).is_none(), "two receipts have one number");
    }
    sent
}

fn met(prompt: Vec<u32>, output: Vec<u32>, theirs: &Line) -> Client {
    let bytes = |key| theirs.bytes(key).expect("a receipt or an opening isn't in hex digits");
    assert!(bytes("receipt")[165..185] == [0; 20], "a receipt's free bytes aren't zero");
    Client { prompt, output, bits: theirs.number("bits").expect("a receipt has no bits") as usize, receipt: bytes("receipt"), opening: bytes("opening") }
}

/// G, K and E of a class, for a reply of m tokens (KL.Ends.Request).
fn score(class: u32, m: u64) -> [u64; 3] {
    let c = class as usize;
    [(m * 2816).min((m + 128) * [0, 4, 8, 16, 32, 64, 2816][c % 7]), m.min([0, 1 + m / 1024, m][c / 7 % 3]), c as u64 / 21 % 2]
}

/// The score's class, the bits, the receipt and the opening come from the prover's line.
fn client(own: &Line, sent: &HashMap<u64, Line>, listed: u64) -> Option<Client> {
    let (tokens, output) = (own.numbers::<u32>("prompt")?, own.numbers::<u32>("reply")?);
    let temperature = own.number("temperature")?.try_into().ok()?;
    let mut seed = own.bytes("seed").filter(|s| s.len() <= 32)?;
    seed.resize(32, 0);
    (!own.has("piece")).then_some(())?; // It has to be given with its own prompt, reply, seed and temperature.
    let theirs = sent.get(&own.number("number")?).expect("a request has no receipt");
    let told = theirs.numbers::<u64>("score").expect("a receipt has no score");
    let class = (0..42).find(|&c| listed >> c & 1 == 1 && told == score(c, output.len() as u64)).expect("a score isn't listed");
    let words = seed.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap()));
    let c = met([class].into_iter().chain(words).chain([temperature]).chain(tokens).collect(), output, theirs);
    assert!(own.number("number") == Some(u32::from_le_bytes(take(&c.receipt, 1)).into()), "a receipt is of another slot than its number");
    Some(c)
}

/// The rest of a client's line, under a plan with so many rows (KL.Main.own and past, KL.Entry.ending).
fn own(line: &Line, client: &Client, rows: usize) -> Option<Own> {
    let flag = |key| line.0.get(key) == Some(&"true");
    let closed = line.numbers::<u32>("closed").or((!line.has("closed")).then(Vec::new)).map(BTreeSet::from_iter);
    let ending = match (line.0.get("ending"), line.numbers::<u32>("stops").map(BTreeSet::from_iter).zip(closed), client.output.split_last()) {
        (Some(&"\"finished\""), ..) => Ending::Finished,
        (Some(&"\"closed\""), ..) => Ending::Closed,
        (Some(&"\"cut at length\""), ..) => Ending::Open,
        (None, Some((stops, closed)), Some((last, rest))) => match (stops.contains(last), closed.contains(last)) {
            (_, shut) if shut && !rest.is_empty() || rest.iter().any(|x| stops.contains(x) || closed.contains(x)) => Ending::Wrong,
            (true, _) => Ending::Finished,
            (_, true) => Ending::Closed,
            _ => Ending::Open,
        },
        _ => Ending::Wrong,
    };
    let beyond = flag("unlisted") || EDGE < rows || EDGE + 1 < client.prompt.len() - 10 + client.output.len();
    Some(Own { ending, limit: if line.has("limit") { Some(line.number("limit")?) } else { None }, cut: flag("cut"), beyond })
}

struct Call {
    folder: String,
    words: HashMap<String, String>,
    /// A line "digest  name" for the sources and for each program, one "digest  sealed, M scores, N rows" with a bit of M for each listed score, and last the sealed file's note.
    plan: String,
}

impl Call {
    fn word(&self, key: &str) -> &str {
        self.words.get(key).unwrap_or_else(|| wrong(&format!("{key}= is needed")))
    }

    fn optional(&self, key: &str, bits: u32) -> Option<Vec<u8>> {
        self.words.get(key).map(|path| read(path, bits))
    }

    /// A file that has the digest under this key.
    fn trusted(&self, path: &str, key: &str) -> Vec<u8> {
        let bytes = read(path, 36);
        if digest(&bytes) != self.word(key) {
            wrong(&format!("{path} has another digest than {key}="))
        }
        println!("{path} is trusted: it is worth one's own run, or its publisher, who must not be the prover");
        bytes
    }

    fn program(&self, name: &str) -> Vec<u8> {
        let bytes = read(&format!("{}/{name}.program", self.folder), 36);
        let line = format!("{}  {name}.program", digest(&bytes));
        if self.plan.lines().nth(1 + (name != "weights") as usize + (name == "batch") as usize) != Some(&line) {
            wrong(&format!("{name}.program isn't the plan's"))
        }
        let (frame, bound) = if name == "batch" { ("".into(), 2) } else { (hex(fv::hash::tagged(section(&bytes, 4), 9)), 5) };
        let bound = section(&bytes, bound).iter().map(|&c| c as char);
        println!("{name}.program binds {frame}{}", String::from_iter(bound.take_while(char::is_ascii_hexdigit)));
        bytes
    }

    fn id(&self, key: &str, own: Option<[&[u8]; 2]>) -> [u8; 32] {
        let digits = self.word(key);
        let own = own.filter(|_| digits.is_empty()).map(|[program, proof]| fv::hash::tagged(&[section(program, 4), &proof[2..34]].concat(), 7));
        own.or(unhex(digits).and_then(|b| b.try_into().ok())).unwrap_or_else(|| wrong(&format!("{key}= takes 64 hex digits")))
    }

    /// The safeguard's keys begin with g.
    fn committed(&self, g: &str, program: Option<&[u8]>) -> Committed {
        let (proof, file) = (read(self.word(&format!("{g}weights")), 30), |key| self.optional(&format!("{g}{key}"), 30));
        Committed { id: self.id(&format!("{g}id"), program.map(|x| [x, &proof])), proof, link: file("linked"), names: file("names").unwrap_or_default() }
    }

    /// The word behind this key in the plan's fifth line.
    fn field(&self, key: &str) -> Option<&str> {
        self.plan.lines().nth(4)?.split(", ").find_map(|x| x.strip_prefix(key))
    }

    fn proof(&self) -> Vec<u8> {
        let proof = read(self.word("batch"), 30);
        assert!(proof[..2] == [0; 2] && proof[34..66] == [0; 32], "this is no batch's proof");
        proof
    }

    fn text(&self, key: &str, bits: u32) -> String {
        String::from_utf8(self.optional(key, bits).unwrap_or_default()).ok().expect("a file of JSON isn't text")
    }

    /// The plan's lines on sources and one-time programs.
    fn once(&self) -> String {
        self.plan.split_inclusive('\n').take(3).collect()
    }

    /// A file of heads has these lines, the first head's length in 8 bytes, and the two heads.
    fn heads(&self) -> (&[u8], &[u8]) {
        let heads = self.trusted(self.word("heads"), "held").leak();
        let rest = heads.strip_prefix(self.once().as_bytes()).and_then(|h| h.split_first_chunk());
        let both = rest.and_then(|(n, h)| h.split_at_checked(usize::from_le_bytes(*n)));
        both.filter(|(a, b)| a.starts_with(&self.id("id", None)) && b.starts_with(&self.id("gid", None))).unwrap_or_else(|| wrong("the heads are held under other programs or IDs"))
    }

    /// KL.Main.judging, on one batch.
    fn judge(&self, toy: bool) {
        let served = hex(fv::hash::tagged(&read(self.word("served"), 30), 9));
        let fits = self.field("served ") == Some(&served) && self.field("name ") == Some(self.word("name"));
        let terms = self.field("asks ").filter(|_| fits).and_then(unhex).unwrap_or_else(|| wrong("the plan is for another served spec or name"));
        let program = self.program("batch");
        let ((first, second), requests, receipts) = (self.heads(), self.text("requests", 30), self.text("receipts", 26));
        let (sent, mut clients, mut text) = (sent(&receipts), Vec::new(), String::new());
        for line in lines(&requests) {
            let read = line.filter(|l| !l.has("piece")).and_then(|l| Some((l.number("number")?, [l.numbers("prompt")?, l.numbers("reply")?].concat())));
            let Some((number, tokens)) = read else { wrong("a request can't be read") };
            text += &match (fv::judge::asked(&terms, tokens), sent.get(&number)) {
                (None, None) => format!("request {number}: YES, bit 1, without a proof: the judge has no room, which counts as a hit\n"),
                (Some((prompt, output)), Some(theirs)) => {
                    clients.push(met(prompt, output, theirs));
                    format!("request {number}: YES, bit {}\n", clients[clients.len() - 1].bits & 1)
                }
                _ => panic!("a request didn't meet the judge"),
            };
        }
        assert!(!text.is_empty(), "there is no request");
        if !clients.is_empty() {
            println!("batch {}", hex(fv::batch::check(&program, first, second, Batch { proof: self.proof(), layout: None, clients, veiled: Vec::new() })));
        }
        println!("{text}JUDGED{}: a bit speaks of the text alone, and counts beside a yes on its request under the served spec", TOY[toy as usize]);
    }

    /// Also whether each client's reply passes, should the batch be accepted.
    fn batch(&self) -> (Batch, Vec<bool>) {
        let last = |k| self.plan.lines().nth(4).and_then(|l| l.rsplit(' ').nth(k)?.parse().ok()).unwrap_or_else(|| wrong("the plan names no scores or rows"));
        let (listed, rows) = (last(3), last(1) as usize);
        let has = |key| self.words.contains_key(key);
        if has("receipts") != has("requests") || !has("requests") && !has("committed") {
            wrong("a batch needs receipts= with requests=, or committed=")
        }
        if !has("spec") && !has("beside") && !self.plan.contains("\nbuild TOY ") {
            wrong("a batch needs spec=, since one commitment can serve two functions")
        }
        if !has("beside") {
            println!("listed scores {:?}", Vec::from_iter((0..42).filter(|&c: &u32| listed >> c & 1 == 1)));
        }
        let (requests, receipts, committed) = (self.text("requests", 30), self.text("receipts", 26), self.text("committed", 26));
        let (sent, asked) = (sent(&receipts), Vec::from_iter(lines(&requests)));
        let (passes, clients) = map(asked.len(), |i| {
            let both = asked[i].as_ref().and_then(|l| client(l, &sent, listed).and_then(|c| Some((own(l, &c, rows)?, c))));
            assert!(!has("beside") || both.is_some() && requests.len() >> 16 == 0, "the twin's receipt is malformed");
            let Some((own, c)) = both else { wrong(&format!("request {} can't be read", i + 1)) };
            (fv::reading::passes(&c, own) && c.prompt[1..9] != [u32::MAX; 8], c)
        }).into_iter().unzip();
        let veiled = |l: Line| {
            let opening = l.bytes("opening").filter(|x| !l.has("commitment") || l.bytes("commitment").as_deref() == x.get(4..36))?;
            Some(Veiled { slot: l.number("number")? as usize, bits: l.number("bits")? as usize, opening })
        };
        let veiled = Vec::from_iter(lines(&committed).map(|line| line.and_then(veiled).expect("a committed request can't be read")));
        let (slots, seals) = (BTreeSet::from_iter(veiled.iter().map(|x| x.slot)), BTreeSet::from_iter(veiled.iter().map(|x| &x.opening[4..36])));
        assert!(slots.len() == veiled.len() && seals.len() == veiled.len(), "two committed requests have one slot or one commitment");
        let (proof, layout) = (self.proof(), self.optional("packed", 26));
        if self.words.get("digest").is_none_or(|word| word != "no" || has("committed")) {
            println!("digest {}", digest(&proof));
            layout.iter().filter(|b| !b.is_empty()).for_each(|b| println!("places {}", digest(b)));
        }
        (Batch { proof, layout, clients, veiled }, passes)
    }
}

/// The verifier refuses by a panic, so the lines are printed only behind its yes. Gives whether all requests have replies that pass.
fn answer((given, passes): (Batch, Vec<bool>), toy: bool, verifier: impl FnOnce(Batch)) -> bool {
    let mut text = String::new();
    let mut greedy = false;
    for (c, &pass) in given.clients.iter().zip(&passes) {
        let (slot, m) = (u32::from_le_bytes(c.receipt[1..5].try_into().unwrap()), c.output.len() as u64);
        let [g, k, e] = score(c.prompt[0], m);
        let piece = if c.prompt[1..9] == [u32::MAX; 8] { ", with the seed that marks a piece of a longer text" } else { "" };
        text += &format!("slot {slot}: YES, m {m}, G {g}, K {k}, E {e}, {}{piece}, bits {}\n", if pass { "passed" } else { "NOT PASSED" }, c.bits);
        greedy |= c.prompt[9] == 0 && g != 0;
    }
    for x in &given.veiled {
        text += &format!("slot {}: YES, bits {}, commitment {}\n", x.slot, x.bits, hex(x.opening[4..36].try_into().unwrap()));
    }
    let veiled = given.veiled.len();
    verifier(given);
    if veiled > 0 {
        text += "A yes on a slot says only that its bits are right for a request whose own check passes at this slot, under the same plan, IDs, commit proofs, links, digest and places. Without one the prover picks them. Other slots weren't opened, and no theorem speaks of the commitment.\n";
    }
    if greedy {
        text += "Greedy scores above 0 say little unless the logits are honestly scaled.\n";
    }
    let (passed, toy) = (passes.iter().filter(|&&pass| pass).count(), TOY[toy as usize]);
    println!("{text}YES: {} clients, of which {passed} passed, and {veiled} slots without texts{toy}. Bits of judges and their flag aren't checked here", passes.len());
    passed == passes.len() && veiled == 0
}

fn main() {
    #[cfg(target_os = "linux")]
    host::shut();
    std::panic::set_hook(Box::new(|why| {
        let words = format!("{} ({})", why.payload_as_str().unwrap_or(""), why.location().unwrap());
        OWN.iter().any(|x| words.starts_with(x)).then(|| wrong(&words));
        host::last(&format!("NO: {}{words}", if words.contains(" out of ") || words.contains(" too early") { "a file is too short: " } else { "" }), 1)
    }));
    #[cfg(all(fast, unix))]
    if !cpu::fits(BUILD) {
        wrong(&format!("{BUILD}: this processor can't run it. Build it here."))
    }
    let args = Vec::from_iter(host::args());
    if args[1..] == ["--version"] {
        host::exit((println!("{BUILD}"), 0).1)
    }
    if args[1..] == ["sources"] {
        host::exit((println!("{SOURCES}"), 0).1)
    }
    let [_, mode, folder, rest @ ..] = &args[..] else { wrong(USAGE) };
    let keys = match mode.as_str() {
        "verify" => [&ALWAYS[..], &ONCE, &BATCH].concat(),
        "hold" => [&ALWAYS[..], &ONCE, &["heads"]].concat(),
        "commit" => [&ALWAYS[..], &ONCE[..4]].concat(),
        "check" => [&ALWAYS[..], &BATCH, &["heads", "held"]].concat(),
        "twin" => [&ALWAYS[..], &ONCE, &["beside", "twin", "batch", "receipts"]].concat(),
        "judge" => [&ALWAYS[..], &["heads", "held", "served", "name", "requests", "batch", "receipts"]].concat(),
        _ => wrong(USAGE),
    };
    let mut call = Call { folder: folder.clone(), words: HashMap::new(), plan: String::new() };
    for word in rest {
        let Some((key, value)) = word.split_once('=').filter(|(key, _)| keys.contains(key) && !call.words.contains_key(*key)) else {
            wrong(&format!("{word} has no place here\n{USAGE}"))
        };
        call.words.insert(key.into(), value.into());
    }
    keys.iter().filter(|x| x.ends_with("names")).for_each(|x| _ = call.word(x));
    call.plan = String::from_utf8_lossy(&call.trusted(&format!("{folder}/plan"), "plan")).into();
    let kind = call.plan.lines().next().and_then(|x| x.strip_prefix(SOURCES)?.strip_prefix("  sources"));
    if !matches!((mode.as_str(), kind), ("judge" | "hold" | "commit", Some(", for a judge")) | ("verify" | "hold" | "commit" | "check" | "twin", Some(""))) {
        wrong("the plan is of another kind, or was written by a Lower that wasn't built from this program's sources")
    }
    let note = call.plan.splitn(6, '\n').nth(5).unwrap_or("").trim_end();
    let toy = call.words.get("toy").is_some_and(|word| word == "yes");
    println!("{BUILD}\n{note}");
    if toy != note.starts_with("build TOY ") {
        wrong("toy=yes goes with the plans of toys, and with no others")
    }
    let label = call.optional("spec", 30).map(|text| format!("states {}", hex(fv::hash::tagged(&text, 9)))); // KL.Entry.fits
    if label.is_some_and(|label| note.split(", ").nth(2) != Some(&label)) {
        wrong("the plan was kept with another spec")
    }
    println!("not checked here: groups, judges, and a flag over their bits");
    let passed = match mode.as_str() {
        "verify" => {
            let programs = Programs { weights: call.program("weights"), safeguard: call.program("safeguard"), batch: call.program("batch") };
            answer(call.batch(), toy, |given| fv::verifier::verify(programs, call.committed("", None), call.committed("g", None), given))
        }
        "twin" => {
            let plan = String::from_utf8_lossy(&call.trusted(&format!("{}/plan", call.word("beside")), "twin")).into_owned();
            let lines = Vec::from_iter(plan.splitn(6, '\n'));
            let [first, .., sealed, own] = lines[..] else { wrong("the twin's plan is too short") };
            let pin = note.split(", ").nth(1).and_then(|x| x.strip_prefix("pin ")).unwrap_or("?");
            let beside = if toy { own.starts_with("TOY twin, ") } else { own.splitn(3, ", ").nth(2).is_some_and(|x| x.trim_start_matches("far, ").starts_with(&format!("pins {pin} "))) };
            if first != format!("{SOURCES}  sources, for a twin") || !beside || !sealed.contains(&format!(", {}, ", note.rsplit(", ").nth(2).unwrap_or("?"))) {
                wrong("the twin's plan is of other sources, or for another plan or seal")
            }
            let named = toy || own.ends_with(". \n");
            println!("{}", own.trim_end());
            let mut call = Call { folder: call.word("beside").into(), words: call.words.clone(), plan };
            call.words.insert("requests".into(), call.word("receipts").into());
            let programs = Programs { weights: call.program("weights"), safeguard: call.program("safeguard"), batch: call.program("batch") };
            fv::twin::verify(programs, call.committed("", None), call.committed("g", None), call.batch().0);
            let of = if toy { "a toy, which proves nothing" } else if named { "a root that names its function" } else { "rows alone" };
            println!("TWIN: of {of}. It counts beside a batch that is accepted under the same plan and id=");
            named
        }
        "hold" => {
            let path = call.word("heads");
            let both = [("weights", ""), ("safeguard", "g")].map(|(name, g)| (name, g, call.program(name)));
            let [first, second] = map(2, |i| {
                let (name, g, program) = &both[i];
                let head = fv::once::check(program, call.committed(g, Some(program)));
                (println!("{name} {} {}", hex(take(&head, 0)), hex(take(&head, 32))), head).1
            }).try_into().unwrap();
            let heads = [call.once().as_bytes(), &first.len().to_le_bytes(), &first, &second].concat();
            host::write(path, &heads).unwrap_or_else(|e| wrong(&format!("{path}: {e}")));
            println!("held={}\nHELD: both one-time proofs, which count once a batch is accepted behind them", digest(&heads));
            true
        }
        "commit" => {
            for (name, g, program) in [("weights", ""), ("safeguard", "g")].map(|(name, g)| (name, g, call.program(name))) {
                let given = call.committed(g, Some(&program));
                fv::once_proof::first(&program, 0, &given.id, given.proof);
                given.link.map(|link| fv::once_proof::first(&program, 1, &given.id, link));
                println!("{name} {}", hex(given.id));
            }
            (println!("COMMITTED: both one-time proofs"), true).1
        }
        "judge" => (call.judge(toy), true).1,
        _ => {
            let (first, second) = call.heads();
            let (program, batch) = (call.program("batch"), call.batch());
            answer(batch, toy, |given| println!("batch {}", hex(fv::batch::check(&program, first, second, given))))
        }
    };
    host::exit(if toy { [5, 4] } else { [2, 0] }[passed as usize])
}
