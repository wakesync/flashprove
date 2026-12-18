// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The verifier runs its own lines of a program (spec/MACHINE.md) against a proof.
//! It prints YES only at the very end. A refusal is a NO, and a panic gives no verdict.

macro_rules! reject {
    ($($why:tt)*) => { crate::stop(1, format!($($why)*)) };
}

macro_rules! ensure {
    ($condition:expr, $($why:tt)*) => { if !$condition { reject!($($why)*) } };
}

mod address;
mod arithmetic;
mod batch;
mod bill;
mod binary;
#[cfg(feature = "chain")]
mod chain;
mod clear;
mod closed;
mod commitments;
mod compile;
mod contract;
mod exact;
mod expand;
mod ext;
mod field;
mod flow;
mod form;
mod hash;
mod json;
mod layout;
mod lazy;
mod matrix;
mod memory;
mod messages;
mod nested;
mod parallel;
mod product;
mod requests;
mod residue;
mod stacks;
mod sumcheck;
mod tape;
mod tiles;
mod transcript;
mod words;

#[cfg(feature = "chain")]
use chain::{folded, g127, g127::G};
use field::F;
use flow::{Map, Table};
use hash::{Digest, Tag, hash, hex};
use json::Json;
use memory::Memory;
use parallel::parallel;
use requests::{Request, numbers};
use residue::R;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::io::{Read, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::time::Instant;
use sumcheck::Heard;
use transcript::Transcript;

const USAGE: &str = "usage: verifier PROGRAM PROOF [the options of README.md]";

/// Where the verifier is, for messages.
#[derive(Clone)]
enum Place {
    Line(usize, &'static str, &'static str),
    Text(String),
}

impl std::fmt::Display for Place {
    fn fmt(&self, out: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Place::Line(number, op, tag) => write!(out, "line {number} ({op}, {tag})"),
            Place::Text(text) => write!(out, "{text}"),
        }
    }
}

thread_local!(static PLACE: RefCell<Place> = const { RefCell::new(Place::Text(String::new())) });

fn place() -> Place {
    PLACE.with_borrow(Place::clone)
}

fn move_to(place: &Place) {
    PLACE.set(place.clone());
}

/// Keeps text from a file from passing for a line of the verifier's own.
fn printable(text: &str) -> String {
    text.chars().take(300).map(|c| if c.is_ascii_graphic() || c == ' ' { c } else { '?' }).collect()
}

/// While it is set, the caller's own program is at fault, and a refusal gives no verdict.
static OWN: AtomicBool = AtomicBool::new(true);

#[cold]
fn stop(code: i32, why: String) -> ! {
    let code = if OWN.load(Relaxed) { 3 } else { code };
    let mut out = std::io::stdout().lock(); // Held to the end, so that only one thread speaks.
    let said = format!("NO{}: {}: {}", if code == 1 { "" } else { " VERDICT" }, printable(&place().to_string()), printable(&why));
    _ = if std::env::args().any(|x| x == "--inputs") { writeln!(std::io::stderr(), "{said}") } else { writeln!(out, "{said}") };
    std::process::exit(code)
}

fn read_file(path: &str) -> &'static [u8] {
    if path == "-" {
        return read_handed(path);
    }
    let most = if ["thin", "late", "bound", "seal"].iter().any(|x| path.ends_with(x)) { 29 } else { 35 };
    let odd = std::fs::metadata(path).is_ok_and(|x| !x.is_file() || x.len() > 1 << most);
    assert!(!odd || path == "/dev/null", "cannot read {path}: it is no plain file of at most 2^{most} bytes");
    std::fs::read(path).unwrap_or_else(|error| panic!("cannot read {path}: {error}")).leak()
}

/// So many bytes at most.
fn start_of(path: &str, most: usize) -> &'static [u8] {
    let odd = std::fs::metadata(path).is_ok_and(|x| !x.is_file());
    assert!(!odd || path == "/dev/null", "cannot read {path}: it is no plain file");
    let mut bytes = Vec::with_capacity(std::fs::metadata(path).map_or(0, |x| most.min(x.len() as usize)));
    let mut all = |file: &mut dyn Read| file.take(most as u64).read_to_end(&mut bytes);
    let read = if path == "-" { all(&mut std::io::stdin()) } else { std::fs::File::open(path).and_then(|mut x| all(&mut x)) };
    read.unwrap_or_else(|why| panic!("cannot read {path}: {why}"));
    bytes.leak()
}

/// A file from a prover.
fn read_handed(path: &str) -> &'static [u8] {
    Some(start_of(path, 1 << 26)).filter(|x| x.len() < 1 << 26).unwrap_or_else(|| reject!("{path} is too large"))
}

// SAFETY: this is the signature in libc.
unsafe extern "C" {
    safe fn geteuid() -> u32;
    #[cfg(target_os = "linux")]
    fn prctl(what: i32, ...) -> i32;
}

/// The mode's bits for other accounts. A group that has this account's name and no members is its own.
fn strangers(x: &std::fs::Metadata) -> u32 {
    let entry = |file, number: u32| {
        let all = std::fs::read_to_string(file).unwrap_or_default();
        let fields = all.lines().map(|line| Vec::from_iter(line.split(':').map(String::from)));
        fields.filter(|x| x.len() > 3).find(|x| x[2] == number.to_string())
    };
    let both = entry("/etc/group", x.gid()).zip(entry("/etc/passwd", geteuid()));
    let own = both.is_some_and(|(group, account)| group[0] == account[0] && group[3].is_empty());
    (x.mode() | if own { 0 } else { x.mode() >> 3 }) & 7
}

/// No folder on the way is another account's, or open to others.
fn sheltered(path: &str) {
    use std::path::PathBuf;
    let parts = |path: &std::path::Path| Vec::from_iter(path.iter().rev().map(PathBuf::from));
    let (trusted, mut at, mut closed) =
        ([0, geteuid(), std::fs::metadata("/").unwrap().uid()], PathBuf::new(), None::<PathBuf>);
    let mut left = parts(std::path::absolute(path).unwrap().parent().unwrap());
    for _ in 0..999 {
        let Some(name) = left.pop() else { return };
        if name.as_os_str() == ".." {
            _ = at.pop()
        } else {
            at.push(name)
        }
        let Ok(x) = at.symlink_metadata() else { return };
        let seen = closed.as_ref().is_none_or(|top| !at.starts_with(top));
        assert!(
            !seen || trusted.contains(&x.uid()) && (x.is_symlink() || x.mode() & 0o1000 != 0 || strangers(&x) & 2 == 0),
            "other accounts can change {}",
            at.display()
        );
        if x.is_symlink() {
            left.extend(parts(&at.read_link().unwrap()));
            at.pop();
        } else if seen && x.uid() == geteuid() && strangers(&x) & 1 == 0 {
            closed = Some(at.clone());
        }
    }
    panic!("the way to {path} is too long");
}

/// A file to write is no link, has one name and is this account's. It begins anew, since others may have opened it.
fn create(path: &str) -> std::fs::File {
    if std::env::var_os("ONE_USER").is_none() {
        sheltered(path);
    }
    let other = std::fs::symlink_metadata(path).is_ok_and(|x| !x.is_file() || x.nlink() > 1 || x.uid() != geteuid());
    assert!(
        !other || ["/dev/null", "/dev/stdout"].contains(&path),
        "{path} is a link, has a second name or is another account's, so it stays as it is"
    );
    let used = std::fs::symlink_metadata(path).is_ok_and(|x| x.is_file() && x.len() > 0);
    assert!(!used || std::env::var_os("PROVE_REPLACES").is_some(), "{path} is there already, so it stays as it is");
    if !other {
        std::fs::remove_file(path).ok();
    }
    std::fs::File::options().write(true).append(other).create_new(!other).mode(0o600).open(path).unwrap()
}

fn text_lines(bytes: &'static [u8]) -> Vec<&'static str> {
    let after = |i: usize| bytes[i..].iter().position(|&x| x == b'\n').map_or(bytes.len(), |j| i + j + 1);
    let piece = |i: std::ops::Range<usize>| {
        let bytes = &bytes[if i.start == 0 { 0 } else { after(i.start - 1) }..after(i.end - 1)];
        Vec::from_iter(str::from_utf8(bytes).unwrap_or_else(|_| reject!("a file is not text")).lines())
    };
    parallel(bytes.len(), 1 << 20, piece).concat()
}

fn json_lines(bytes: &'static [u8], what: &str) -> impl Iterator<Item = (usize, Json)> {
    (1..).zip(text_lines(bytes)).map(move |(number, line)| {
        PLACE.set(Place::Text(format!("{what} {number}")));
        (number, Json::parse(line))
    })
}

#[derive(Default)]
struct Options {
    files: Vec<String>,
    keep: String,
    heads: HashMap<String, String>,
    names: HashMap<String, String>,
    seal: Option<String>,
    layout: Option<String>,
    inputs: bool,
    tape: Option<String>,
    tapes: String,
    other: Option<String>,
    masks: Option<&'static [u8]>,
    blind: Option<u64>,
    values: bool,
    words: Option<String>,
    receipts: Option<String>,
    requests: Option<String>,
    openings: Option<String>,
    committed: Option<String>,
    factored: Option<usize>,
    ahead: usize,
    toy: bool,
    trace: bool,
    time: bool,
    bill: bool,
}

impl Options {
    fn new(mut arguments: impl Iterator<Item = String>) -> Options {
        let mut options = Options { keep: ".".into(), ahead: 4096, ..Options::default() };
        let pair = |text: String| match text.split_once('=') {
            Some((stack @ ("weights" | "safeguard"), file)) => [(stack.to_string(), file.to_string())],
            _ => panic!("{text} is not STACK=FILE"),
        };
        while let Some(argument) = arguments.next() {
            let mut value = || arguments.next().expect(USAGE);
            match argument.as_str() {
                "--keep" => options.keep = value(),
                "--head" => options.heads.extend(pair(value())),
                "--names" => options.names.extend(pair(value())),
                "--seal" => options.seal = Some(value()),
                "--tape" => options.tape = Some(value()),
                "--tapes" => options.tapes = value(),
                "--other" => options.other = Some(value()),
                "--masks" => options.masks = Some(read_file(&value())),
                "--blind" => options.blind = Some(value().parse().unwrap()),
                "--values" => options.values = true,
                "--inputs" => options.inputs = true,
                "--layout" => options.layout = Some(value()),
                "--words" => options.words = Some(value()),
                "--receipts" => options.receipts = Some(value()),
                "--openings" => options.openings = Some(value()),
                "--committed" => options.committed = Some(value()),
                "--requests" => options.requests = Some(value()),
                "--factored" => options.factored = Some(value().parse().unwrap()),
                "--ahead" => options.ahead = value().parse().unwrap(),
                "--toy" => options.toy = true,
                "--trace" => options.trace = true,
                "--time" => options.time = true,
                "--bill" => options.bill = true,
                _ if argument.starts_with("--") => panic!("{USAGE}"),
                _ => options.files.push(argument),
            }
        }
        assert!(options.files.len() == 2 || options.files.len() == 1 && options.tape.is_some(), "{USAGE}");
        assert!(options.tape.is_some() || options.blind.is_none(), "{USAGE}");
        assert!(options.tape.is_none() || !options.values && !options.inputs, "{USAGE}");
        (options.values || options.inputs).then(transcript::go_blind);
        options
    }

    fn thin(&self) -> bool {
        self.files[0].ends_with(".thin")
    }

    fn beside(&self, ending: &str) -> String {
        format!("{}.{ending}", self.files[0].trim_end_matches(".thin"))
    }

    fn read_requests(&self) -> (Vec<Request>, &'static [batch::Shown]) {
        let own = self.requests.as_deref().map(|path| Vec::from_iter(json_lines(read_file(path), "request")));
        let (mut requests, mut shown) = (Vec::new(), Vec::new());
        for (line, receipt) in json_lines(self.receipts.as_deref().map_or(&[], read_handed), "receipt") {
            ensure!(own.as_ref().is_none_or(|own| line <= own.len()), "it has no request");
            requests.push(Request::new(own.as_ref().map_or(&receipt, |own| &own[line - 1].1), &receipt));
            ensure!(self.committed.is_none() || self.openings.is_some() || receipt.get("bits").is_some(), "it lacks its bits");
            shown.extend(receipt.get("bits").or(receipt.get("opening")).map(|_| batch::Shown::new(&receipt, "bits")));
        }
        for (file, keys) in [(&self.openings, "number opening"), (&self.committed, "number opening bits commitment")] {
            let lines = Vec::from_iter(json_lines(file.as_deref().map_or(&[], read_handed), "opening"));
            ensure!(file.is_none() || !lines.is_empty(), "the file is empty");
            shown.extend(lines.iter().map(|x| batch::Shown::new(x.1.only(keys), keys)));
        }
        ensure!(own.is_none_or(|own| own.len() == requests.len()), "a request has no receipt");
        ensure!(self.receipts.is_none() && self.requests.is_none() || !requests.is_empty(), "the file of receipts is empty");
        (requests, shown.leak())
    }
}

struct Line {
    number: usize,
    place: Place,
    op: &'static str,
    json: Json,
    put_off: bool,
    /// Only its messages are read.
    passed: bool,
    clear: bool,
    /// The numbers of the buffers that it surely only reads, and of those that it may write.
    uses: [Vec<usize>; 2],
}

/// Declares the buffers. Returns the lines to run once, and those to run for each request.
fn load(cards: usize, body: &[&'static str]) -> (Memory, Vec<Line>, Vec<Line>) {
    let parse = |i: usize| {
        let mut json = Json::parse(body[i]);
        let [op, who, tag] = ["op", "who", "tag"].map(|key| json.take(key).map_or("", |value| value.text()));
        let clear = json.take("clear").as_ref().is_some_and(Json::to);
        let line = Line {
            number: i + 2,
            place: Place::Line(i + 2, op, tag),
            op,
            json,
            put_off: false,
            passed: false,
            clear,
            uses: [vec![], vec![]],
        };
        (who != "p" || op == "buf").then_some((who, line))
    };
    PLACE.set(Place::Text("the program".into()));
    let pieces = parallel(body.len(), 1024, |range| Vec::from_iter(range.filter_map(parse)));
    let mut numbering = Map::with_capacity_and_hasher(body.len() / 2, Default::default());
    for (_, line) in pieces.iter().flatten().filter(|x| x.1.op == "buf") {
        move_to(&line.place);
        let name = line.json["name"].text();
        ensure!(numbering.insert(name, numbering.len()).is_none(), "{name} is declared twice");
    }
    let memory = Memory { cards, buffers: Table::new(Box::leak(numbering.into())) };
    let pieces = Vec::from_iter(pieces.into_iter().map(std::sync::Mutex::new));
    parallel(pieces.len(), 1, |i| {
        pieces[i.start].lock().unwrap().retain_mut(|(_, line)| {
            move_to(&line.place);
            let number = |x: Vec<_>| x.iter().filter_map(|x| memory.buffers.numbering().get(x).copied()).collect();
            if line.op == "buf" {
                { memory }.declare(&line.json)
            } else {
                line.uses = lazy::names(line).map(number)
            }
            line.op != "buf"
        })
    });
    let (mut common, mut client) = (Vec::with_capacity(body.len()), Vec::new());
    for (who, line) in pieces.into_iter().flat_map(|x| x.into_inner().unwrap()) {
        move_to(&line.place);
        match who {
            "v" | "pv" if client.is_empty() => common.push(line),
            "c" => client.push(line),
            _ => panic!("who cannot be {who:?} here"),
        }
    }
    (memory, common, client)
}

struct Machine {
    options: &'static Options,
    header: &'static Json,
    /// The hash of the program's file, and the lines that run once.
    program: Digest,
    lines: &'static [Line],
    layout: &'static [u8],
    /// The numbers at which the layout lets requests begin.
    firsts: &'static [usize],
    words: &'static [u8],
    memory: Memory,
    transcript: Transcript,
    batch: batch::Batch,
    shown: &'static [batch::Shown],
    bits: Option<BTreeMap<usize, u128>>,
    judges: requests::Judges,
    matrices: Table<matrix::Matrix>,
    commitments: Table<commitments::Commitment>,
    roots: Table<binary::Root>,
    #[cfg(feature = "chain")]
    folded: Table<folded::Folded>,
    /// For a buffer, the lines that were put off.
    terms: Table<Vec<lazy::Late>>,
    looks: &'static lazy::Looks,
    /// The newest prime's buffer.
    prime: Option<&'static str>,
    routines: exact::Routines,
    /// The place of the latest feed.
    fed: Option<usize>,
    /// A stack's opening, while it has rows left.
    opening: Option<commitments::Opening>,
    stacks: HashMap<String, stacks::Stack>,
    ids: BTreeMap<&'static str, [Digest; 2]>,
    /// The stack and the index that a one-time proof or link begins with.
    index: Option<(&'static str, &'static [u8])>,
    /// With --trace, where the equations' values are, and the latest that was printed.
    phis: BTreeMap<&'static str, &'static Json>,
    phi: Option<F>,
}

impl Machine {
    /// The instructions that leave the transcript alone. Each lists the keys that it knows.
    fn compute(&self, line: &Line) {
        let Line { op, json, .. } = line;
        match *op {
            "const" => self.memory.constant::<F>(json.only("out data")),
            "words" => self.words(json.only("out first n bits")),
            "zero" => self.memory.zero(json.only("out")),
            "sum" => self.memory.sum::<F>(json.only("dims out in scale add sparse")),
            "copy" => self.memory.copy(json.only("dims out in")),
            "index" => self.memory.index(json.only("dims out o s in")),
            "eq" => self.memory.eq::<F>(json.only("out n r")),
            "bitweights" => self.memory.bit_weights(json.only("out n bits w")),
            "powers" => self.memory.powers(json.only("out len t w add x pos n share woven")),
            "spread" => self.memory.spread::<F>(json.only("out in n")),
            "spell" => self.memory.spell::<F>(json.only("out in w n width signed")),
            "unroll" => self.memory.unroll(json.only("out in n width")),
            "weigh" => self.memory.weigh(json.only("out in n len w")),
            "tapes" => self.weigh_tapes(json.only("out in files card high low run gates tables bits")),
            "clear" => self.memory.clear::<F>(json.only("out in r rounds y bits")),
            "check" => self.memory.check(json.only(if transcript::is_blind() { "in n thick shows" } else { "in n thick" })),
            #[cfg(feature = "chain")]
            _ if self.compute_chain(line) => {}
            _ => panic!("the verifier cannot run this instruction here"),
        }
    }

    fn execute(&mut self, line: &'static Line) {
        let json = &line.json;
        match line.op {
            "sumcheck" | "lanes" => {
                let heard = self.hear(line);
                (!line.passed).then(|| self.answer(line, &heard, 0));
            }
            "bitfold" | "bitopen" | "bitend" | "given" | "tie" if line.passed => self.pass(line),
            "lateturns" => self.late_turns(json.only("turns work rounds r")),
            "latetape" => self.late_tape(json.only("in picks outs next")),
            #[cfg(feature = "chain")]
            _ if self.execute_chain(line) => {}
            _ if json.get("prime").is_some() => self.execute_late(line),
            _ if line.put_off => self.put_off::<F>(line),
            "sum" | "copy" => {
                self.show(line);
                self.sum::<F>(line)
            }
            "index" if self.index(line) => {}
            "prime" => self.draw_prime(json.only("out first")),
            "work" => self.transcript.toss(json.only("bits")["bits"].size()),
            "coins" if self.memory.buffer(&json["out"], "field ext").kind == "ext" => {
                self.binary_coins(json.only("out first"))
            }
            "coins" => self.coins::<F>(json.only("out first")),
            "coinbits" => self.coin_bits(json.only("out first")),
            "at" => self.at::<F>(json.only("out r rounds summands")),
            "bytes" => self.bytes(json.only("out first packed")),
            "send" => self.send::<F>(json.only("in n")),
            "commit" => self.commit(json.only("tree parts tail tails skip n z answers salt drop block woven points")),
            "given" => self.given(json.only("tree keep stack start total salt rows n cosets tails len z answers")),
            "open" => self.open(json.only(
                "tree rows n cosets t first pos cols salt keep stack start total more \
                 parts tail tails block across woven pad",
            ), line.passed),
            "lift" => self.lift(json.only("out in n w")),
            "bitcommit" => self.bit_commit(json.only("tree n len tails label pieces cuts islands block points")),
            "bitfold" => self.bit_fold(json.only("work nested masks maskw phi roots"), false),
            "bitend" => self.bit_end(json.only("work blocks masks maskw phi tree trees len out weights"), false),
            "bitweigh" => self.bit_weigh(json.only("out tree roots")),
            "bitopen" => self.bit_open(
                json.only("tree n len tails label pieces t cell first weights phi work cuts islands nested"),
                false,
            ),
            "unpack" => self.unpack(json.only("out in n")),
            "feed" => self.feed(json.only("in n root")),
            "take" => self.take(json.only("out runs")),
            "handover" => self.hand_over(json.only("outs phi x cells addresses words folder")),
            "bind" => self.bind(json.only("")),
            "once" => self.once(json.only("stack bound")),
            "tie" => self.tie(json.only("stack total tails z in skip pad")),
            "matrix" => self.matrix(json.only("out fixed slots dealings range width")),
            "weighindex" => self.weigh_index(json.only("out rows z len tensors matrix bits block file gates bytes height width")),
            "transpose" => self.transpose(json.only("matrix zeta places block out constant")),
            "turns" => {
                let [n, fill, work] = ["n", "fill", "work"].map(|key| json.only("n fill work")[key].size());
                self.transcript.turns::<F>(n * fill, fill, work);
            }
            "layout" => self.layout(json.only("out spans least depth parent last")),
            "batch" => self.batch(json.only("count salt stacks masks verdicts")),
            "reveal" => self.reveal(json.only("values k bits")),
            _ => self.compute(line),
        }
    }

    fn forget(&mut self, i: usize) {
        // SAFETY: its last user has ended.
        unsafe {
            _ = (self.commitments.take(i), self.roots.take(i), self.matrices.take(i), self.terms.take(i));
            #[cfg(feature = "chain")]
            self.folded.take(i);
            self.memory.buffers.at(i).clear();
        }
    }

    /// Reads a sum-check's messages.
    fn hear(&mut self, line: &Line) -> Heard {
        let &Line { op, ref json, .. } = line;
        match (op, json.get("prime")) {
            ("lanes", _) => {
                let keys =
                    "work sides block numbers tables lambda cardw out masks maskw phi r coef along values at pads told";
                self.sumcheck::<F>(op, json.only(keys))
            }
            #[cfg(feature = "chain")]
            _ if self.memory.is_over_g(line) => parallel::with_g(true, || {
                self.sumcheck::<G>(op, json.only("rounds work degree summands masks maskw phi r coef"))
            }),
            (_, None) => {
                self.sumcheck::<F>(op, json.only("rounds steep last work fills degree summands masks maskw phi r coef"))
            }
            (_, Some(prime)) => {
                ensure!(self.prime == Some(prime.text()), "its prime is not the newest");
                self.sumcheck::<R>(op, json.only("rounds last work degree summands masks maskw phi r coef prime"))
            }
        }
    }

    fn answer(&self, line: &Line, heard: &Heard, part: usize) {
        let json = &line.json;
        #[cfg(feature = "chain")]
        if self.memory.is_over_g(line) {
            return parallel::with_g(true, || self.conclude::<G>(json, heard, part));
        }
        if json.get("prime").is_some() {
            self.conclude::<R>(json, heard, part)
        } else {
            self.conclude::<F>(json, heard, part)
        }
    }

    /// What has to go in turn of a line that may run later.
    fn begin(&mut self, Line { op, json, .. }: &Line) {
        match *op {
            "feed" => self.reserve(json),
            "latetape" => self.next_routine(json),
            _ => {}
        }
    }

    /// Only reads the messages of a binary line.
    fn pass(&mut self, Line { op, json, .. }: &Line) {
        match *op {
            "bitfold" => self.bit_fold(json, true),
            "bitopen" => self.bit_open(json, true),
            "bitend" => self.bit_end(json, true),
            _ => {}
        }
    }

    /// A machine on the same buffers, for a line that needs nothing else but the transcript.
    fn beside(&self, transcript: Transcript) -> Machine {
        let (bits, judges, opening, stacks, ids, phis, routines) = Default::default();
        Machine { transcript, bits, judges, opening, stacks, ids, phis, routines, ..*self }
    }

    fn run(&mut self, client: &[Line], mut beside: Option<&mut compile::Compiler>) {
        let scope = bill::enter(1);
        let lives = self.lifetimes(client);
        drop(scope);
        if !self.options.trace
            && !self.options.time
            && self.options.ahead > 0
            && (self.header.get("pools").is_none() || self.options.thin())
            && beside.is_none()
            && parallel::cores() > 1
        {
            return self.run_abreast(&lives);
        }
        let traced = self.lines.iter().filter(|line| self.options.trace && line.op == "sumcheck");
        self.phis = traced.map(|line| (line.json["phi"]["b"].text(), &line.json["phi"])).collect();
        let mut seconds = BTreeMap::new();
        for (i, line) in self.lines.iter().enumerate() {
            let (start, _) = (Instant::now(), move_to(&line.place));
            self.begin(line);
            if let Some(compiler) = &mut beside {
                let mark = self.transcript.again();
                self.execute(line);
                compiler.step(line, Some(mark));
                line.uses.iter().flatten().for_each(|&x| self.release(x, &lives));
                continue;
            }
            self.step(i, None, &lives);
            let took = start.elapsed().as_secs_f64();
            *seconds.entry(line.op).or_insert(0.0) += took;
            if self.options.time && took > 0.2 {
                eprintln!("{took:8.3} s  {}", line.place.to_string().escape_default());
            }
        }
        if self.options.time {
            seconds.iter().for_each(|(op, total)| eprintln!("{total:8.3} s  every {op}"));
            eprintln!("{} lines were put off", self.lines.iter().filter(|line| line.put_off).count());
        }
    }

    fn trace(&mut self, line: &Line) {
        if self.options.trace {
            line.json.strings(&mut |name| {
                if let Some(now) =
                    self.phis.get(name).and_then(|spot| self.memory.shared_of("field g127", spot, 1).peek(0))
                    && self.phi.replace(now) != Some(now)
                {
                    println!("{}: {name} {}", line.place, now.0);
                }
            });
        }
    }

    /// Runs a request's lines. They write only buffers of their own, which the next request finds undefined again.
    fn serve(&mut self, request: &Request, client: &[Line]) {
        let takes = |lines: &&[Line]| lines[0].op != "input" || numbers(&lines[0].json).contains(&request.number);
        let lines: Vec<&Line> = client.chunk_by(|_, next| next.op != "input").filter(takes).flatten().collect();
        ensure!(lines.iter().any(|line| line.op == "input"), "no input takes request {}", request.number);
        let outs = lines.iter().filter_map(|line| line.json.get("out")).map(|out| out.get_or_self("b"));
        for out in outs.clone() {
            ensure!(!self.memory.buffer(out, "field list").is_held(), "a request's line writes {}", out.text());
        }
        let scope = bill::enter(1);
        self.judge(lines.iter().filter(|line| line.op == "input").map(|line| &line.json), request);
        drop(scope);
        for line in &lines {
            let _s = bill::enter(line.number);
            PLACE.set(Place::Text(format!("{}, request {}", line.place, request.number)));
            match line.op {
                "input" => self.input(
                    line.json.only("first count rows vocabulary start spans depths marked values table w out"),
                    request,
                ),
                _ => self.compute(line),
            }
        }
        outs.for_each(|out| self.forget(self.memory.buffers.numbering()[out.text()]));
    }
}

/// Asks the processor itself, as the compiler takes for granted what the build names.
#[cfg(target_feature = "avx2")]
fn fits_the_processor() -> bool {
    use std::arch::x86_64::__cpuid_count as ask;
    let has = |word: u32, bits: u32| word & bits == bits;
    ask(0, 0).eax >= 7
        && has(ask(1, 0).ecx, 0x3840_1002)
        && has(ask(7, 0).ebx, if cfg!(target_feature = "avx512f") { 0xd003_0128 } else { 0x128 })
        && has(ask(0x8000_0001, 0).ecx, 0x20)
}

fn main() {
    #[cfg(target_feature = "avx2")]
    if !fits_the_processor() {
        _ = std::io::stderr()
            .write(b"NO VERDICT: this build needs a newer processor. Build it again on this machine.\n");
        std::process::exit(3)
    }
    run()
}

#[inline(never)]
fn run() {
    std::panic::set_hook(Box::new(|panic| stop(3, panic.to_string().replace('\n', " "))));
    // SAFETY: the call reads no memory.
    #[cfg(target_os = "linux")]
    assert!(unsafe { prctl(4, 0usize) } == 0, "core files can't be turned off");
    if std::env::args().skip(1).eq(["--version"]) {
        return println!(env!("CARGO_PKG_VERSION"));
    }
    PLACE.set(Place::Text("at the start".into()));
    let (start, options) = (Instant::now(), Options::new(std::env::args().skip(1)));
    let program = read_file(&options.files[0]);

    PLACE.set(Place::Text("line 1".into()));
    let lines = text_lines(program);
    bill::start(lines.len(), options.bill);
    drop(bill::enter(1));
    let Some((header, body)) = lines.split_first() else { panic!("the program is empty") };
    let header: &Json = Box::leak(Json::parse(header).into());
    header.only("format name cards toy link folds plan uncertified model safeguard form guards reads index described written taped states score listed shut config tape pools late routines picks thin texts");
    header.get("tape").map(|_| tape::start(header));
    let cards = header["cards"].size();
    assert!(header["format"].size() == 4 && [1, 2, 4, 8].contains(&cards), "the header is malformed");
    let named = header.get("plan").is_some() && options.thin() && !header.or("toy", false);
    assert!(!named || transcript::is_blind(), "a verifier program names no other digest");
    // Only the verifier's own run refuses malformed lines, so no tape is compiled without one.
    let blind = header.get("tape").is_some() || options.blind.is_some();
    let digest = std::thread::spawn(move || {
        let _s = bill::enter(1);
        hash(&[program], Tag::File)
    });
    let scope = bill::enter(1);
    let (mut memory, mut common, mut client) = load(cards, body);
    drop(scope);
    PLACE.set(Place::Text("line 1".into()));
    let scores = client.iter().any(|line| line.op == "input");
    assert!(header.or("score", !scores as usize) == 1, "the header is malformed: another version of the score");
    assert!(header.get("listed").is_some_and(|x| x.list().len() == 2) || !scores, "the header is malformed: it lists no scores");
    let kind = [header.or("link", false) as u8, 0];
    let unproved =
        options.files.len() == 1 || common.iter().any(|x| x.op == "once" && x.json["stack"].text() == "index");
    let scope = bill::enter(1);
    if header.get("routines").is_some() {
        compile::routines::compile(header, memory, common.leak(), &options.tape.unwrap());
    }
    if options.inputs {
        tape::ahead_of_handover(&mut common, memory.buffers.numbering().len());
        client.clear();
    } else if !options.values {
        form::check(&memory, &common, &client);
    }
    let count = |op| common.iter().filter(|line| line.op == op).count();
    let opens = options.openings.is_some() || options.committed.is_some();
    assert!(!opens || count("reveal") > 0, "it reveals no bits");
    let only_whole = "lanes at words bind matrix transpose weighindex tapes order";
    assert!(!options.thin() || !unproved && only_whole.split(' ').all(|op| count(op) == 0), "this instruction is none of PROGRAM.thin");
    let layout = options.layout.as_deref().filter(|_| !options.thin() || count("layout") > 0);
    assert!(layout.is_some() || !options.thin() || count("layout") == 0, "--layout is missing");
    OWN.store(false, Relaxed);
    let proof = match options.files.get(1) {
        Some(x) if options.inputs && x == "-" => transcript::follow(),
        Some(x) => start_of(x, 1 << 30),
        None if blind => transcript::blind(options.blind),
        None => &[],
    };
    ensure!(proof.len() < 1 << 30, "the proof is too large");
    let layout = layout.map_or(&[][..], read_handed);
    let shadow = options.tape.is_some() && header.get("tape").is_none();
    let (requests, shown) = options.read_requests();
    PLACE.set(Place::Text("the program".into()));
    let laid = shadow && common.iter().any(|line| line.op == "transpose" || line.json.get("prime").is_some());
    let looks = lazy::put_off(
        &mut memory,
        &mut common,
        &client,
        options.factored.unwrap_or(if laid || options.thin() { 1 << 50 } else { 1 << 12 }),
    );
    drop(scope);
    let common: &[Line] = common.leak();
    let mut beside = shadow.then(|| compile::Compiler::new(header, memory, common));
    if let Some(mut compiler) = beside.take_if(|_| options.files.len() == 1 && !blind) {
        compiler.plan(common);
        compiler.finish(&options.tape.unwrap());
        std::process::exit(6)
    }
    let count = |op| common.iter().filter(|line| line.op == op).count();
    let trace = options.trace;
    let mut machine = Machine {
        layout,
        firsts: &[],
        words: options.words.as_deref().map_or(&[], read_file),
        options: Box::leak(options.into()),
        header,
        program: digest.join().unwrap(),
        lines: common,
        memory,
        transcript: Transcript::new(proof, trace),
        batch: batch::Batch::default(),
        shown,
        bits: None,
        judges: Default::default(),
        matrices: Table::new(memory.buffers.numbering()),
        commitments: Table::new(memory.buffers.numbering()),
        roots: Table::new(memory.buffers.numbering()),
        #[cfg(feature = "chain")]
        folded: Table::new(memory.buffers.numbering()),
        terms: Table::new(memory.buffers.numbering()),
        looks: Box::leak(looks.into()),
        prime: None,
        routines: Default::default(),
        fed: None,
        opening: None,
        stacks: HashMap::new(),
        ids: BTreeMap::new(),
        index: None,
        phis: BTreeMap::new(),
        phi: None,
    };
    let own = hex(&machine.program);
    let labelled = ["written", "described"].iter().any(|x| header.get(x).is_some());
    let provers = header.get("plan").is_some() && !machine.options.thin() && !unproved;
    let listed = include_str!("../../client/src/road/labelled.txt").lines().any(|x| x.starts_with(&own));
    assert!(!labelled || provers || listed || transcript::is_blind(), "only listed programs have a label");
    let begins = common.iter().position(|line| ["batch", "once"].contains(&line.op));
    let bound = begins.and_then(|i| common.get(i + 1)).is_some_and(|line| line.op == "bind");
    ensure!(bound || count("words") == 0 || count("handover") > 0, "the words are not bound before the coins");
    ensure!(machine.layout.is_empty() || count("layout") > 0, "it has no layout");
    ensure!(machine.shown.is_empty() || count("reveal") > 0, "it reveals no bits");
    if let Some(folder) = machine.options.tape.as_deref().filter(|_| !shadow) {
        if transcript::is_blind() && machine.words.is_empty() {
            let n = 8 * cards * compile::Shape::new(&header["tape"], cards).words;
            machine.words = Vec::from_iter(proof[1..].iter().copied().cycle().take(n)).leak();
        }
        machine.start_compiler(folder);
    }
    (machine.options.thin() && count("handover") > 0).then(|| machine.names_its_tape());
    ensure!(unproved || machine.transcript.read(2) == kind, "the proof's options are not the program's");
    machine.run(&client, beside.as_mut());
    if let Some(folder) = &machine.options.tape {
        let Some(compiler) = beside else { reject!("it hands nothing over") };
        compiler.finish(folder).compare(folder, None, None)
    }
    parallel::all_checked();
    if machine.options.inputs {
        memory::exit(4)
    }
    PLACE.set(Place::Text("at the end".into()));
    assert!(machine.opening.is_none(), "a stack is opened only in part");
    let end = machine.transcript.mark();
    if machine.options.values {
        println!("end {} {}", end.at, hex(&end.state));
        memory::exit(4)
    }
    ensure!(end.at == proof.len(), "{} bytes of the proof are left", proof.len() - end.at);
    ensure!(end.pending == 0, "the last message isn't hashed");

    let opened = |x: &Request| machine.bits.as_ref().is_some_and(|bits| bits.contains_key(&x.number));
    ensure!(count("reveal") == 0 || requests.iter().all(opened), "a request lacks its bits");

    let (mut scores, batch) = (String::new(), start.elapsed().as_secs_f64());
    for request in &requests {
        PLACE.set(Place::Text(format!("request {}", request.number)));
        machine.serve(request, &client);
        let [g, k, e] = request.score;
        scores += &format!("request {}: G {g}, K {k}, E {e}\n", request.number);
    }

    if machine.options.time {
        eprintln!("{batch:8.3} s  the batch\n{:8.3} s  the requests", start.elapsed().as_secs_f64() - batch);
    }
    bill::print();
    if !machine.firsts.is_empty() {
        println!("firsts {}", Vec::from_iter(machine.firsts.iter().map(usize::to_string)).join(" "));
    }
    print!("{scores}");
    machine.bits.iter().flatten().for_each(|(i, bits)| println!("request {i}: bits {bits}"));
    println!("program {} {}", printable(header["name"].text()), hex(&machine.program));
    println!("batch {}", hex(&end.state));
    machine.ids.iter().rev().for_each(|(stack, [id, head])| println!("{stack} {} {}", hex(id), hex(head)));
    let checks = count("check");
    let (bytes, requests, seconds) = (proof.len(), requests.len(), start.elapsed().as_secs_f64());
    ensure!(!transcript::is_blind(), "a blind run gives no verdict");
    let marks = ["toy", "uncertified"].into_iter().filter(|mark| header.or(mark, false));
    let marks: String = marks.map(|mark| format!(" {}", mark.to_uppercase())).collect();
    println!("YES{marks}: {bytes} bytes, {checks} checks, {requests} requests, {seconds:.1} s");
    memory::exit(if marks.is_empty() || machine.options.toy { 0 } else { 3 })
}
