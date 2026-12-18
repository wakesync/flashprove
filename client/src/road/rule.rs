// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The word on a reply and on a group of replies. The numbers were set on other functions of the same models.
//!
//! A request is the client's own: prompt, reply (empty if none came), seed, temperature, limit, ending (run/text.py), cut (on the
//! provider's word, or a token has no text), state, and score, which is [G, K, E] of a proof that passed, or null.
use crate::hash::{hash, whole};
use crate::value::{Bool, Value};
use std::collections::{BTreeMap, HashMap, HashSet};

pub const LEAST: u64 = 30;
// Scores count 256ths of a nat here.
const CLIP: u64 = 704;
const SLACK: u64 = 128;
const FULL: u64 = 64;
const LONG: u64 = 1024;
const OTHER: usize = 2;
const ALL: usize = 7;

/// a is the score's class, or 0 without a proof. The kinds are greedy, drawn at temperature 1, and other.
#[derive(Clone, Copy)]
struct Row<'a> {
    r: &'a Value,
    number: usize,
    ask: usize,
    kind: usize,
    n: u64,
    a: u64,
    exact: bool,
    unbounded: bool,
    far: u64,
    cut: bool,
    ended: bool,
    doubted: bool,
    empty: bool,
    pending: bool,
}
type Rows<'a> = Vec<Row<'a>>;

fn price(n: u64, a: u64) -> u64 {
    (CLIP * n).min(n + SLACK << a - 1)
}

fn row(r: &Value, number: usize, ask: usize) -> Row<'_> {
    let (n, ending, score) = (r["reply"].items().len() as u64, r["ending"].text(), r["score"].numbers::<u64>());
    let [g, far, e] = score.clone().map_or([0; 3], |x| x.try_into().expect("a score has three numbers"));
    let (ended, near) = (ending == "finished", e == 1 || g == 0);
    let a = (1..6).find(|&a| g <= 4 * price(n, a)).unwrap_or(6);
    let cut = r["cut"] == Bool(true) || ending == "closed" || !ended && r["limit"].number().is_none_or(|most: u64| n < most);
    let empty = ended && n == 1;
    let proved = score.is_some() && !ending.is_empty() && n > 0 && (!empty || a == 1 && near);
    let kind = [0, 256].iter().position(|&x| r["temperature"].number() == Some(x)).unwrap_or(OTHER);
    let (a, exact, unbounded) = (a * proved as u64, proved && g == 0, g == 4 * CLIP * n);
    let (ended, cut, pending) = (ended && !cut, cut && n > 0, r["state"].text() == "pending");
    Row { r, number, ask, kind, n, a, exact, unbounded, far, cut, ended, doubted: ended && !near, empty, pending }
}

/// The word, and whether it is a pass.
pub fn reply(r: &Value) -> (String, bool) {
    let x = row(r, 0, 0);
    let word = match () {
        _ if x.exact && x.cut => "exact, but it is cut short, or a token has no text",
        _ if x.exact => "exact",
        _ if x.empty && x.a == 0 => "not judged: empty, and not the model's near choice, so it counts as no reply",
        _ if x.empty => "not judged: empty",
        _ if x.a == 0 && x.n > 0 && !r.has("ending") => "not judged: no honest reply ends so",
        _ if x.a == 0 => "not judged: not proved",
        _ if x.kind == OTHER => "not judged: another temperature",
        _ if x.cut => "not passed, which accuses nobody: it is cut short, or a token has no text",
        _ if x.unbounded => "not passed, which accuses nobody: its score is over the limit",
        _ if x.n < FULL && (x.doubted || r["prompt"].len() as u64 > LONG || x.n + SLACK << x.a - 1 > 24 * x.n) => "too short to tell",
        _ if x.doubted => "consistent, ending not confirmed",
        _ => "consistent",
    };
    (word.into(), ["exact", "consistent"].contains(&word))
}

/// A probe that is proved counts as no reply.
fn rows<'a>(requests: &[&'a Value]) -> Rows<'a> {
    let mut asks = HashMap::new();
    let all = requests.iter().enumerate().map(|(i, r)| row(r, i + 1, *asks.entry(hash(r["prompt"].to_string().as_bytes())).or_insert(i)));
    all.filter(|x| !x.r.has("probe") || !x.r.has("score")).collect()
}

/// The words, and 0 for a pass, 4 for an alarm, 5 while proofs are due, or else 2. The requests are all that the client sent, in their order.
/// The salt, which the provider never sees, picks which reply to a repeated prompt is judged.
pub fn group(requests: &[&Value], salt: &str, line_alarm: bool) -> (String, i32) {
    let rows = rows(requests);
    let (waits, (word, rings)) = (rows.iter().any(|x| x.pending), pooled(rows, salt, line_alarm));
    let (words, code) = match word {
        Incomplete if rings => ("incomplete: a reply or a proof is missing, and an ALARM", 4),
        Incomplete => ("incomplete: a reply or a proof is missing", 2),
        Over if rings => ("ALARM", 4),
        _ if waits => ("pending: replies or proofs are still due", 5),
        Over => ("not passed, and no alarm", 2),
        Few => ("no verdict: too few, too short or too far one by one", 2),
        Passed => ("passed", 0),
    };
    (words.into(), code)
}

#[derive(PartialEq)]
enum Word {
    Passed,
    Over,
    Few,
    Incomplete,
}
use Word::*;

fn of<'a>(rows: &[Row<'a>], fits: impl Fn(&Row) -> bool) -> Rows<'a> {
    rows.iter().copied().filter(fits).collect()
}

fn sum(rows: &[Row], f: impl Fn(&Row) -> u64) -> u64 {
    rows.iter().map(f).sum()
}

/// The word, and whether an alarm rings, also among the proved replies alone.
fn pooled(mut rows: Rows, salt: &str, line_alarm: bool) -> (Word, bool) {
    let mut seeds = HashSet::new();
    rows.iter_mut().for_each(|x| x.a *= (x.kind == 0 || x.a == 0 || seeds.insert(x.r["seed"].text())) as u64);
    let ((word, flagged, kinds), proved) = (line(&rows, salt), of(&rows, |x| x.a > 0));
    let read = kinds[0].read as usize + 2 * kinds[1].read as usize;
    let rings = flagged && (line_alarm || far(&proved, read, false, false));
    if word == Incomplete {
        return (word, rings || pooled(proved, salt, line_alarm).1);
    }
    let many_open = kinds.iter().any(|k| k.read && k.open > 1 + k.n / 100);
    if word == Passed && (rows.len() > 100 && far(&proved, read, true, false) || many_open) {
        return (Over, false);
    }
    let rest = Vec::from_iter(rows.iter().filter(|x| !x.empty).map(|&x| Row { cut: false, ..x }));
    if word == Passed && rest.len() < rows.len() {
        // Empty replies lend room.
        let enough = line(&rest, salt).2.iter().zip(&kinds).all(|(fewer, k)| !k.read || fewer.n >= LEAST);
        return (if enough && pooled(rest, salt, line_alarm).0 == Passed { Passed } else { Few }, false);
    }
    (word, rings)
}

/// The word by the line alone, whether one of its bars is passed, and its sums.
fn line(rows: &[Row], salt: &str) -> (Word, bool, [Sums; 2]) {
    let (mut picks, mut drawn) = (HashMap::new(), of(rows, |x| x.kind != OTHER));
    drawn.sort_by_cached_key(|x| hash(format!("pick\n{salt}\nrequest-{:08}\t", x.number).as_bytes()));
    drawn.iter().for_each(|x| _ = picks.entry(x.ask).or_insert(x.number));
    let (rows, proved) = (of(rows, |x| !x.pending), of(rows, |x| x.a > 0));
    let kinds = [0, 1].map(|k| sums(&of(&proved, |x| x.kind == k && picks[&x.ask] == x.number)));
    let beside = of(&proved, |x| x.kind == OTHER || picks[&x.ask] != x.number || !kinds[x.kind].read);
    let once = |all: bool| {
        let names = rows.iter().filter(|x| x.kind != OTHER && (all || x.cut));
        HashSet::<_>::from_iter(names.map(|x| (x.kind, if x.kind == 0 { x.ask } else { x.number }))).len()
    };
    let flagged = kinds.iter().any(|k| k.over)
        || opened(&beside) > 1 + 64 * beside.len() as u64 / 1000
        || doubtful(&beside)
        || doubtful(&proved)
        || once(false) > 1 + once(true) / 1000;
    let good = kinds.iter().all(|k| k.n < LEAST || k.good) && kinds.iter().any(|k| k.read) && few_open(&proved);
    let word = match () {
        _ if proved.len() < rows.len() => Incomplete,
        _ if flagged => Over,
        _ if good => Passed,
        _ => Few,
    };
    (word, flagged, kinds)
}

fn opened(rows: &[Row]) -> u64 {
    sum(rows, |x| x.a / 6)
}

fn doubtful(rows: &[Row]) -> bool {
    let ended = of(rows, |x| x.ended && x.kind != OTHER);
    sum(&ended, |x| x.doubted as u64) > 3 + 24 * ended.len() as u64 / 1000
}

fn few_open(rows: &[Row]) -> bool {
    1000 * sum(rows, |x| x.a / 6 * x.n) <= 50 * sum(rows, |x| x.n)
}

struct Sums {
    n: u64,
    open: u64,
    read: bool,
    over: bool,
    good: bool,
}

/// The line is 7.75.
fn sums(rows: &[Row]) -> Sums {
    let (n, words, open) = (rows.len() as u64, sum(rows, |x| x.n), opened(rows));
    let (read, longer) = (n >= LEAST && words >= FULL * n, words > LONG * n);
    let over = 4 * sum(rows, |x| price(x.n, x.a)) > 31 * (words + SLACK * n)
        || sum(rows, |x| x.a / 6 * x.n) > 1024 + 4 * words / 1000
        || !longer && 100 * sum(rows, |x| x.far.min(1)) > 80 * n
        || open > 1 + 64 * n / 1000
        || doubtful(rows);
    let means = sum(rows, |x| (price(x.n, x.a) * 4096).div_ceil(x.n + x.n.min(SLACK)).min(32 * 4096));
    let good = read && !longer && few_open(rows) && means <= 31 * 1024 * n;
    Sums { n, open, read, over: read && over, good }
}

/// Whether the proved replies lie far past the line: two thirds are open, or they ignore their seeds. Sets of kinds are bits.
fn far(rows: &[Row], read: usize, newest_only: bool, again: bool) -> bool {
    fn kinds<'a>(rows: &[Row<'a>], set: usize) -> Rows<'a> {
        of(rows, |x| set >> x.kind & 1 == 1)
    }
    let open = |x: &Row| x.unbounded && (again || x.kind == OTHER);
    let all = Vec::from_iter(rows.iter().map(|x| Row { a: if open(x) { 6 } else { x.a }, ..*x }));
    let many = |rows: &[Row]| open_prompts(rows) > (|n: i64| (2 * n / 3).max(10 + n / 3))(mean(rows, |_| 0).len() as i64);
    let (full, mut drawn) = (of(&all, |x| x.n >= FULL && !again), kinds(&all, 2));
    if !newest_only && if again { sum(&drawn, |x| x.n) < FULL * drawn.len() as u64 } else { read < 2 } {
        drawn.clear();
    }
    let parts = |sets: &[usize]| Vec::from_iter([&all, &full].iter().flat_map(|its| sets.iter().map(|&k| kinds(its, k))));
    let rest = of(rows, |x| x.n > 1 || !x.ended);
    !newest_only && (many(&kinds(&all, ALL - read)) || parts(&[1, 2, 4, ALL]).iter().any(|x| many(x)) || untied(&drawn, 0))
        || untied(newest(&drawn), FULL * !newest_only as u64)
        || parts(&[1, 2, ALL]).iter().any(|x| many(newest(x)))
        || rest.len() < rows.len() && far(&rest, 0, newest_only, true)
}

/// One number a prompt.
fn mean(rows: &[Row], f: impl Fn(&Row) -> i64) -> Vec<i64> {
    let mut by = BTreeMap::new();
    for x in rows {
        let (total, n) = by.entry(x.ask).or_insert((0, 0));
        (*total, *n) = (*total + f(x), *n + 1);
    }
    by.values().map(|(total, n)| total.div_euclid(*n)).collect()
}

fn open_prompts(rows: &[Row]) -> i64 {
    mean(rows, |x| x.a as i64 / 6 * 1024).iter().sum::<i64>() / 1024
}

/// The replies to the last 100 prompts, if there are more.
fn newest<'a, 'b>(rows: &'b [Row<'a>]) -> &'b [Row<'a>] {
    let mut seen = HashSet::new();
    rows.iter().rposition(|x| seen.insert(x.ask) && seen.len() > 100).map_or(&[], |i| &rows[i + 1..])
}

/// Whether the replies are dear or often open, and the noise at their tokens is no higher than chance makes it.
fn untied(rows: &[Row], least: u64) -> bool {
    let mut prices = Vec::from_iter(mean(rows, |x| price(x.n, x.a) as i64).into_iter().zip(mean(rows, |x| x.n as i64)));
    prices.sort();
    let (n, words) = (prices.len(), prices.iter().map(|x| x.1 as i128).sum::<i128>());
    let dear = |n: usize| prices[..n].iter().map(|(price, words)| 2 * price - 31 * (words + SLACK as i64)).sum::<i64>() > 0;
    n as u64 >= LEAST
        && words >= (least * n as u64).into()
        && (dear(n) && dear(n - 3) || open_prompts(rows) > 8 + 64 * n as i64 / 1000)
        && (|d: i128| d < 0 || 5 * d * d < 74 * words << 32)(
            mean(rows, |x| lift(x.r).min((x.n as i64) << 16)).iter().sum::<i64>().into(),
        )
}

/// The noise at a reply's tokens, less its mean, in 2^-16 nats.
fn lift(r: &Value) -> i64 {
    let seed = r["seed"].text();
    let seed = Vec::from_iter((0..32).map(|i| u8::from_str_radix(&seed[2 * i..][..2], 16).unwrap()));
    let noise = |(v, t): (u32, u32)| {
        let block = whole(&[&seed[..], &t.to_le_bytes(), &(v >> 4).to_le_bytes(), b"@"].concat());
        let w = (block.0[v as usize % 16 / 2][0] >> v % 2 * 32) as u32;
        let (x, last) = (w.min(!w), u32::MAX >> 1);
        let k = x.min(last - x);
        let low = (1 << 21u32.saturating_sub(k.leading_zeros())) - 1;
        let ends = [k & !low, k | low].map(|k| gumbel(if x >> 30 == 1 { last - k } else { k } as u128));
        (ends[0] + ends[1] >> 33) as i64 - 264_958
    };
    r["reply"].numbers().unwrap().into_iter().zip(r["prompt"].len() as u32 - 1..).map(noise).sum()
}

/// As in functions/ends/gumbel.py.
fn gumbel(x: u128) -> u128 {
    let round = |y: u128| match 104u32.checked_sub(y.leading_zeros()) {
        Some(cut @ 1..) => y + (1 << cut - 1) - 1 + (y >> cut & 1) >> cut << cut,
        _ => y,
    };
    let minus_ln = |y: u128, point: u128| {
        let (mut log, mut w) = (y.ilog2() as u128, y << 63 - y.ilog2());
        for _ in 0..48 {
            w *= w;
            (log, w) = (2 * log + (w >> 127), w >> 63 + (w >> 127));
        }
        195_103_586_505_167 * ((point << 48) - log) >> 48
    };
    let u = round(round(x) * 0xff_ffff).max(0xff_ffff);
    if u < 1 << 39 { minus_ln(u, 60) } else { minus_ln(minus_ln((1 << 55) - u, 55), 53) }
}

/// A probe asks greedily for one more token in place of a reply's end. The count is no verdict.
pub fn probes(requests: &[&Value]) -> Option<String> {
    let mut counts = BTreeMap::new();
    for x in requests.iter().filter(|r| r.has("probe")).map(|r| row(r, 0, 0)) {
        let word = match () {
            _ if x.pending => "pending",
            _ if !x.r.has("score") => "missing",
            _ if !x.empty => "went on",
            _ if x.a == 1 => "shown",
            _ => "far",
        };
        *counts.entry((x.r["probe"].text(), word)).or_insert(0) += 1;
    }
    let told = Vec::from_iter(counts.iter().map(|((kind, word), n)| format!("{kind} {word} {n}")));
    (!told.is_empty()).then(|| format!("ends probed: {}; after a drawn end an honest model often goes on", told.join(", ")))
}

/// The running alarm: sums that follow the requests in their order. The key band comes from run/ask.py.
pub fn running(requests: &[&Value]) -> (String, i32) {
    let table = Value::read(include_str!("alarm.json")).unwrap();
    let (mut sums, mut seen, mut missed) = (vec![0; table["sums"].items().len()], HashSet::new(), -20);
    let rows = of(&rows(requests), |x| !x.pending && x.kind != OTHER);
    let new = rows.iter().filter(|x| seen.insert((x.ask, x.kind, if x.kind == 0 { "" } else { x.r["seed"].text() })));
    for (x, i) in new.zip(0..) {
        if x.a == 0 && i - missed < 20 {
            continue;
        }
        missed = if x.a == 0 { i } else { missed };
        let Some(band) = x.r["band"].number::<u64>() else { return ("no running alarm without the texts".into(), 2) };
        let far = if x.a == 0 { 3 } else { x.far.min(1) + (x.far > 1 + x.n / LONG) as u64 };
        for (sum, weights) in sums.iter_mut().zip(table["sums"].items()) {
            let own = weights.items()[if x.n <= FULL { 0 } else { 1 + usize::try_from(band).unwrap() }].items();
            let weight = own.get(if own.len() == 3 { far } else { (x.a + 6) % 7 } as usize).and_then(Value::number);
            *sum = (*sum + weight.unwrap_or(0)).max(0);
            if Some(*sum) >= table["most"].number() {
                return (format!("running ALARM at request {}", x.number), 4);
            }
        }
    }
    ("no running alarm".into(), 2)
}

/// For tests/rule.py: each line is a salt and requests.
pub fn trial(text: &str) -> Vec<String> {
    let one = |case: Value| {
        let rows = Vec::from_iter(case["rows"].items());
        let [plain, strict] = [false, true].map(|x| group(&rows, case["salt"].text(), x).0);
        Vec::from_iter([plain, strict].into_iter().chain(rows.iter().map(|r| reply(r).0))).join("|")
    };
    text.lines().map(|line| one(Value::read(line).expect("bad JSON"))).collect()
}
