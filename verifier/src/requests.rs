// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The line input: a client's own request, its seal, and its share of the client's check (ENDS.md, sections 1 to 3).
//! In: requests and receipts. Checks: the receipt is this request's, and request and score have an allowed form.

use crate::Machine;
use crate::batch::split;
use crate::field::{F, Field};
use crate::hash::{Digest, Tag, counted, hash};
use crate::json::Json;
use crate::parallel::parallel;
use std::array::from_fn;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

/// 2.75 nats.
const CLIP: usize = 2816;

/// The requests that a line of input is for.
pub fn numbers(line: &Json) -> Range<usize> {
    line["first"].size()..line["first"].size() + line["count"].size()
}

pub struct Request {
    pub number: usize,
    /// The prompt, then the reply.
    tokens: Vec<u32>,
    prompt: usize,
    seed: Vec<u8>,
    temperature: u32,
    pub score: [usize; 3],
    mask: F,
    seal: Digest,
    /// What leads the seal to the batch's root: the name, the verdict and the path.
    way: [Vec<u8>; 3],
}

impl Request {
    /// What was asked and answered comes from the client's own line, the rest from the provider's.
    pub fn new(own: &Json, json: &Json) -> Request {
        _ = [own, json].map(|x| x.only("prompt reply seed temperature extra shared stops limit number score receipt bits opening"));
        ["extra", "shared", "limit"].iter().for_each(|key| _ = json.or(key, 0usize));
        json.get("stops").into_iter().flat_map(Json::list).for_each(|token| _ = token.to::<u32>());
        let [prompt, reply] = ["prompt", "reply"].map(|key| Vec::from_iter(own[key].list().iter().map(Json::to)));
        let (number, seed, temperature) = (json["number"].to::<u32>(), own["seed"].bytes(), own["temperature"].to());
        let fits = !prompt.is_empty() && !reply.is_empty() && seed.len() == 32 && temperature <= 320;
        ensure!(fits, "the request is malformed");
        let words = [&[temperature], &prompt[..], &[reply.len() as u32], &reply].concat();
        let words = Vec::from_iter(words.into_iter().flat_map(u32::to_le_bytes));

        let receipt = json["receipt"].bytes();
        let mut path = &receipt[..];
        let [kind, i, name, verdict, salt, mask, hidden] = split(&mut path, [1, 4, 32, 32, 40, 16, 60]);
        ensure!(kind == [0] && i == number.to_le_bytes() && hidden[40..] == [0; 20], "the receipt is not one for request {number}");
        let length = (prompt.len() as u32 + 9).to_le_bytes();
        let Ok(score) = Vec::from_iter(json["score"].list().iter().map(Json::size)).try_into() else { reject!("the score is malformed") };
        Request {
            seal: hash(&[salt, mask, &hash(&[hidden], Tag::Reply), &length, &seed, &words], Tag::Request),
            way: [name, verdict, path].map(Vec::from),
            mask: F::decode(mask),
            score,
            number: number as usize,
            prompt: prompt.len(),
            tokens: [prompt, reply].concat(),
            seed,
            temperature,
        }
    }

    /// Whether the program lists a grade with this score, and takes the temperature.
    pub fn is_listed(&self, [grades, hottest]: [usize; 2]) -> bool {
        let m = self.tokens.len() - self.prompt;
        let sum = |i: usize| ([0, 4, 8, 16, 32, 64, CLIP][i % 7] * (m + 128)).min(m * CLIP);
        let grade = |i: usize| [sum(i), [0, 1 + m / 1024, m][i / 7 % 3].min(m), i / 21];
        (0..42).any(|i| grades >> i & 1 == 1 && grade(i) == self.score) && self.temperature as usize <= hottest
    }

    /// The sum over v of w[v] D(t, v), for each judge and each row t ahead of these tokens of the reply.
    fn sums(&self, own: Range<usize>, judges: &[&Judge]) -> Vec<Vec<F>> {
        let scaled = |x: &&Judge| Vec::from_iter(x.table.iter().map(|x| x.0 as u64 * self.temperature as u64 / 256));
        let tables = Vec::from_iter(judges.iter().map(scaled));
        // The noise in digits of 24 bits, as far as any is needed.
        let digits = tables.iter().enumerate().flat_map(|(j, table)| [0, 24, 48].map(|shift| (j, shift, table)));
        let digits = digits.filter(|(_, shift, table)| table.iter().any(|x| x >> shift > 0));
        let digits = Vec::from_iter(digits.map(|(j, shift, table)| {
            (j, shift, Vec::from_iter(table.iter().map(|x| (x >> shift) as u32 % (1 << 24))))
        }));
        let seed = self.seed[..].try_into().unwrap();
        let runs = digits.iter().map(|x| judges[x.0].limbs.len()).fold(0, usize::max);
        let some = |rows: Range<usize>| {
            let mut totals = vec![vec![[0u128; 4]; digits.len()]; rows.len()];
            for (run, i) in (0..runs).flat_map(|run| rows.clone().map(move |i| (run, i))) {
                let entries = entries(&seed, self.prompt + i - 1, run);
                for ((j, _, digits), total) in digits.iter().zip(&mut totals[i - rows.start]) {
                    let Some(limbs) = judges[*j].limbs.get(run) else { continue };
                    let sums = weighed(&entries, digits[..].try_into().unwrap(), limbs);
                    total.iter_mut().zip(sums).for_each(|(total, x)| *total += x as u128);
                }
            }
            let finish = |(i, totals): (usize, Vec<[u128; 4]>)| {
                let next = self.tokens[self.prompt + i] as usize;
                let at = (0..256).position(|i| token_at(i) == next % 256).unwrap();
                let chosen = entries(&seed, self.prompt + i - 1, next / 256)[at] as usize;
                let mut sums = Vec::from_iter(
                    judges
                        .iter()
                        .zip(&tables)
                        .map(|(x, table)| x.below[next] - F(table[chosen].into()) * x.below[x.w.len()]),
                );
                for ((j, shift, _), total) in digits.iter().zip(totals) {
                    sums[*j] = sums[*j] + F(1 << shift) * total.iter().rfold(F(0), |sum, &x| sum * F(1 << 32) + F(x));
                }
                sums
            };
            Vec::from_iter(rows.clone().zip(totals).map(finish))
        };
        parallel(own.len(), 4, |rows| some(own.start + rows.start..own.start + rows.end)).concat()
    }
}

/// The entries of the noise table for 256 tokens of row t, in the order of token_at.
#[inline(always)]
fn entries(seed: &Digest, t: usize, run: usize) -> [u32; 256] {
    let hashes = counted::<16, 8>(seed, t as u64 | (run as u64) << 36, 1 << 32, 64);
    let bytes = hashes.map(|words| words.map(u64::to_le_bytes));
    let (words, _) = bytes.as_flattened().as_flattened().as_chunks();
    from_fn(|i| noise_entry(u32::from_le_bytes(words[i])))
}

/// For each l, the sum of the digits that the entries pick, times the halves of the words l.
#[cfg(not(target_feature = "avx2"))]
fn weighed(entries: &[u32; 256], digits: &[u32; 65536], limbs: &[[u64; 4]; 128]) -> [u64; 4] {
    let term =
        |i: usize, l: usize| digits[entries[i] as usize] as u64 * ((limbs[i / 2][l] >> (i % 2 * 32)) as u32 as u64);
    from_fn(|l| (0..256).map(|i| term(i, l)).sum())
}

#[cfg(target_feature = "avx2")]
fn weighed(entries: &[u32; 256], digits: &[u32; 65536], limbs: &[[u64; 4]; 128]) -> [u64; 4] {
    use std::arch::x86_64::*;
    // SAFETY: the processor has these instructions, and the types are plain bits.
    unsafe {
        let mut sums = _mm256_setzero_si256();
        for (&[a, b], &limbs) in entries.as_chunks().0.iter().zip(limbs) {
            let term = |entry, limbs| _mm256_mul_epu32(_mm256_set1_epi32(digits[entry as u16 as usize] as i32), limbs);
            let low = std::mem::transmute(limbs);
            sums = _mm256_add_epi64(sums, _mm256_add_epi64(term(a, low), term(b, _mm256_shuffle_epi32::<0xf5>(low))));
        }
        std::mem::transmute(sums)
    }
}

fn token_at(i: usize) -> usize {
    i / 2 % 16 * 16 + i / 32 * 2 + i % 2
}

/// The entry of the noise table that a word of the hash picks.
#[inline(always)]
fn noise_entry(word: u32) -> u32 {
    let a = word.min(!word);
    let k = a.min(a ^ 0x7fff_ffff);
    // As a float, k shows its bit length and the ten bits after its first. A cleared bit stops any carry from rounding.
    let top = ((k & !(k >> 12)) as i32 as f32).to_bits() >> 13;
    a >> 30 << 15 | top.saturating_sub(126 << 10)
}

/// Weights on the vocabulary and a noise table, which requests share.
pub struct Judge {
    w: Vec<F>,
    table: Vec<F>,
    /// Entry v is the sum of w before v.
    below: Vec<F>,
    /// w in digits of 32 bits, in the order of the entries. A word has those of two tokens.
    limbs: Vec<[[u64; 4]; 128]>,
}

#[derive(Default)]
pub struct Judges {
    all: Vec<Judge>,
    /// Which one a spot w has, and each input line's sums for the latest request.
    of_spot: HashMap<usize, usize>,
    sums: HashMap<usize, Vec<F>>,
}

impl Machine {
    /// Hashes a request's noise once for all of its input lines.
    pub fn judge<'a>(&mut self, lines: impl Iterator<Item = &'a Json>, request: &Request) {
        let Judges { all, of_spot, sums } = &mut self.judges;
        let mut find = |line: &Json, w: &Json| {
            let words = line["vocabulary"].size();
            let [w, table] = [(w, words), (&line["table"], 65536)].map(|(spot, n)| self.memory.shared(spot, n).read());
            all.iter().position(|x| x.w == w && x.table == table).unwrap_or_else(|| {
                ensure!(table.iter().all(|entry| entry.0 < 1 << 54), "the noise table has too large an entry");
                let limb = |w: &[F], i, l| w.get(token_at(i)).map_or(0, |x| (x.0 >> (32 * l)) as u32 as u64);
                let limbs =
                    w.chunks(256).map(|w| from_fn(|i| from_fn(|l| limb(w, 2 * i, l) | limb(w, 2 * i + 1, l) << 32)));
                let mut below = vec![F(0)];
                (0..w.len()).for_each(|v| below.push(below[v] + w[v]));
                all.push(Judge { limbs: limbs.collect(), w, table, below });
                all.len() - 1
            })
        };
        let fit = |line: &&Json| request.tokens.iter().all(|&x| (x as usize) < line["vocabulary"].size());
        let (mut asked, n) = (BTreeMap::<_, Vec<_>>::new(), request.tokens.len());
        for line in lines.filter(fit) {
            let spots = if let Json::List(spots) = &line["w"] { spots } else { std::slice::from_ref(&line["w"]) };
            let (rows, mut start) = (line["rows"].size(), 0);
            ensure!(!spots.is_empty() && rows.is_multiple_of(spots.len()), "w does not divide the rows");
            for (part, w) in (1..).zip(spots) {
                let end = if part < spots.len() { n.min(part * rows / spots.len() + 1) } else { n };
                if let Some(end) = end.checked_sub(request.prompt).filter(|&end| end > start) {
                    let judge = *of_spot.entry(w as *const _ as usize).or_insert_with(|| find(line, w));
                    asked.entry((start, end)).or_default().push((line as *const _ as usize, judge));
                    start = end;
                }
            }
        }
        sums.clear();
        for ((start, end), lines) in asked {
            let judges = Vec::from_iter(BTreeSet::from_iter(lines.iter().map(|line| line.1)));
            let rows = request.sums(start..end, &Vec::from_iter(judges.iter().map(|&j| &all[j])));
            for (line, judge) in lines {
                let j = judges.binary_search(&judge).unwrap();
                sums.entry(line).or_default().extend(rows.iter().map(|row| row[j]));
            }
        }
    }

    pub fn input(&mut self, line: &Json, request: &Request) {
        let (rows, vocabulary, n) = (line["rows"].size(), line["vocabulary"].size(), request.tokens.len());
        let x = |t: usize| request.tokens.get(t).map_or(0, |&x| x as usize);
        let own = |spot, kind| {
            self.memory.shared_of(kind, spot, numbers(line).len()).get(request.number - numbers(line).start)
        };
        let start = 32 * (request.number % line.or("spans", 1usize));
        let shared = line.get("depths").map_or(0, |depths| 32 * own(depths, "list").0 as usize);
        ensure!(shared <= start && shared < request.prompt, "request {} shares too much", request.number);
        let shift = start - shared;
        ensure!(shift + n <= rows + 1 && (0..n).all(|t| x(t) < vocabulary), "request {} does not fit", request.number);
        ensure!(line.or("start", x(0)) == x(0), "request {} starts with a wrong token", request.number);
        let listed = [0, 1].map(|i| self.header["listed"].list()[i].size());
        ensure!(request.is_listed(listed), "request {} has a score or temperature that isn't listed", request.number);
        let [name, verdict, path] = &request.way;
        let path = self.batch.check_leaf(request.number, &request.seal, name, verdict, path);
        ensure!(path.is_empty(), "request {}'s receipt is too long", request.number);

        let sums = &self.judges.sums[&(line as *const _ as usize)];

        let out = self.memory.buffer(&line["out"], "field").shared();
        let marked = line.or("marked", false);
        ensure!(out.len() == 5 + 5 * rows + marked as usize, "the output is of a wrong size");
        if marked {
            out.set(5 + 5 * rows, F((request.seed == [255; 32]).into()));
        }
        let [g, k, e] = request.score.map(|x| F(x as u128));
        out.write(0, [vec![own(&line["values"], "field"), request.mask, g, k, e], vec![F(0); 5 * start]].concat());
        (0..shared).for_each(|t| out.set(5 + 5 * t, F(x(t) as u128)));
        for t in shared..rows - shift {
            let judged = request.prompt <= t + 1 && t + 2 <= n;
            let sum = if judged { sums[t + 1 - request.prompt] } else { F(0) };
            let end = if t + 2 == n { e } else { F(0) };
            out.write(5 + 5 * (shift + t), [F(x(t) as u128), F(x(t + 1) as u128), F(judged.into()), end, sum]);
        }
    }
}
