// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! BLAKE2b-512.
use std::array::from_fn;

pub type Digest = [u8; 32];

trait Word: Copy {
    fn all(x: u64) -> Self;
    fn add(self, other: Self) -> Self;
    fn xor(self, other: Self) -> Self;
    fn rotr64<const C: i32>(self) -> Self;
}

impl Word for u64 {
    fn all(x: u64) -> u64 {
        x
    }

    fn add(self, other: u64) -> u64 {
        self.wrapping_add(other)
    }

    fn xor(self, other: u64) -> u64 {
        self ^ other
    }

    fn rotr64<const C: i32>(self) -> u64 {
        self.rotate_right(C as u32)
    }
}

include!("../../../third_party/blake2/verifier.rs");

/// Takes up to 128 bytes, behind which so many are done.
fn step(h: [u64; 8], block: &[u8], done: usize, last: bool) -> [u64; 8] {
    let mut m = [[0; 8]; 16];
    m.as_flattened_mut()[..block.len()].copy_from_slice(block);
    compress(h, m.map(u64::from_le_bytes), done, last)(u64::from_le_bytes(m[4]))
}

fn bytes(h: [u64; 8]) -> Digest {
    *h.map(u64::to_le_bytes).as_flattened().first_chunk().unwrap()
}

pub fn hash(x: &[u8]) -> Digest {
    bytes(whole(x).0.map(|[x]| x))
}

pub fn whole(x: &[u8]) -> ([[u64; 1]; 8],) {
    let ends = (0..x.len().max(1)).step_by(128).map(|at| (at, x.len().min(at + 128)));
    (ends.fold(START, |h, (at, end)| step(h, &x[at..end], end, end == x.len())).map(|x| [x]),)
}

fn with_tag(parts: &[&[u8]], tag: u8) -> Vec<u8> {
    let mut x = Vec::with_capacity(256);
    parts.iter().for_each(|part| x.extend(*part));
    match x.len() % 2 {
        0 => x.push(tag),
        _ => x.extend([0, tag + 128]),
    }
    x
}

pub fn tagged(parts: &[&[u8]], tag: u8) -> Digest {
    hash(&with_tag(parts, tag))
}

/// As tagged, for a file that needn't fit into memory. The tag follows, so no block of the file alone is the last.
pub fn tagged_file(mut file: impl std::io::Read, tag: u8) -> std::io::Result<Digest> {
    use std::io::Read;
    let (mut h, mut done) = (START, 0);
    loop {
        let mut part = vec![];
        let last = Read::take(&mut file, 1 << 20).read_to_end(&mut part)? < 1 << 20;
        let part = if last { with_tag(&[&part], tag) } else { part };
        for (i, block) in part.chunks(128).enumerate() {
            done += block.len();
            h = step(h, block, done, last && 128 * (i + 1) >= part.len());
        }
        if last {
            return Ok(bytes(h));
        }
    }
}

#[test]
fn a_file_hashes_as_its_bytes() {
    for n in [0, 1, 126, 127, 128, 255, (1 << 20) - 1, 1 << 20, (1 << 20) + 127, (1 << 21) + 128] {
        let x = Vec::from_iter((0..n).map(|i: usize| (i * 7 + i / 251) as u8));
        assert_eq!(tagged_file(&x[..], 9).unwrap(), tagged(&[&x], 9));
    }
}

/// tests/keyed.py has the number from Python's BLAKE2b.
#[test]
fn all_short_lengths_hash_alike() {
    let x = Vec::from_iter((0..1025).map(|i: usize| (i * 7 + i / 251) as u8));
    let all = Vec::from_iter((1..=x.len()).flat_map(|n| hash(&x[..n])));
    let digits = String::from_iter(hash(&all).map(|x| format!("{x:02x}")));
    assert_eq!(digits, "8e6b16072ac97867dbdde3c3a497a15164f6df8ef2b7825077ce3bfe39e1f5d0");
}
