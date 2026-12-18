// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! narrow FILE rewrites a linked module for engines without 64-bit WebAssembly: words keep 64 bits, and the memory and the table get 32.
//! It follows the binary format in WebAssembly's specification, and stops at what it doesn't know. Not translated or proved.
const I32: u8 = 0x7f;
const I64: u8 = 0x7e;
const V128: u8 = 0x7b;

struct Part<'a> { from: &'a [u8], to: Vec<u8> }

fn leb(x: usize) -> Vec<u8> {
    if x < 128 { vec![x as u8] } else { [vec![x as u8 | 128], leb(x >> 7)].concat() }
}

impl<'a> Part<'a> {
    fn skip(&mut self, n: usize) -> &'a [u8] {
        self.from.split_off(..n).unwrap()
    }

    fn bytes(&mut self, n: usize) {
        let x = self.skip(n);
        self.to.extend(x)
    }

    fn length(&self) -> usize {
        self.from.iter().position(|&x| x < 128).unwrap() + 1
    }

    /// It must have no more than 32 bits.
    fn read(&mut self) -> usize {
        self.skip(self.length()).iter().rfold(0u32, |x, b| x.strict_mul(128) + (b & 127) as u32) as usize
    }

    fn number(&mut self) -> usize {
        let x = self.read();
        (self.to.extend(leb(x)), x).1
    }

    fn list(&mut self) -> usize {
        let n = self.number();
        (self.bytes(n), n).1
    }

    /// The last 16 MiB stay outside, where a stack that runs below 0 arrives.
    fn limits(&mut self, wide: u8) {
        assert!(self.skip(1) == [wide]);
        self.to.push(wide - 4);
        assert!((self.number(), self.number()).1 <= 0xff00);
    }

    /// Copies an instruction, and gives the types of its operands from the first address on, with 0 for those that get 32 bits.
    fn instruction(&mut self) -> Vec<u8> {
        let op = self.from[0] as usize;
        self.bytes(1);
        let op = if op < 0xfc { op } else { op << 12 | self.number().min(0xfff) };
        match op {
            0 | 1 | 5 | 0x0b | 0x0f | 0x1a | 0x1b | 0x45..=0xc4 | 0xfc000..=0xfc007 | 0xfd00e..=0xfd014 | 0xfd023..=0xfd053 | 0xfd05e..=0xfd0ff => {}
            2..=4 | 0x0c | 0x0d | 0x10 | 0x20..=0x24 | 0x3f..=0x42 | 0xfc009 | 0xfc00b | 0xfd015..=0xfd022 | 0xfe003 => self.bytes(self.length()),
            0x0e => (0..=self.number()).for_each(|_| _ = self.number()),
            0x43 | 0x44 => self.bytes(4 * (op - 0x42)),
            0xfd00c | 0xfd00d => self.bytes(16),
            0x11 | 0xfc008 | 0xfc00a => assert!((self.number(), self.number()).1 == 0),
            0x28..=0x3e | 0xfd000..=0xfd00b | 0xfd054..=0xfd05d | 0xfe000..=0xfe002 | 0xfe010..=0xfe04e => assert!((self.number(), self.number()).0 < 64),
            _ => panic!("no such instruction: {op:x}"),
        }
        match op {
            0x11 | 0x28..=0x35 | 0x40 | 0xfd000..=0xfd00a | 0xfd05c | 0xfd05d => vec![0],
            0x36..=0x39 => vec![0, I32 - (op - 0x36) as u8],
            0x3a | 0x3b | 0xfe000 => vec![0, I32],
            0x3c..=0x3e => vec![0, I64],
            0xfc008 => vec![0, I32, I32],
            0xfc00a => vec![0, 0, 0],
            0xfc00b => vec![0, I32, 0],
            0xfd00b => vec![0, V128],
            0xfd054..=0xfd05b => (self.bytes(1), vec![0, V128]).1,
            0xfe001 => vec![0, I32, I64],
            0xfe002 => vec![0, I64, I64],
            0xfe010.. => [vec![0], vec![[I32, I64, I32, I32, I64, I64, I64][(op - 0xfe010) % 7]; (op - 0xfe010 + 42) / 49]].concat(),
            _ => vec![],
        }
    }

    /// The function gets three more locals of each type, in which operands wait. A load or store at 2^32 or above, which trapped, wraps.
    /// For calls, growth and copies, what doesn't fit becomes all ones, which fails as it did.
    fn function(&mut self, mut locals: usize) {
        let groups = self.read();
        self.to.extend(leb(groups + 5));
        (0..groups).for_each(|_| locals += (self.number(), self.bytes(1)).0);
        self.to.extend((V128..=I32).flat_map(|x| [3, x]));
        while let Some(&op) = self.from.first() {
            let at = self.to.len();
            let operands = Vec::from_iter(self.instruction().into_iter().enumerate());
            let made = self.to.split_off(at);
            let local = |how, i, x| [vec![how], leb(locals + 3 * (if x == 0 { I64 } else { x } - V128) as usize + i)].concat();
            self.to.extend(operands.iter().skip(1).rev().flat_map(|&(i, x)| local(0x21, i, x)));
            for (i, x) in operands {
                self.to.extend(if i > 0 { local(0x20, i, x) } else { vec![] });
                self.to.extend(match (x, op) {
                    (0, 0x11 | 0x40 | 0xfc) => [local(0x22, 0, 0), vec![0xa7, 0x41, 0x7f], local(0x20, 0, 0), vec![0x42, 32, 0x88, 0x50, 0x1b]].concat(),
                    (0, _) => vec![0xa7],
                    _ => vec![],
                });
            }
            self.to.extend(made);
            self.to.extend([0xac].iter().filter(|_| op == 0x3f || op == 0x40));
        }
    }
}

fn main() {
    let path = std::env::args().nth(1).unwrap();
    let file = std::fs::read(&path).unwrap();
    let (mut top, mut types, mut functions) = (Part { from: &file, to: vec![] }, vec![], vec![]);
    top.bytes(8);
    while !top.from.is_empty() {
        let (kind, size) = (top.number(), top.read());
        let mut part = Part { from: top.skip(size), to: vec![] };
        for i in 0..if matches!(kind, 0 | 6..=8 | 12) { (part.bytes(size), 0).1 } else { part.number() } {
            match kind {
                1 => types.push((assert!(part.number() == 0x60), part.list(), part.list()).1),
                2 => match (part.list(), part.list(), part.number()).2 {
                    0 => _ = part.number(),
                    2 => part.limits(7),
                    _ => panic!("no such import"),
                },
                3 => functions.push(types[part.number()]),
                4 => (part.bytes(1), part.limits(5)).1,
                9 => {
                    assert!(part.skip(4) == [0, 0x42, 1, 0x0b]);
                    part.to.extend([0, 0x41, 1, 0x0b]);
                    (0..part.number()).for_each(|_| _ = part.number())
                }
                10 => {
                    let size = part.read();
                    let mut body = Part { from: part.skip(size), to: vec![] };
                    body.function(functions[i]);
                    part.to.extend([leb(body.to.len()), body.to].concat())
                }
                11 => _ = (assert!(part.number() == 1), part.list()),
                _ => panic!("no such section"),
            }
        }
        assert!(part.from.is_empty());
        top.to.extend([leb(part.to.len()), part.to].concat())
    }
    std::fs::write(path, top.to).unwrap()
}
