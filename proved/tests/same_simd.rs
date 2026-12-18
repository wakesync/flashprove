// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Compares the trusted functions of fast with the proved ones that they stand in for.
#![allow(dead_code)]
#[path = "../src/byte_io.rs"] mod byte_io;
#[path = "../src/clmul_soft.rs"] mod clmul_soft;
use std::array::from_fn;
#[path = "../src/simd.rs"] mod plain;
#[path = "../src/simd_clmul.rs"] mod plain_clmul;
#[path = "../src/par.rs"] mod plain_par;
#[cfg(target_family = "wasm")] #[path = "../web/host.rs"] mod host;
#[cfg(unix)] use std::process as host;
#[path = "../fast/par.rs"] mod par;
#[path = "../fast/heap.rs"] mod heap;
#[path = "../fast/simd.rs"] mod wide;
#[path = "../fast/simd_clmul.rs"] mod wide_clmul;

macro_rules! results { ($v:ident, $x:ident, $w:expr) => {{
    let [a, b, c] = $w.map($v::load);
    let [p, q] = [0, 1].map(|i| $x::load(($w[i][0] as u128) << 64 | $w[i][1] as u128));
    let ([r, s], [t, u]) = ([0, 1].map(|i| $v::pair($w[i][0], $w[i][1])), [0, 1].map(|i| $v::four($w[i][0], $w[i][1], $w[i][2], $w[i][3])));
    ([$v::add2(r, s), $v::xor2(r, s), $v::rotate2::<16>(r), $v::rotate2::<24>(r), $v::rotate2::<32>(r), $v::rotate2::<63>(r), r, $v::pair_of($x::store(p)), $v::upper2(r), $v::lower2(r, s),
        $v::cross::<0, 0>(r, s), $v::cross::<0, 1>(r, s), $v::cross::<0, 2>(r, s), $v::cross::<0, 3>(r, s), $v::cross::<1, 0>(r, s), $v::cross::<1, 1>(r, s), $v::cross::<1, 2>(r, s), $v::cross::<1, 3>(r, s)].map($v::both), [$v::add4(t, u), t].map($v::all_four),
    [$v::load_bytes(from_fn(|i| ($w[i % 3][i % 8] >> i) as u8)), $v::splat($w[0][0]), $v::add(a, b), $v::xor(a, b), $v::permute2(a, c, b),
        $v::rotate::<16>(a), $v::rotate::<24>(a), $v::rotate::<32>(a), $v::rotate::<63>(a), a].map($v::store), $v::store_bytes(a),
    [$x::xor(p, q), $x::lows(p, q), $x::highs(p, q), $x::left::<1>(p), $x::left::<3>(p), $x::right::<60>(p), $x::right::<61>(p), $x::left::<2>(p), $x::left::<4>(p), $x::left::<8>(p), $x::right::<56>(p), $x::right::<62>(p), $x::right::<63>(p),
        $x::clmul::<0>(p, q), $x::clmul::<1>(p, q), $x::clmul::<16>(p, q), $x::clmul::<17>(p, q), p].map($x::store))
}} }

fn main() {
    std::panic::set_hook(Box::new(|why| host::exit((println!("{why}"), 1).1)));
    #[cfg(target_arch = "wasm64")]
    assert_eq!(std::arch::wasm64::memory_grow::<0>(std::hint::black_box(1 << 32)), !0);
    let mut seed = 1u128;
    let mut next = || { seed = seed.wrapping_mul(0x9e3779b97f4a7c15f39cc0605cedc835).wrapping_add(1); (seed >> 64) as u64 }; // 2^128 over the golden ratio
    for _ in 0..2_000_000 {
        let w = [[0; 8]; 3].map(|v| v.map(|_| [0, !0, 1 << next() % 64, !(1 << next() % 64), next(), next()][next() as usize % 6]));
        assert_eq!(results!(plain, plain_clmul, w), results!(wide, wide_clmul, w));
    }
    macro_rules! nest { ($p:ident, $n:expr) => { $p::map($n % 9, |i| $p::map($n % 7 + i, |j| $p::map(j, |k| vec![($n + i + j + k) * (k % 2); (1 << $n % 17) + 9 * k]))) } }
    (0..3000).for_each(|n: usize| assert_eq!(nest!(plain_par, n), nest!(par, n)));
    for most in [0, !0] {
        let table = from_fn(|_| (next() | most) as u16);
        for _ in 0..20_000 {
            let (slots, w) = (from_fn(|_| next() as u32), from_fn(|_| ((next() | most) as u128) << 64 | (next() | most) as u128));
            assert_eq!(plain::weigh(&table, &slots, &plain::lay(&w)), wide::weigh(&table, &slots, &wide::lay(&w)));
        }
    }
    assert!((0..1 << 25).all(|high: u32| from_fn::<_, 128, _>(|i| plain::slot(high << 7 | i as u32)) == from_fn(|i| wide::slot(high << 7 | i as u32))));
    host::exit((println!("fast agrees with src"), 0).1)
}
