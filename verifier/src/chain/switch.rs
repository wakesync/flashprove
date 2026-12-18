// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Terms of G's equation as weights on a binary root's words (LONG.md, section 1).

use super::parts::{Part, Sums, add_to, under};
use crate::ext::{E, dot};
use crate::field::{F, Field};
use crate::g127::G;
use crate::json::Json;
use crate::memory::Memory;
use crate::parallel::{GRAIN, parallel};
use std::array::from_fn;
use std::iter::zip;

/// A map from G to E that is linear over GF(2), as a table for each byte.
struct Linear(Vec<[E; 256]>);

impl Linear {
    fn new(image: impl Fn(usize) -> E) -> Linear {
        let mut tables = vec![[E::ZERO; 256]; 16];
        for n in 0..127 {
            let (table, x, half) = (&mut tables[n / 8], image(n), 1 << (n % 8));
            (0..half).for_each(|i| table[half + i] = table[i] + x);
        }
        Linear(tables)
    }

    #[inline(always)]
    fn of(&self, G(x): G) -> E {
        self.0.iter().zip(x.to_le_bytes()).fold(E::ZERO, |sum, (table, byte)| sum + table[byte as usize])
    }
}

/// Weights in two factors. Each list has one entry for each card, or one for all.
struct Factors {
    at: usize,
    maps: Vec<Linear>,
    right: Vec<Vec<F>>,
    pages: Vec<Vec<F>>,
}

fn of_card<T>(list: &[T], card: usize) -> &T {
    &list[card % list.len()]
}

fn add_weights(out: &Sums, g: E, m: &[E], at: usize, weights: &[E]) {
    add_to(out, under(m, at, weights.len(), |m, range| g * dot(zip(m, &weights[range]))));
}

impl Factors {
    fn add_by_column(&self, m: &[E], g: &[E], out: &Sums) {
        let (at, len) = (self.at, self.right[0].len());
        parallel(len * self.pages[0].len(), GRAIN, |range| {
            for (k, &g) in g.iter().enumerate() {
                let (map, right, pages) = (of_card(&self.maps, k), of_card(&self.right, k), of_card(&self.pages, k));
                let weights = range.clone().map(|i| map.of(G::from(right[i % len]) * pages[i / len].into()));
                add_weights(out, g, m, at + range.start, &Vec::from_iter(weights));
            }
        });
    }

    /// Whether it applies: every run of right is a multiple of the first, as in a table of eq. Then a run's sum is linear in that multiple.
    fn add_by_run(&self, m: &[E], g: &[E], out: &Sums) -> bool {
        let (right, low) = (&self.right[0], &self.right[0][..m.len()]);
        if low[0] == F(0) {
            return false;
        }
        let over = G::from(low[0]).inverse();
        let high = Vec::from_iter(right.iter().step_by(m.len()).map(|&x| over * x.into()));
        if !zip(right.chunks(m.len()), &high)
            .all(|(run, &x)| zip(run, low).all(|(&y, &low)| G::from(y) == x * low.into()))
        {
            return false;
        }
        let whole = |map: &Linear| Linear::new(|n| zip(m, low).map(|(&m, &x)| m * map.of(G(1 << n) * x.into())).sum());
        let maps = Vec::from_iter(self.maps.iter().map(whole));
        parallel(self.pages[0].len() * g.len(), GRAIN.div_ceil(high.len()), |range| {
            for (page, k) in range.map(|i| (i / g.len(), i % g.len())) {
                let (x, map) = (G::from(of_card(&self.pages, k)[page]), of_card(&maps, k));
                add_to(out, (self.at / m.len() + page * high.len()..).zip(high.iter().map(|&y| g[k] * map.of(x * y))));
            }
        });
        true
    }

    /// All pages share, for each run of columns and each bit, the sum of m over the entries of right that have it.
    fn add_by_bit(&self, m: &[E], g: &[E], out: &Sums) {
        let with = |run: &[F], n| run.iter().zip(m).filter(|(x, _)| x.0 >> n & 1 == 1).map(|(_, &m)| m).sum();
        let by_bit = Vec::from_iter(self.right[0].chunks(m.len()).map(|run| from_fn::<E, 127, _>(|n| with(run, n))));
        parallel(self.pages[0].len() * g.len(), GRAIN.div_ceil(self.right[0].len()), |range| {
            for (page, k) in range.map(|i| (i / g.len(), i % g.len())) {
                let x = G::from(of_card(&self.pages, k)[page]);
                let images: [E; 127] = from_fn(|n| of_card(&self.maps, k).of(x * G(1 << n)));
                let first = self.at / m.len() + page * by_bit.len();
                add_to(out, (first..).zip(by_bit.iter().map(|sums| g[k] * dot(zip(sums, &images)))));
            }
        });
    }
}

impl Memory {
    pub fn switch_part(&self, term: &Json, at: usize, m: &[E; 64]) -> Part {
        let count = term["count"].size();
        let eta = self.elements(&term["eta"], 127);
        let (psi, pairs) = (Linear::new(|n| eta.get(n)), from_fn::<_, 32, _>(|s| m[2 * s] + m[2 * s + 1] * E::Y));
        let weigh = |w: &[F], x: G| w.iter().zip(pairs).map(|(&w, pair)| pair * psi.of(x * w.into())).sum::<E>();
        let runs = |key, n| {
            let spot = self.spot(&term[key], "g127");
            Vec::from_iter((0..if spot.depends_on(0) { self.cards } else { 1 }).map(|card| spot.run(card, n).read()))
        };
        if term.get("dense").is_some() {
            term.only("at shape words bits R start count eta dense");
            let columns = |w: Vec<F>| Vec::from_iter(w.chunks(32).map(|w| weigh(w, G::ONE)));
            let weights = Vec::from_iter(runs("dense", 32 * count).into_iter().map(columns));
            return Box::new(move |m, g, out| (0..g.len()).for_each(|k| add_weights(out, g[k], m, at, &of_card(&weights, k)[..])));
        }
        let len = term.only("at shape words bits R start count eta left right len pages sums").or("len", count);
        ensure!(term.get("len").is_some() == term.get("pages").is_some(), "len and pages come together");
        ensure!(len > 0 && count.is_multiple_of(len), "len must divide count");
        let maps = Vec::from_iter(runs("left", 32).iter().map(|left| Linear::new(|n| weigh(left, G(1 << n)))));
        let pages = term.get("pages").map_or(vec![vec![F(1)]], |_| runs("pages", count / len));
        let factors = Factors { at, maps, right: runs("right", len), pages };
        Box::new(move |m, g, out| {
            if factors.right.len() == 1 && m.len() >= 64 && (at | len).is_multiple_of(m.len()) {
                if !factors.add_by_run(m, g, out) {
                    factors.add_by_bit(m, g, out)
                }
            } else {
                factors.add_by_column(m, g, out)
            }
        })
    }
}

#[test]
fn all_ways_add_the_same() {
    let strings = crate::hash::Strings { seed: [2; 32], first: 0, tag: crate::hash::Tag::String };
    let (m, x) = (strings.items(0..400, 32, E::coin), strings.items(400..700, 32, G::coin));
    let eq = crate::field::eq_table(&x[..8]);
    for (right, product) in [(&x[..192], false), (&eq[..192], true)] {
        let cells = |x: &[G]| Vec::from_iter(x.iter().map(|&x| F::from(x)));
        let maps = Vec::from_iter([0, 127].map(|first| Linear::new(|n| m[first + n])));
        let factors =
            Factors { at: 128, maps, right: vec![cells(right)], pages: vec![cells(&x[200..205]), cells(&x[205..210])] };
        let sums = |add: &dyn Fn(&[E], &[E], &Sums)| {
            let out = Sums::new(vec![E::ZERO; 17]);
            add(&m[300..364], &m[364..366], &out);
            out.into_inner().unwrap()
        };
        let plain = sums(&|m, g, out| factors.add_by_column(m, g, out));
        assert_eq!(plain, sums(&|m, g, out| factors.add_by_bit(m, g, out)));
        assert_eq!(product, plain == sums(&|m, g, out| assert_eq!(product, factors.add_by_run(m, g, out))));
    }
}
