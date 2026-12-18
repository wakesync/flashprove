// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Public operands that PROGRAM.thin gives as closed forms (MACHINE.md, section 17).

use crate::field::{F, Field, bits_for, eq_table};
use crate::json::Json;
use crate::memory::Memory;
use crate::parallel::parallel;
use std::iter::successors;
use std::ops::Range;

/// Each has its size and its coins.
pub type Axes<'a, T> = Vec<(usize, &'a [T])>;

/// The eq weights of some entries of an array.
fn weights<T: Field>(axes: &[(usize, &[T])], entries: Range<usize>) -> Vec<T> {
    let Some((&(n, r), outer)) = axes.split_last() else { return [T::ONE][entries].to_vec() };
    let first = entries.start / n;
    let (outer, bits) = (weights(outer, first..entries.end.div_ceil(n)), bits_for(entries.len()).clamp(1, 10));
    let tables = Vec::from_iter(r.chunks(bits).map(eq_table).zip((0..).step_by(bits)));
    let weight = |w, i: usize| tables.iter().fold(w, |w, (table, b)| w * table[i >> b & (table.len() - 1)]);
    entries.map(|i| weight(outer[i / n - first], i % n)).collect()
}

fn value_at<T: Field>(coefficients: &[T], y: T) -> T {
    let run = coefficients.len().isqrt().max(1);
    let low = Vec::from_iter(successors(Some(T::ONE), |&x| Some(x * y)).take(run + 1));
    coefficients.chunks(run).rfold(T::ZERO, |higher, part| higher * low[run] + T::dot(part, &low))
}

fn list<'a>(json: &'a Json, key: &str) -> &'a [Json] {
    json.get(key).map_or(&[], Json::list)
}

impl Memory {
    fn get<T: Field>(&self, spot: &Json, n: usize) -> Vec<T> {
        self.shared(spot, n).read().into_iter().map(T::from).collect()
    }

    /// A term at the point with these coins on the axes and these weights on the cards.
    pub fn term_at<T: Field>(&self, term: &Json, mut axes: Axes<T>, cards: &[T]) -> T {
        let between = |x: T, a: T, b: T| a + x * (b - a);
        let spots = list(term.only("scale card low from n run points"), "scale").iter();
        let (mut scale, mut low_powers) = (spots.map(|spot| self.get::<T>(spot, 1)[0]).product::<T>(), vec![]);
        for part in list(term, "low") {
            let ((n, coins), bits) = (axes.last_mut().unwrap(), part.only("bits eq pow")["bits"].size());
            assert!(*n % (1 << bits) == 0, "the low bits do not divide the dim");
            *n >>= bits;
            let coins = coins.split_off(..bits).unwrap();
            if let Some(spot) = part.get("eq") {
                scale = scale * coins.iter().zip(self.get(spot, bits)).map(|(&x, r)| between(x, T::ONE - r, r)).product();
            } else if let Some(m) = part.get("pow") {
                low_powers.push((m.to(), coins));
            }
        }
        let from = term.or("from", 0);
        // Polynomials in y^pow: one for the cards, and for the run one, or one a card.
        let [(card_pow, on_cards), (run_pow, runs)] =
            [("card", cards), ("run", &weights(&axes, from..from + term["n"].size()))].map(|(key, w)| {
                let (pows, views): (Vec<_>, Vec<_>) = list(term, key).iter().partition(|x| x.get("pow").is_some());
                let views = Vec::from_iter(views.into_iter().map(|x| self.view(x.only("b o c s"), 1, "field")));
                let times = |w: Vec<T>, x: Vec<F>| Vec::from_iter(w.into_iter().zip(x).map(|(w, x)| w * x.into()));
                let on = |card| views.iter().map(|x| x.along(&[card], w.len())).fold(w.to_vec(), times);
                let all = (0..if views.iter().any(|x| x.depends_on(0)) { self.cards } else { 1 }).map(on);
                (pows.iter().map(|x| x.only("pow")["pow"].to::<u128>()).sum::<u128>(), Vec::from_iter(all))
            });
        let shared = runs.len() == 1 && list(term, "card").is_empty();
        assert!(on_cards.len() == 1 && (shared || cards.len() == self.cards), "a shared term depends on the card");
        let at = |y: T| {
            let squares = |m| successors(Some(y.pow(m)), |&y| Some(y * y));
            let low = low_powers.iter().flat_map(|&(m, coins)| coins.iter().zip(squares(m)));
            let runs = Vec::from_iter(runs.iter().map(|run| value_at(run, y.pow(run_pow))));
            let cards = Vec::from_iter(on_cards[0].iter().zip(runs.iter().cycle()).map(|(&w, &run)| w * run));
            low.map(|(&x, y)| between(x, T::ONE, y)).product::<T>() * value_at(&cards, y.pow(card_pow))
        };
        let Some(points) = term.get("points") else { return scale * at(T::ONE) };
        let (t, point) = (points.only("t w shift x pos n")["t"].size(), |i: F| F::point(i.0 as usize, points["n"].size()));
        let listed = |spot| self.shared_of("list", spot, t).read().into_iter().map(|i| point(i).into()).collect();
        let y: Vec<T> = points.get("pos").map_or_else(|| self.get(&points["x"], t), listed);
        let values = parallel(t, 8, |q| Vec::from_iter(y[q].iter().map(|&y| y.pow(points.or("shift", 0)) * at(y))));
        scale * T::dot(&values.concat(), &self.get::<T>(&points["w"], t))
    }
}
