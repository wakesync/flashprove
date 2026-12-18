-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysCurve.lean: what it means that integers follow a rotation, exp, the sigmoid or SiLU (statement/FIXES.md, section 1). -/
import KL.SpecKit
namespace KL.Says
open Real Finset

/-- Row t turns pair p by t base^(-p / pairs). -/
def IsRotary (base : ℝ) (rows pairs : ℕ) (cos sin : ℕ → ℕ → ℤ) : Prop := ∃ A : ℤ, 512 ≤ A ∧ ∀ t < rows, ∀ p < pairs,
  cos t p = round (A * Real.cos (t * base ^ (-(p : ℝ) / pairs))) ∧ sin t p = round (A * Real.sin (t * base ^ (-(p : ℝ) / pairs)))
/-- A nat is n units of the argument. -/
def IsExp (P : ℤ → ℤ) : Prop := 0 < P 0 ∧ ∃ n : ℝ, 64 ≤ n ∧ ∀ x : ℤ, 0 ≤ x → |P x / P 0 - exp (-x / n)| ≤ exp (-x / n) / 16 + 1 / 4096
/-- The same for a given n. -/
def IsExpAt (n : ℝ) (P : ℤ → ℤ) (bar : ℝ := 1 / 4096) : Prop := 0 < P 0 ∧ ∀ x : ℤ, 0 ≤ x → |P x / P 0 - exp (-x / n)| ≤ exp (-x / n) / 16 + bar
/-- 1 is 2^bits. -/
def IsSigmoid (bits : ℕ) (f : ℤ → ℤ) : Prop := ∃ n : ℝ, 64 ≤ n ∧ ∀ x : ℤ, |f x / 2 ^ bits - 1 / (1 + exp (-x / n))| ≤ 1 / 128
noncomputable def silu (t : ℝ) : ℝ := t / (1 + exp (-t))
/-- The mean at 64 points within 1/2 of a. -/
noncomputable def mean (e : ℝ → ℝ) (a : ℝ) : ℝ := (∑ k ∈ range 64, e (a + (2 * k - 63) / 128)) / 64
/-- The bar shrinks toward 0, where arguments under about slack / 3 are free. The means of the error's even and odd parts near 1 and 3 are small; the last sum hardly moves with the units n and v. -/
def IsSiluAt (n v : ℝ) (s : ℤ → ℤ) (reach slack : ℕ) : Prop := 64 ≤ n ∧ 0 < v ∧ 7 * n ≤ 2 * reach ∧ (∀ x : ℤ, |x| ≤ reach → |s x / v - silu (x / n)| ≤ min 1 ((|x| + slack) / n) / 8) ∧
  let m := mean fun t => s ⌊n * t⌋ / v - silu t
  (∀ a ∈ [1, 3], |m a + m (-a)| / 2 ≤ 1 / 40 ∧ |m a - m (-a)| / 2 ≤ 1 / 64) ∧ |m 1 + m (-1) - m 3 / 4 - 3 * m (-3) / 4| ≤ 1 / 36
def IsSilu (s : ℤ → ℤ) (reach : ℕ) (slack : ℕ := 2 ^ 14) : Prop := ∃ n v, IsSiluAt n v s reach slack
noncomputable def siluSlope (t : ℝ) : ℝ := let s := 1 / (1 + exp (-t)); s + t * (s * (1 - s))
/-- **Closer**, in the same units. On either side of 0 the curve has straight pieces, from first x to last x in size, up to stairs. Each is a step or wider, its slope is within 1/15 + step / 2n (0.32 at most) of SiLU's at its start, and it meets the piece before
with a jump of an eighth of that piece at most. Pieces may meet at an angle. With a step of 2 or more they leave no gap; a shorter step leaves the bar on values alone, with little slack. -/
def IsCloseSilu (s : ℤ → ℤ) (reach : ℕ) : Prop := ∃ (n v step grain : ℝ) (first last : ℤ → ℝ), IsSiluAt n v s reach (2 ^ 14) ∧ (0 < grain ∧ 4 * grain ≤ step ∧ 4096 * grain ≤ reach ∧ 2 * step ≤ n) ∧ ∀ x : ℤ, |x| ≤ reach →
  |s x / v - silu (x / n)| ≤ (|x| / 16 + step / 32 + grain) / n ∧ (0 ≤ first x ∧ first x ≤ |x| ∧ |x| ≤ last x ∧ first x + step ≤ last x) ∧ ∀ y : ℤ, |y| ≤ reach → let stairs := (step / 16 + 4 * grain) / n
    ((x < 0 ↔ y < 0) → ((first x < |y| → |y| < last x → first y = first x) ∧ (first y < first x → last y = first x ∨ last y + step ≤ first x)) ∧
      (first y = first x → |(s x - s y) / v - siluSlope ((if x < 0 then -first x else first x) / n) * ((x - y) / n)| ≤ (1 / 15 + step / n / 2) * (|x - y| / n) + stairs) ∧
      (last y = first x → |(s x - s y) / v| ≤ (2 * |x - y| + (last y - first y) / 8) / n + stairs)) ∧ (y < 0 → 0 ≤ x → first x = 0 → first y = 0 → |(s x - s y) / v| ≤ 2 * |x - y| / n + stairs)
/-- max(x, 0)^2, over at least 255 units. -/
def IsSquared (f : ℤ → ℤ) (reach : ℕ) : Prop := ∃ n v : ℝ, 64 ≤ n ∧ 0 < v ∧ 255 * n ≤ reach ∧ ∀ x : ℤ, x ≤ reach → |f x / v - (max x 0 / n) ^ 2| ≤ 1 / 3 + |x / n| / 16
/-- l is the logarithm of softplus, in octaves of 2^22, over at least 100 nats. -/
def IsLogSoftplus (l : ℤ → ℤ) (reach : ℕ) : Prop := ∃ n : ℝ, 64 ≤ n ∧ 100 * n ≤ reach ∧ ∀ x : ℤ, x ≤ reach → |2 ^ (l x / 2 ^ 22 : ℝ) - log (1 + exp (x / n))| ≤ log (1 + exp (x / n)) / 32 + 1 / 2 ^ 16
/-- f doubles in each octave of 2^22, and is 2^bits at 0. -/
def IsDoubling (bits : ℕ) (f : ℤ → ℤ) (reach : ℕ) : Prop := ∀ x : ℤ, x ≤ reach → |(f x / 2 ^ bits - 2 ^ (x / 2 ^ 22 : ℝ) : ℝ)| ≤ 2 ^ (x / 2 ^ 22 : ℝ) / 64 + 1 / 2 ^ 16
end KL.Says
