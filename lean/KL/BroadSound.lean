-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadSound.lean: what the one-time rules show of a live layer of the family wide (after WideValid and MenuIntsValid). -/
import KL.BroadFacts
namespace KL.Broad
open Finset Function Spec KL.Ints
open Sized (line across long)
open Llama (headSquares)
variable [Z : Shape] [Reach] (m w : Layer)
abbrev one (key : String) : ℤ := word w ("words/" ++ key)
/-- Inputs whose squares around the middle are at most this. -/
def Loose (S : ℤ) (n : ℕ → ℤ) : Prop := (∀ c < Z.c + 1, 0 ≤ n c ∧ n c < 2048) ∧ ∑ c ∈ range (Z.c + 1), (n c - 1024) ^ 2 ≤ S
/-- The last norm takes rows up to the length L. -/
def Closes (i : ℕ) (L : ℤ) : Prop := (0 ≤ one w "outer_eps" ∧ 0 ≤ one w "gain" ∧ 0 ≤ one w "outer_floor" ∧ one w "outer_floor" ≤ 2 ^ 34) ∧ (outer i).Suits w L ∧ (outer i).Carries w L
/-- A half's curves and caps. -/
def Curved (name : String) (under : List ℕ) (top : ℕ) : Prop := ∀ g ≤ top, let of key := w ("words/" ++ name ++ key) [g]
  (1 + of "times" ∣ 96 ∧ 0 ≤ of "curve" ∧ of "curve" * 7900000 < 2 ^ 45 ∧ ∀ x, |x| ≤ 96 / (1 + of "times") * 7900000 → |silu w name g x| ≤ of "curve") ∧ 5 ≤ of "times" ∧ of "curve" * 7900000 < of "peaks" * 2 ^ 22 ∧
  ∀ j < 128, ∀ key ∈ ["gate", "up"], Capped gaugeFine (Z.c + 1) (one w "inner_cap") fun k => w (name ++ key) (under ++ g :: j :: k)
structure Shares : Prop where
  router : (∀ e < Z.e + 1, w "words/bias" [e] ≤ 2 ^ 42 ∧ one w "by_sigmoid" * 2048 + w "words/bonus" [e] < 2 ^ 14 - 1) ∧ one w "lift" ≤ 2 ^ 41 ∧
    one w "flat" * (one w "by_sigmoid" + ∑ e ∈ range (Z.e + 1), w "words/bonus" [e]) = 0
  shares : ∀ r < 8, let x k := w "words/rule" [k, r]; let most k := w "words/rule" [0, k] + w "words/rule" [1, k] * 2048 + w "words/rule" [2, k] * 8388608
    most r < 2 ^ 24 ∧ x 3 + (x 4 * (Z.e + 1 : ℕ) + x 6 * 8) * 8388608 + x 5 * ∑ k ∈ range 8, most k < 2 ^ 56 ∧ 1 ≤ x 3 + x 4 + x 5 * (w "words/rule" [0, 0] + w "words/rule" [2, 0] * one w "flat") ∧
    ∀ s ∈ [0, 2048], ∀ p ∈ [0, 8388608], (x 0 + x 1 * s + x 2 * p) * 2 ^ 32 ≤ w "words/largest" [r] * (x 3 + (x 4 + x 6 * if r < 2 then 1 else 0) * p + x 5 * (x 0 + x 1 * s + x 2 * p))
structure Sound : Prop where
  facts : Facts m w
  roots : Sized.Roots m
  caps : ∀ key ∈ ["q", "k", "v"], ∀ h y p c, Head h y p c → Capped gaugeFinest (Z.c + 1) (one w "cap") fun k => w key ([h, y, p, c] ++ k)
  cap : let s := long m (Z.aim.far + 2) ^ 2 + 9770 * (Z.c + 1 : ℕ); one w "cap" * s ≤ (7900000 * 1024) ^ 2 ∧ one w "cap" * (s + 2 ^ 23) ≤ one w "head_sum" ^ 2 * 2 ^ 20 ∧
    one w "inner_cap" * (long m (Z.aim.near + 2) ^ 2 + 225 * (Z.c + 1 : ℕ) + 2 ^ 23) ≤ (7900000 * 1024) ^ 2
  first : 2 ^ 22 ≤ one w "head_sum" ∧ one w "head_sum" ≤ 8257120
  factors : ∀ k ∈ normedKinds, one w ("plain_" ++ k) ≤ one w (k ++ "_factor") ∧ (lit w k = 1 → one w (k ++ "_root") ^ 2 ≤ one w (k ++ "_eps") ∧ one w (k ++ "_target") < (one w (k ++ "_factor") + 1) * (one w (k ++ "_root") + 1))
  turn : (∀ t < 32 * Reach.spans, ∀ a < 2, ∀ y < 2, ∀ c < 64, m "words/cos" [t, a, y, c] ^ 2 + m "words/sin" [t, a, y, c] ^ 2 ≤ m "words/roots" [a] ^ 2) ∧ ∑ a ∈ range 2, w "words/pick" [a] * m "words/roots" [a] + one w "still" ≤ one w "root"
  heads : ∀ k ∈ ["q", "k"], ∀ h y p c, Head h y p c → let W s := w ("words/" ++ (k ++ s)); let x := w ("words/" ++ k) [h, y, c]
    let b := W "_squared" [h, y]; let T := one w (k ++ "_target"); let least := W "_least" [h, y, p, c]
    b ≤ lit w k ∧ least ^ 2 ≤ W "_together" [h, y, h, y] * W "_weights" [h, y, p, c] * 65536 ∧ (1 - b) * x * one w (k ++ "_factor") ≤ x * 256 ∧
    (1 - b) * x * one w "head_sum" * 256 ≤ x * W "_most" [h, y] ∧ b * T * 256 ≤ W "_most" [h, y] * least ∧ b * x * T ≤ W "_reach" [h, y] * least ∧
    x * W "_most" [h, y] * one w "root" * 1449 ≤ 32637 * 2 ^ 41 ∧ W "_reach" [h, y] * one w "root" < (W "_length" [h, y] - 10) * 2 ^ 23
  reach : ∀ k ∈ ["q", "k"], ∀ h y, Head h y 0 0 → w ("words/" ++ (k ++ "_squared")) [h, y] = 0 → let s c := w ("words/" ++ k) [h, y, c]; let R := w ("words/" ++ (k ++ "_reach")) [h, y]
    (k ≠ "q" → headSquares s (w ("first_" ++ k) [h, y, ·, ·]) ≤ R ^ 2) ∧ ∀ n, Loose (long m (Z.aim.far + 2) ^ 2 + 2 ^ 23) n → headSquares s (fun p c => line codeFinest n fun l => w k ([h, y, p, c] ++ l)) ≤ R ^ 2
  scores : (∀ a < Reach.spans, ∀ b < 64, w "words/far" [a, b] ≤ one w "far_most") ∧ ∀ h < Z.p + 1, ∀ y < 2,
    ∑ z ∈ range 2, w "words/join" [h, y, z] * (w "words/q_length" [h, z] * w "words/k_length" [h, z]) + one w "far_most" ≤ 2 ^ 34 - 256
  peak : one w "peak" < 2 ^ 15 ∧ ∀ h < Z.p + 1, ∀ y < 2, w "words/o" [h, y] + slack < one w "peak" * 2 ^ (26 + Reach.more)
  counts : (Z.p + 1 : ℕ) * 256 ≤ one w "heads_root" ^ 2 ∧ (Z.n + 1 : ℕ) * 128 ≤ one w "dense_root" ^ 2
  lines : ∀ c < Z.c + 1, overHeads (fun h y p d => w "o" [c, h, y, p, d] ^ 2) ≤ one w "o_line" ^ 2 ∧ (lit w "o" = 1 → overHeads (fun h y p d => w "second_o" [c, h, y, p, d] ^ 2) ≤ one w "second_o_line" ^ 2) ∧
    ∑ g ∈ range (Z.n + 1), ∑ j ∈ range 128, (w "down" [c, g, j] * w "words/loudness" [g]) ^ 2 ≤ one w "down_line" ^ 2
  seconds : (lit w "o" = 1 → (across m * (one w "second_o_line" * (one w "heads_root" * one w "peak"))) ^ 2 + one w "o_eps" < 4 ^ 51) ∧
    (lit w "down" = 1 → (across m * (128 * one w "dense_root" * one w "h_length")) ^ 2 + one w "down_eps" < 4 ^ 51)
  mid : (16 * Z.aim.far + across m) * 2 ^ 24 + across m * one w "o_factor" * one w "o_line" * (one w "heads_root" * one w "peak") ≤ one w "middle"
  inner : inner.Suits w (one w "middle")
  plain : Curved w "" [] Z.n ∧ 128 * ∑ g ∈ range (Z.n + 1), w "words/peaks" [g] ^ 2 ≤ one w "h_length" ^ 2
  routed : lit w "experts" = 1 → Shares w ∧ 128 * ∑ g ∈ range (Z.r + 1), (w "words/routed_loudness" [g] * w "words/routed_peaks" [g]) ^ 2 ≤ one w "loudest" ^ 2 ∧ ∀ x < Z.e + 1, Curved w "routed_" [x] Z.r ∧
    ∀ c < Z.c + 1, ∑ g ∈ range (Z.r + 1), ∑ j ∈ range 128, w "routed_down" [x, c, g, j] ^ 2 ≤ one w "routed_down_line" ^ 2
  last : one w "keep" * one w "middle" + across m * (lit w "o" * one w "aside" * one w "second_o_line" * (one w "heads_root" * one w "peak") + one w "down_factor" * one w "down_line" * one w "h_length" +
    lit w "experts" * one w "routed_down_line" * (∑ r ∈ range 8, w "words/largest" [r]) * one w "loudest") ≤ one w "end"
  outer : Closes w 1 (one w "end")
end KL.Broad
