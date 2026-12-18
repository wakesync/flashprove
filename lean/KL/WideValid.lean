-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WideValid.lean: clauses on a wide layer's weights under which every text's numbers fit their planes. -/
import KL.WideFits
import KL.LlamaValid
namespace KL.Wide
open Finset Function Spec Ints
open Nemotron hiding Layer Row cell
open Llama (gA pA cA member single headSquares)

/-- The factor n, if its squares are these. -/
def factorAt (w : Layer) (n : ℕ) (x : ℤ) : ℤ := w "words/norms" [1, n] / ((x + w "words/norms" [0, n]).sqrt + 1)
/-- What the one-time proof shows of a layer and its pool. -/
structure Fitted (w pool : Layer) (i : ℕ) : Prop where
  caps : (∀ key ∈ ["q", "k", "v"], Cap.Holds ⟨key, Q, gaugeFinest, channel, 267459588981⟩ w) ∧ ∀ key ∈ ["gate", "up"], Cap.Holds ⟨key, N, gaugeFine, channel, 265271693962⟩ w ∧
    Cap.Holds ⟨"routed_" ++ key, [shelf, spot, group, member], gaugeFine, channel, 265271693962⟩ pool
  factors : ∀ n < 82, w "words/roots" [0, n] ^ 2 ≤ w "words/norms" [0, n] ∧ w "words/norms" [1, n] < (w "words/factors" [0, n] + 1) * (w "words/roots" [0, n] + 1)
  turn : ∀ t < 1024, ∀ y < 2, ∀ c < 64, w "words/cos" [t, y, c] ^ 2 + w "words/sin" [t, y, c] ^ 2 ≤ word w "words/root" ^ 2
  heads : ∀ q ∈ [("q", 0), ("k", 40)], ∀ g h y p c, Head g h y p c → let n := q.2 + (8 * g + (2 * h + y)); let W k := w ("words/" ++ (q.1 ++ k)); let x := w ("words/" ++ q.1) [g, h, y, c]
    let b := W "_normed" [g, h, y]; let T := w "words/norms" [1, n]; let least := W "_least" [g, h, y, p, c]
    least ^ 2 ≤ w ("words/" ++ q.1 ++ "_together") [g, h, y, n] * w ("words/" ++ q.1 ++ "_weights") [g, h, y, p, c] * 65536 ∧ (1 - b) * x * w "words/factors" [0, n] ≤ x * 256 ∧
    (1 - b) * x * 2056776192 ≤ x * W "_most" [g, h, y] ∧ b * T * 256 ≤ W "_most" [g, h, y] * least ∧ b * x * T ≤ W "_reach" [g, h, y] * least ∧
    x * W "_most" [g, h, y] * word w "words/root" * 1449 ≤ 32637 * 2 ^ 41 ∧ W "_reach" [g, h, y] * word w "words/root" < (W "_length" [g, h, y] - 10) * 2 ^ 23
  reach : ∀ key ∈ ["q", "k"], ∀ g h y, Head g h y 0 0 → w ("words/" ++ (key ++ "_normed")) [g, h, y] = 0 → let s c := w ("words/" ++ key) [g, h, y, c]; let R := w ("words/" ++ (key ++ "_reach")) [g, h, y]
    (key ≠ "q" → headSquares s (w ("first_" ++ key) [g, h, y, ·, ·]) ≤ R ^ 2) ∧ ∀ n, Input 5376 13861 n → headSquares s (fun p c => line codeFinest n fun k => w key ([g, h, y, p, c] ++ k)) ≤ R ^ 2
  scores : (∀ a < 32, ∀ b < 64, w "words/far" [a, b] ≤ word w "words/far_most") ∧ ∀ g < 5, ∀ h < 4, ∀ y < 2,
    ∑ z ∈ range 2, w "words/join" [h, y, z] * (w "words/q_length" [g, h, z] * w "words/k_length" [g, h, z]) + word w "words/far_most" ≤ Ints.most i
  peak : word w "words/peak" < 2 ^ 15 ∧ ∀ g < 5, ∀ h < 4, ∀ y < 2, w "words/o" [g, h, y] + 4236247040 < word w "words/peak" * 2 ^ 26
  lines : ∀ c < 5376, (∀ key ∈ ["o", "second_o"], overHeads (fun g h y p d => w key [c, g, h, y, p, d] ^ 2) ≤ word w ("words/" ++ (key ++ "_line")) ^ 2) ∧
    overNeurons (fun b g j => (w "down" [c, b, g, j] * w "words/loudness" [8 * b + g]) ^ 2) ≤ word w "words/down_line" ^ 2 ∧ 0 ≤ word pool "words/routed_down_line" ∧
    ∀ s < 40, ∀ a < 8, ∑ g ∈ range 8, ∑ j ∈ range 128, pool "routed_down" [s, c, a, g, j] ^ 2 ≤ word pool "words/routed_down_line" ^ 2
  inner : 2 ^ 24 * 221258 + 74 * w "words/factors" [0, 80] * word w "words/o_line" * (72 * word w "words/peak") ≤ word w "words/middle" ∧ inner.Suits w (word w "words/middle") ∧ inner.floor w ≤ 2 ^ 45
  router : (∀ e < 256, w "words/bias" [e] ≤ 2 ^ 42 ∧ word w "words/by_sigmoid" * 2048 + w "words/bonus" [e] < 2 ^ 14 - 1) ∧ word w "words/lift" ≤ 2 ^ 41 ∧
    word w "words/flat" * (word w "words/by_sigmoid" + ∑ e ∈ range 256, w "words/bonus" [e]) = 0
  shares : ∀ r < 12, let x k := w "words/rule" [k, r]; let most k := w "words/rule" [0, k] + w "words/rule" [1, k] * 2048 + w "words/rule" [2, k] * 8388608
    most r < 2 ^ 24 ∧ x 3 + (x 4 * 256 + x 6 * 12) * 8388608 + x 5 * ∑ k ∈ range 12, most k < 2 ^ 56 ∧ 1 ≤ x 3 + x 4 + x 5 * (w "words/rule" [0, 0] + w "words/rule" [2, 0] * word w "words/flat") ∧
    ∀ s ∈ [0, 2048], ∀ p ∈ [0, 8388608], (x 0 + x 1 * s + x 2 * p) * 2 ^ 32 ≤ w "words/largest" [0, r] * (x 3 + (x 4 + x 6 * if r < 2 then 1 else 0) * p + x 5 * (x 0 + x 1 * s + x 2 * p))
  addresses : ∀ b < 18, ∑ r ∈ range 12, w "words/address" [0, b, r] ≤ w "words/routed" [0, b] * 319 ∧ ∀ r < 12, ∀ e < 256, w "words/addresses" [b, r, e] ≤ w "words/address" [0, b, r]
  /-- A block with an address has no dense weights, and the last address has none at all. -/
  either : ∀ key ∈ ["gate", "up"], ∀ g < 8, ∀ j < 128, ∀ k < 2, ∀ c < 5376, (∀ b < 18, w "words/routed" [0, b] * w key [b, g, j, k, c] = 0) ∧ pool ("routed_" ++ key) [39, 7, g, j, k, c] = 0
  curves : ∀ g < 144, w "words/curve" [g] * 7900000 < 2 ^ 45 ∧ w "words/curve" [g] * 7900000 < w "words/peaks" [g] * 2 ^ 22 ∧ ∀ x, |x| ≤ 96 / (1 + w "words/times" [g]) * 7900000 → |silu w "" g x| ≤ w "words/curve" [g]
  lengths : 128 * ∑ b ∈ range 18, ∑ g ∈ range 8, w "words/peaks" [8 * b + g] ^ 2 ≤ word w "words/h_length" ^ 2 ∧
    ∀ b < 18, 128 * ∑ g ∈ range 8, (w "words/loudness" [8 * b + g] * w "words/peaks" [8 * b + g]) ^ 2 ≤ w "words/loudest" [0, b] ^ 2
  outer : word w "words/keep" * word w "words/middle" + 74 * (word w "words/aside" * word w "words/second_o_line" * (72 * word w "words/peak") + w "words/factors" [0, 81] * word w "words/down_line" * word w "words/h_length" +
      word pool "words/routed_down_line" * ∑ b ∈ range 18, ∑ r ∈ range 12, w "words/serves" [0, b, r] * w "words/largest" [0, r] * w "words/loudest" [0, b]) ≤ word w "words/end" ∧
    ((outer i).Suits w (word w "words/end") ∧ (outer i).Carries w (word w "words/end")) ∧ (outer i).floor w ≤ 2 ^ 45
def Checked (w : Tensors) : Prop := Format w ∧ (((outer 0).Suits (w 0) (74 * 2 ^ 22) ∧ (outer 0).Carries (w 0) (74 * 2 ^ 22)) ∧ (outer 0).floor (w 0) ≤ 2 ^ 45) ∧
  ∀ i < 49, i ≠ 0 → Roomed (w i) "" 143 ∧ Fitted (w i) (w (poolOf i)) i

variable {w pool : Layer} {i t r g h y p c n : ℕ} {X : ℕ → Ints.Row} {V : ℕ → ℤ}
def Good (X : Ints.Row) : Prop := Input 5376 13861 (X.code · / 8) ∧ ∑ c ∈ range 5376, sixteenths (X.code c) ^ 2 ≤ 221258 ^ 2 ∧ |X.carry| ≤ 2 ^ 24
theorem corners {a b c d e s p : ℤ} (hs : 0 ≤ s ∧ s ≤ 2048) (hp : 0 ≤ p ∧ p ≤ 8388608) (h : ∀ s ∈ [0, 2048], ∀ p ∈ [0, 8388608], a + b * s + c * p ≤ d + e * p) : a + b * s + c * p ≤ d + e * p := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨⟨h1, h2, -⟩, ⟨h3, h4, -⟩, -⟩ := h
  rcases le_total 0 b with u | u <;> rcases le_total e c with v | v <;> nlinarith
theorem product_le {ι} {S : Finset ι} {f g : ι → ℤ} {A B : ℤ} (hf : ∑ q ∈ S, f q ^ 2 ≤ A ^ 2) (hg : ∑ q ∈ S, g q ^ 2 ≤ B ^ 2) (h : 0 ≤ A * B) : |∑ q ∈ S, f q * g q| ≤ A * B :=
  abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq ..).trans ((mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq (mul_pow ..).symm)) h
structure Sound (w pool : Layer) (i : ℕ) : Prop extends Fitted w pool i where
  later : i ≠ 0
  facts : Facts w
  ranges : ∀ r ∈ ranges i, r.Holds w
  rooms : Roomed w "" 143
end KL.Wide
