-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryGiven.lean: what an honest prover knows of attention by chunks, the sizes that it keeps, and the keys that it fills. -/
import KL.EveryPair
import KL.LlamaFill
namespace KL.Every
open Finset Spec Ints
open Llama (pA cA)
open Ten (Dims gA hA)
/-- Scores by card, slot, head, row and key; values; scales. -/
structure Given where
  score : (a s g h t r : ℕ) → ℤ
  value : (a s h r p c : ℕ) → ℤ
  scale : ℕ → ℕ → ℤ
namespace Device
variable (D : Device) (Z : Site) (scale peak : ℤ)
/-- The most that a row's total comes to, times its factor. -/
def largest : ℤ := D.soft.heaviest * D.join.elim (32 * Z.spans : ℕ) fun J => 2 ^ J.live * max (2 ^ J.finer * (32 * Z.spans * max 1 Z.skip : ℕ)) (32 * Z.spans * D.run : ℕ)
def reach : ℤ := (scale * 2 ^ D.more + D.soft.near * (D.largest Z / 2)) * peak / 2 ^ (D.soft.shift + D.more) + 1
/-- The fields fit. -/
def full : Bool := let A := D.soft; let most := A.heaviest
  (A.ranged most ∧ 0 ≤ A.bound ∧ 2 * A.bound < 2 ^ A.top ∧ 0 < A.least ∧ A.least ≤ most ∧ most ≤ 2 ^ 32 ∧ 2 * D.largest Z ≤ 2 ^ A.rest) ∧ (0 < D.run ∧ 32 * Z.spans * max D.run Z.skip ≤ 2 ^ D.ties) ∧
  (D.join.isSome → 2 * A.bound < 2 ^ D.seam ∧ 2 * A.bound / A.octave < 2 ^ D.past ∧ 2 * (32 * Z.spans) ≤ 2 ^ (32 * Z.spans).size)
def suits : Bool := let A := D.soft; let least := A.least * 2 ^ D.join.elim 0 (·.live)
  0 ≤ scale ∧ 2 * (scale * 2 ^ D.more) + A.near * least < 2 ^ A.m * (2 * least) ∧ peak ≤ 2 ^ 15 ∧ D.reach Z scale peak < 2 ^ A.half ∧ scale ≤ 2 ^ 60
/-- The level of row t for segment j. -/
def levelAt (n t : ℕ) (S : ℕ → ℤ) (j : ℕ) : ℤ := let b := D.opening n t; if D.join.isSome then Every.level D.soft n (t - n * b) (S <| n * b + ·) (j - b) else top n t S j
end Device
namespace Given
variable (G : Given) (D : Device) (Z : Site)
structure Good [Dims] (peak : ℤ) : Prop where
  score : ∀ a s, ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ t < 32 * Z.B.spans, ∀ r < 32 * Z.B.spans, |G.score a s g h t r| ≤ D.soft.bound
  value : ∀ a s h r p c, |G.value a s h r p c| ≤ peak
  scale : ∀ g < Dims.queries, ∀ h < Dims.heads, D.suits Z (G.scale g h) peak
/-- The world holds q, k and v. -/
def Held [Dims] (i : ℕ) (W : World) : Prop := ∀ a s, ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ t < 32 * Z.B.spans, Rows W D.boost i a s t g h (G.score a s g h t) (G.value a s h) (32 * Z.B.spans - 1)
end Given
def rowKeys := ["heads", "o/rest", "o", "row_top", "mix", "o/value", "o/back"]
def tileKeys := ["piece/scores", "piece/coarse", "piece/fine", "piece/at_top", "piece/P"]
def lineKeys := ["piece/tops", "piece/top", "piece/total", "piece/mix"]
def Attends (i : ℕ) (n : Nm) : Prop := KeyedAt i rowKeys n ∨ ∃ k, KeyedAt (i.pair k) (tileKeys ++ lineKeys) n
theorem attends_layers {Q : ℕ → World → Prop} (h : ∀ i, Fills (Attends i) (Q i)) : Fills (Keyed (rowKeys ++ (tileKeys ++ lineKeys))) (∀ i, Q i ·) := by
  have apart : ∀ x ∈ rowKeys, x ∉ tileKeys ++ lineKeys := by decide +kernel
  refine (Fills.all h ?_).mono ?_ fun _ => id
  · rintro i j n (a | ⟨_, a⟩) (b | ⟨_, b⟩)
    exacts [a.1.symm.trans b.1, (apart _ a.2.2 b.2.2).elim, (apart _ b.2.2 a.2.2).elim, (Nat.pair_eq_pair.1 (a.1.symm.trans b.1)).1]
  · rintro n ⟨_, a | ⟨_, a⟩⟩ <;> simp only [Keyed, a.2.1, a.2.2, List.mem_append (s := rowKeys), true_or, or_true, and_self]
end KL.Every
