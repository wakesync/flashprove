-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LlamaValid.lean: the weights that an honest prover has in the frame llama-5120, and the sizes of F's numbers under them. -/
import KL.LlamaCells
import KL.IntsFillLine
import KL.IntsOnce
namespace KL.Llama
open Finset Function Spec Ints

/-- The squared length of a head's scaled sums. -/
def headSquares (scale : ℕ → ℤ) (y : ℕ → ℕ → ℤ) : ℤ := ∑ p ∈ range 2, ∑ c ∈ range 64, (scale c * y p c) ^ 2
/-- Bounds that the filler finds: on cos² + sin² and its root, on o, on a head's scaled sums, and on a group's curve. -/
structure Sizes where
  (turn root peak : ℤ) (reachQ : ℕ → ℕ → ℤ) (reachK : ℕ → ℤ) (curve : String → ℕ → ℤ)
def Sizes.middle (Z : Sizes) (w : Layer) : ℤ := 2 ^ 24 * 221328 + 72 * (word w "words/weight" * (5120 * (Z.peak * 512)))
def Sizes.half (Z : Sizes) (w : Layer) (i : ℕ) (name : String) : ℤ := ∑ g ∈ range ((group i).top + 1), 128 * (w ("words/" ++ name ++ "counts") [g] * (Z.curve name g * 7900000 / 2 ^ 22 + 1) * 512)
def Sizes.ending (Z : Sizes) (w : Layer) (i : ℕ) : ℤ := word w "words/keep" * Z.middle w + 72 * (Z.half w i "" + if routes i then Z.half w i "routed_" else 0)
variable [Reach] [Dial]
open Reach (more)
/-- What the filler (frame.py, fill) checks of a layer's words, and no rule shows. -/
structure Fitted (w : Layer) (i : ℕ) (Z : Sizes) : Prop where
  turn : (∀ t < 32 * Reach.spans, ∀ c < 64, w "words/cos" [t, c] ^ 2 + w "words/sin" [t, c] ^ 2 ≤ Z.turn) ∧ 0 ≤ Z.root ∧ Z.turn ≤ Z.root ^ 2
  scales : ∀ g < 5, ∀ h < 8, ∀ c < 64, ∀ x ∈ [w "words/q" [g, h, c], w "words/k" [h, c]], x * ((2 * Z.turn * 7900000 ^ 2).sqrt + 1) / 2 ^ turnBits + 2 ≤ 32639
  reach : ∀ g < 5, ∀ h < 8, (0 ≤ Z.reachQ g h ∧ 0 ≤ Z.reachK h ∧ headSquares (w "words/k" [h, ·]) (w "first_k" [h, ·, ·]) ≤ Z.reachK h ^ 2) ∧ ∀ n, Input 5120 13861 n →
    headSquares (w "words/q" [g, h, ·]) (fun p c => line codeFinest n fun k => w "q" ([g, h, p, c] ++ k)) ≤ Z.reachQ g h ^ 2 ∧
    headSquares (w "words/k" [h, ·]) (fun p c => line codeFinest n fun k => w "k" ([h, p, c] ++ k)) ≤ Z.reachK h ^ 2
  scores : ∀ g < 5, ∀ h < 8, word w "words/boost" * ((Z.reachQ g h * Z.root / 2 ^ turnBits + 11) * (Z.reachK h * Z.root / 2 ^ turnBits + 11)) ≤ most i
  output : Z.peak < 2 ^ 15 ∧ ∀ g < 5, ∀ h < 8, (w "words/o" [g, h] + spare) / 2 ^ (26 + more) + 1 ≤ Z.peak
  inner : inner.Suits w (Z.middle w)
  curves : ∀ name ∈ halves i, ∀ g ≤ (group i).top, Z.curve name g * 7900000 / 2 ^ 22 + 1 ≤ 2 ^ 23 ∧
    ∀ x, |x| ≤ 96 / (1 + w ("words/" ++ name ++ "times") [g]) * 7900000 → |silu w name g x| ≤ Z.curve name g
  outer : (outer i).Suits w (Z.ending w i) ∧ (outer i).Carries w (Z.ending w i)
def Valid (w : Tensors) : Prop := Once w ∧ ((outer 0).Suits (w 0) (72 * 2 ^ 22) ∧ (outer 0).Carries (w 0) (72 * 2 ^ 22)) ∧ ∀ i < 49, i ≠ 0 → ∃ Z, Fitted (w i) i Z

variable {w : Layer} {i t r g h p c : ℕ} {Z : Sizes} {X : ℕ → Ints.Row} {V n : ℕ → ℤ}
/-- What a layer needs of a row of the stream. -/
def Good (X : Ints.Row) : Prop := Input 5120 13861 (X.code · / 8) ∧ ∑ c ∈ range 5120, sixteenths (X.code c) ^ 2 ≤ 221328 ^ 2 ∧ ∑ c ∈ range 5120, ((sixteenths (X.code c) + 3) / 8) ^ 2 ≤ 27720 ^ 2 ∧ |X.carry| ≤ 2 ^ 24
theorem outer_roomy (i) : (outer i).roomy ∧ (outer i).target ≤ 2 ^ (outer i).shift * (8 * 13824) := by unfold outer; split_ifs <;> decide
/-- All that is known of a layer. -/
structure Sound (w : Layer) (i : ℕ) (Z : Sizes) : Prop extends Fitted w i Z where
  later : i ≠ 0
  facts : Facts w i
  ranges : ∀ r ∈ ranges i, r.Holds w
  caps : ∀ q ∈ caps i, q.Holds w
  rooms : ∀ name ∈ halves i, Roomed w name (group i).top
def cross (w : Layer) (X : ℕ → Ints.Row) (t : ℕ) (X' : ℕ → Ints.Row) (r g h : ℕ) : ℤ := word w "words/boost" * ∑ p ∈ range 2, ∑ c ∈ range 64, query w X t g h p c * key w X' r h p c
variable (S : Sound w i Z)
include S
variable [Dial.Sound]
/-- A half with its index: none, or an expert. -/
def Part (i : ℕ) (name : String) (under : List ℕ) : Prop := name = "" ∧ under = [] ∨ routes i ∧ name = "routed_" ∧ ∃ E < 128, under = [E]
end KL.Llama
