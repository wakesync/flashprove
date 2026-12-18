-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadFacts.lean: what the family wide's proofs know of weights and of honest numbers. -/
import KL.BroadBody
import KL.MenuIntsValid
import KL.WideFillRanks
namespace KL.Broad
open Finset Function Spec KL.Ints
open Sized (line)
variable [Z : Shape] [Reach] (m w : Layer)
abbrev Head (h y p c : ℕ) : Prop := h < Z.p + 1 ∧ y < 2 ∧ p < 2 ∧ c < 64
/-- Ranges, switches and masks of a live layer. -/
structure Facts : Prop where
  ok : Z.ok
  words : ∀ q ∈ singles 1, 0 ≤ word w ("words/" ++ q.1) ∧ word w ("words/" ++ q.1) < 2 ^ q.2
  ranges : ∀ r ∈ ranges 1 ++ firsts, r.Holds w
  model : ∀ r ∈ Broad.ranges 0, r.Holds m
  last : Bits (m "live/last" [·]) 8192 ∧ #{c ∈ range (Z.c + 1) | m "live/last" [c] = 1} ≤ 32
  kind : lit w "plain" = 1 ∧ lit w "experts" = 0 ∨ lit w "plain" = 0 ∧ lit w "experts" = 1
  normed : ∀ k ∈ normedKinds, lit w k = 0 ∨ lit w k = 1 ∧ word w ("words/plain_" ++ k) = 0
  pick : w "words/pick" [0] + w "words/pick" [1] + word w "words/still" = 1
  short : Llama.Short w "" Z.n
  routed : lit w "experts" = 1 → Llama.Short w "routed_" Z.r ∧ 7 ≤ Z.e ∧ (∀ j < 8, w "mask/wide/chosen*" [j] = if j < Z.k + 1 then 1 else 0) ∧
    (∀ j < 256, m "mask/wide_expert*" [j] = if j < Z.e + 1 then 1 else 0) ∧ ∀ j < 64, m "mask/wide_group*" [j] = if j < Z.r + 1 then 1 else 0
/-- What soundness needs of the caps. -/
def Brief : Prop := ∀ V, ∀ g < Z.n + 1, ∀ j < 128, |line codeFine (input m (inner.code w V · / 8)) fun k => w "up" (g :: j :: k)| ≤ 7900000
/-- The router's numbers fit their planes. -/
structure Ranks (L : ℕ → ℤ) : Prop where
  logits : ∀ k < Z.e + 1, |L k| ≤ 2 ^ 41 + 2 ^ 40
  lift : |word w "words/lift"| ≤ 2 ^ 41
  grade : ∀ k < Z.e + 1, 0 ≤ word w "words/by_sigmoid" * sigmoidOf w L k + w "words/bonus" [k] ∧ word w "words/by_sigmoid" * sigmoidOf w L k + w "words/bonus" [k] < 2 ^ 14 - 1
  shares : ∀ r < 8, (0 ≤ mark w L r ∧ mark w L r < 2 ^ 24) ∧ (0 < total w L r ∧ total w L r ≤ 2 ^ 56) ∧ given w L r < 2 ^ 16
omit m w in
theorem roomy (i) : (outer i).roomy ∧ inner.roomy :=
  have k {N : Ints.Norm} (h : N.roomy) : Norm.roomy { N with width := Z.c + 1 } := decide_eq_true ⟨Nat.succ_pos _, (of_decide_eq_true h).2⟩
  ⟨k (Z.aim.every (P := fun _ N => N.roomy) i (by cases Z.aim <;> exact ⟨by decide, fun _ => by decide⟩)), k (by cases Z.aim <;> decide)⟩
omit w in
/-- What a layer needs of a row of the stream. -/
def Good (X : Row) : Prop := Input (Z.c + 1) (Sized.long m (Z.aim.far + 2)) (X.code · / 8) ∧ ∑ c ∈ range (Z.c + 1), sixteenths (X.code c) ^ 2 ≤ (16 * Z.aim.far + Sized.across m) ^ 2 ∧
  ∑ c ∈ range (Z.c + 1), ((sixteenths (X.code c) + 3) / 8) ^ 2 ≤ (2 * Z.aim.far + Sized.across m) ^ 2 ∧ |X.carry| ≤ 2 ^ 24
variable (X : ℕ → Row) (t : ℕ)
abbrev coded : ℕ → ℤ := inner.code w (middle m w X t)
def Roots (key : String) (x : ℤ) : Prop := lit w key = 1 → let q := x + word w ("words/" ++ key ++ "_eps"); (0 ≤ q ∧ q.sqrt < 2 ^ 51) ∧ 0 ≤ ratio w key x ∧ ratio w key x < 2 ^ 20
def Fires (name : String) (under : List ℕ) (n : ℕ → ℤ) (top : ℕ) : Prop := ∀ g ≤ top, 1 + w ("words/" ++ name ++ "times") [g] ∣ 96 ∧ ∀ j < 128,
  |scaled w name g (line codeFine (input m n) fun k => w (name ++ "gate") (under ++ g :: j :: k))| < 2 ^ 27 ∧ |hidden m w name under n g j| ≤ 2 ^ 23
/-- A layer's numbers on the row t fit their planes. -/
structure Fits : Prop where
  heads : ∀ h y p c, Head h y p c → (∀ k ∈ ["q", "k"], Roots w k (squares m w X k t h y) ∧ |turned m w X k t h y p c| ≤ 2 ^ 15) ∧ |sums m w X "v" t [h, y, p, c]| ≤ 8257120 ∧
    0 ≤ w "words/o" [h, y] ∧ w "words/o" [h, y] + slack < 32767 * 2 ^ (26 + Reach.more)
  outputs : Roots w "o" (squared (output m w X "second_o" t)) ∧ Roots w "down" (squared (second m w (coded m w X t)))
  inner : inner.Fits w (middle m w X t)
  plain : Fires m w "" [] (coded m w X t · / 8) Z.n
  routed : lit w "experts" = 1 → Ranks w (logit w (coded m w X t)) ∧ ∀ x < Z.e + 1, Fires m w "routed_" [x] (shared w (coded m w X t)) Z.r
  small : ∀ c < Z.c + 1, |middle m w X t c| ≤ 2 ^ 56 ∧ |ending m w X t c| ≤ 2 ^ 56
/-- A query on a key that may be another text's, at any distance. -/
def cross (X' : ℕ → Row) (r h y : ℕ) (far : ℤ) : ℤ := ∑ z ∈ range 2, w "words/join" [h, y, z] * ∑ p ∈ range 2, ∑ c ∈ range 64, turned m w X "q" t h z p c * turned m w X' "k" r h z p c - far
variable {m w}
theorem Facts.abs (F : Facts m w) (key) {axes} (lo hi : ℤ) {n l A} (k : ⟨key, axes, lo, hi, n⟩ ∈ Broad.ranges 1 ++ firsts) (hl : List.Forall₂ (· ≤ ·) l (tops axes)) (h : -A ≤ lo ∧ hi ≤ A := by norm_num) : |w key l| ≤ A :=
  have := F.ranges _ k l hl; abs_le.2 ⟨h.1.trans this.1, this.2.trans h.2⟩
variable [Menu.Depth]
omit Z in
/-- What enters a layer's last norm. -/
def entering (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, t => u t
  | i + 1, t => ending (Z := shape (i + 1) w) (w 0) (w (i + 1)) (rows w u i) t
omit Z in
theorem rows_eq (w u i t) : rows w u i t = (@outer (shape i w) i).row (w i) (entering w u i t) := by cases i <;> rfl
omit Z in
/-- Honest rows fit, layer by layer. -/
def Runs (w : Tensors) (i : ℕ) : Prop := ∀ u, (∀ t c, |u t c| ≤ (Menu.most : ℤ)) → ∀ t < 32 * Reach.spans, let _ := shape i w; let V := entering w u i t
  ((outer i).Fits (w i) V ∧ 0 ≤ word (w i) "words/gain" ∧ round (word (w i) "words/gain" * (outer i).length (w i) V) 32 < 2 ^ (outer i).spill) ∧
  (i ≠ 0 → Fits (w 0) (w i) (rows w u (i - 1)) t ∧ ∀ u', (∀ t c, |u' t c| ≤ (Menu.most : ℤ)) → ∀ r < 32 * Reach.spans, ∀ h y, Head h y 0 0 → ∀ far, far = 0 ∨ (∃ d < Reach.spans, ∃ d' < 64, far = w i "words/far" [d, d']) →
    |cross (w 0) (w i) (rows w u (i - 1)) t (rows w u' (i - 1)) r h y far| ≤ 2 ^ 34 - 256)
end KL.Broad
