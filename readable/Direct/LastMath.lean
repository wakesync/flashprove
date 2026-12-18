-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The shown rows of a last oracle. -/
import Direct.Oracle
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {x : Oracle.V}
local notation "c" => cardCount
local notation "pt" => Setting.ground.pt
/-- Row g plus e times row M, of a card. -/
def masking (e : ℕ → F) (a : Values) (i card f : ℕ) : F := a [i, c * (1 + f) + card] + e f * a [i, card]
def ShowsAt (x : Oracle.V) (e : ℕ → F) (v : Values) (i : ℕ) : Prop :=
  ∀ card < c, ∀ f < 2, evalF (v [card, f, ·]) x.code.decoded.len (pt i) = masking e x.rowsWord i card f
def ShowsAnswers (x : Oracle.V) (e : ℕ → F) (v : Values) : Prop :=
  ∀ z < 2, ∀ card < c, ∀ f < 2, pastF (v [card, f, ·]) x.code.padStart x.code.decoded.len (x.points [z]) = masking e x.answers z card f
/-- Rows that pass the tests are g + e M. -/
def Unmasks (x : Oracle.V) (e : ℕ → F) : Prop := ∀ v, (∃ B : Finset ℕ, #B ≤ x.code.tested ∧ ∀ i < x.code.n, i ∉ B → ShowsAt x e v i) →
  ShowsAnswers x e v → ∀ card < c, ∀ i < x.code.length, v [card, 0, x.code.randomness + i] = masking e x.value (x.code.randomness + i) card 0
theorem luck_last (h : x.Fine) (rows : 3 * c ≤ x.rows) :
    Pr [2] (fun raw => ¬ Unmasks x (coinsOf prime raw 0)) ≤ up (c * errMix prime 1 x.code.decoded) := by
  let g (a : Values) (card : ℕ) : Values := fun l => a [l[0]!, c * (1 + l[1]!) + card]
  have := Pr_list (List.range c) _ _ fun card _ => mix_agrees (counts := [2]) Setting.ground.distinct h.code.1 0 1 le_rfl (by simp)
    (g x.rowsWord card) (g x.answers card) x.rowsWord x.answers x.points 0 card
  refine (Pr_mono fun raw => not_imp_not.1 fun all => not_not.2 ?_).trans (this.trans (by simp))
  rintro v ⟨B, few, near⟩ ans card hc i hi
  obtain ⟨w₀, w₁, a, b, d⟩ := not_not.1 (not_exists.1 all card ⟨List.mem_range.2 hc, ·⟩) (fun l => v [card, l[1]!, l[0]!])
    ⟨fun f hf z hz => Eq.trans (by simp [mixF, g, masking]) (ans z hz card hc f hf).symm, B, few.trans x.code.tested_le,
      fun p hp m f hf => by simpa [mixF, g, masking] using (near p hp m card hc f hf).symm⟩
  have len : x.code.randomness + i < x.code.decoded.len := Nat.add_lt_add_left hi _
  have same {row u} (hr : row < x.rows) (hu : rowF pt u x.rowsWord x.answers x.points row x.code.decoded) :
      u (x.code.randomness + i) = x.value [x.code.randomness + i, row] :=
    h.outside trivial row hr _ _ _ hu (value_row (CodesKit.johnson_iff.1 h.code.1).1 hr hu) _ len (h.code.2.1.trans (Nat.le_add_right ..))
  have e₀ := same (row := c + card) (u := (w₀ [·, 0])) (by omega) (CodesKit.row_iff.2 ⟨fun z hz => by simpa [g] using a.1 0 two_pos z hz,
    a.2.imp fun _ => .imp_right fun k p hp m => by simpa [g] using k p hp m 0 two_pos⟩)
  have e₁ := same (row := card) (by omega) (b 0 one_pos)
  simpa [mixF, masking, ← e₀, ← e₁] using d _ len 0 two_pos
theorem luck_lasts {all : List Oracle.V} (h : ∀ x ∈ all, x.Fine ∧ 3 * c ≤ x.rows) (a b : F) :
    Pr [2] (fun raw => ¬ ((a + coinsOf prime raw 0 0 * b = 0 → b = 0) ∧ ∀ x ∈ all, Unmasks x (coinsOf prime raw 0))) ≤
      up (degreeRisk 1 + (all.map fun x => c * errMix prime 1 x.code.decoded).sum) := by
  refine luck_both ((Pr_mono fun raw => mt fun k z => ?_).trans (luck_linear (fun _ : Unit => a) (fun _ i => if i = 0 then b else 0) (by simp)))
    ((Pr_mono fun raw k => by simpa using k).trans (Pr_list all _ _ fun x m => luck_last (h x m).1 (h x m).2))
  simpa using (k (fun _ => by simpa [CoinV.entry, coinsOf] using z) ()).2 0 two_pos
end Readable.Direct
