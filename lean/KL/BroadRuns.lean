-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadRuns.lean: honest rows of the family wide fit, and its head's input is short (after MenuIntsPass). -/
import KL.BroadValid
import KL.BroadStream
namespace KL.Broad
open Finset Function Spec KL.Ints
open Sized (across)
variable [Menu.Depth] [Reach] {w : Tensors} {d i : ℕ}
attribute [local irreducible] Menu.Mask.live
/-- The layers up to d. -/
def Solid (w : Tensors) (d : ℕ) : Prop := (@Sized.Roots (shape 0 w).1 (w 0) ∧ @Closes (shape 0 w) (w 0) 0 (across (w 0) * Menu.most)) ∧ ∀ i ≤ d, i ≠ 0 → @Sound (shape i w) _ (w 0) (w i)
theorem Solid.good (h : Solid w d) (hi : i ≤ d) {u} (hu : ∀ t c, |u t c| ≤ (Menu.most : ℤ)) {t} (ht : t < 32 * Reach.spans) : let _ := shape i w; let V := entering w u i t
    ((outer i).Fits (w i) V ∧ 0 ≤ word (w i) "words/gain" ∧ round (word (w i) "words/gain" * (outer i).length (w i) V) 32 < 2 ^ (outer i).spill) ∧ Good (w 0) (rows w u i t) := by
  induction i with
  | zero => exact @Closes.fits (shape 0 w) _ _ _ _ _ _ h.1.2 h.1.1 (entries_short (fun c _ => hu t c) h.1.1.2.1.2)
  | succ i ih => have S := h.2 _ hi i.succ_ne_zero; intro _; exact S.outer.fits S.roots (S.fits (X := rows w u i) (ih (by omega)).2 ht).2
theorem Solid.runs (h : Solid w d) (hi : i ≤ d) : Runs w i := fun u hu t ht => ⟨(h.good hi hu ht).1, fun h0 => let _ := shape i w; have S := h.2 i hi h0; have G := (h.good (i := i - 1) (by omega) hu ht).2
  ⟨(S.fits G ht).1, fun _ hu' _ hr _ _ H _ => S.score G (h.good (i := i - 1) (by omega) hu' hr).2 ht hr H⟩⟩
theorem code_range (w u i r c) : 0 ≤ (rows w u i r).code c ∧ (rows w u i r).code c < 2 ^ 14 := rows_eq .. ▸ Norm.code_range (@spacious (shape i w) _ i).1.1 c
variable {B : Batch}
theorem head_small (w u i t c) (hc : c < Menu.width w) : |family.headAt w (Menu.alive w (family.code w u i t)) c| ≤ 2 ^ 15 := by
  have a := code_range w u i t c
  simp only [family, Menu.alive, hc, if_true, head_form a, sixteenths]
  split_ifs <;> rw [abs_le] <;> omega
theorem Solid.length (h : Solid w d) (c : fits B) (T : family.Tidy w) (f : family.Format w) (up : family.on 0 w "family" = 1) {u} (hu : ∀ t c, |u t c| ≤ (Menu.most : ℤ)) {t} (ht : t < 32 * Reach.spans) :
    4096 * family.length w (family.code w u d t) ≤ family.squares.val (ofWeights w) fun _ => 0 := by
  have b := (h.good le_rfl hu ht).2.2.2.1; have o := h.1.1.2.1.1; have l := last_few c T f up
  rw [show (shape d w).c + 1 = Menu.width w from Nat.sub_add_cancel T.width.2] at b; rw [Nat.sub_add_cancel T.width.2] at l
  have : family.length w (family.code w u d t) ≤ ∑ c ∈ range (Menu.width w), (((sixteenths ((rows w u d t).code c) + 3) / 8) ^ 2 + if w 0 "live/last" [c] = 1 then 2 ^ 20 else 0) := (if_pos rfl).trans_le <| sum_le_sum fun c k => by
    simp only [family, Menu.alive, mem_range.1 k, if_true, head_form (code_range ..)]
    split_ifs; exacts [le_add_of_nonneg_left (sq_nonneg _), (add_zero _).ge]
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at this
  change _ ≤ 4096 * ((across (w 0) + (2 * aimed.aim.far + 1)) * (across (w 0) + (2 * aimed.aim.far + 1)) + 2 ^ 25)
  have := aimed.aim.within; rw [show (shape d w).aim = aimed.aim from rfl] at b
  nlinarith [show (#{c ∈ range (Menu.width w) | w 0 "live/last" [c] = 1} : ℤ) ≤ 32 by exact_mod_cast l]
end KL.Broad
