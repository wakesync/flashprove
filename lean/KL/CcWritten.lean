-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcWritten.lean: layers that all members of a class have. -/
import KL.CardsSaysMenu
namespace KL.Says.Menu
open KL.Klv KL.Bridge KL.Ends
open KL.Menu (Depth families)
open StatementLanguage hiding Model Meaning
theorem held_length [Depth] {D M w} : (held D M w).1.layers.length = KL.Menu.depth w := by
  unfold held; cases (if Depth.far then D.cells else none) <;> simp only [Option.elim, heldNear, heldFar] <;> split_ifs <;> simp [Sized.program, Mixed.program, Broad.program, Chunks.program, Distant.program, shape]
theorem held_width [Depth] {D M w} : (held D M w).1.width ≤ 8192 := by
  unfold held; cases (if Depth.far then D.cells else none) <;> simp only [Option.elim, heldNear, heldFar] <;> split_ifs <;> simp only [Sized.program, Mixed.program, Broad.program, Chunks.program, Distant.program, shape] <;> exact KL.Menu.width_le w
theorem unread {N : Numbers} {a l t i row} (z : ∀ c < a.width, row c = 0) : (((meaning a N).probe l t i row).getD 0 : ℚ) = 0 := by
  have (R : Rules) (N) : ((R.meaning a N).probe l t i row).getD 0 = 0 := by
    have (x : ℕ → ℚ) : ∑ c ∈ Finset.range a.width, x c * row c = 0 := Finset.sum_eq_zero fun c m => by rw [z c (Finset.mem_range.1 m), Int.cast_zero, mul_zero]
    cases t; swap; exact this _
    simp only [Rules.meaning, NumberFormat.meaning, this]; cases NumberFormat.State.inputs .. <;> rfl
  cases N <;> exact this ..
/-- A rule shuts each family out, or wants its place i or a later one. -/
def written [Depth] (D : KL.Llama.Dial) (i : ℕ) : Bool := let zero := (KL.Menu.more D).rules.zero
  i = 0 ∨ (families D).all fun F => let on := F.switch 0 "family"; on * 1 ∈ zero ∨ ∃ j < KL.Menu.layers, i ≤ j ∧ on * ((1 - F.switch (j + 1) F.whole) * 1) ∈ zero
/-- The class has so many places, or all members have place i. -/
def Taps (_ : Papers) (L : Setup) (i : ℕ) : Bool := match L.lineup with | .menu P D => i = @KL.Menu.layers P ∨ written D i | _ => false
variable {T : Papers} {L : Setup}
theorem deep (h : suits T L) (w) (F : (pairMeaning T L).Format w) {P : Depth} {D i} (U : L.lineup = .menu P D) (long : written D i) :
    i < (held D (whole T L D) (L.at .weight w w)).1.layers.length := by
  obtain ⟨⟨⟨_, m, F⟩, _⟩, _⟩ := F; rw [suits, U] at h
  obtain rfl : _ = (whole T L D).player.branch := by simpa [pair_eq U] using List.mem_of_getElem? m
  replace F : (whole T L D).Format (L.at .weight w w) := F
  obtain ⟨_, G, C, -⟩ := chosen h F; rw [held_length]
  have some := some_layer C (KL.Menu.format_is ▸ F.1.1 :).1
  obtain ⟨W, -, e, H⟩ := F.1.2; generalize L.at .weight w w = x at *; subst e
  have on : (G.switch 0 "family").val W 0 = 1 := (C.deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _))
  have no {a} (m : a ∈ (KL.Menu.more D).rules.zero) : a.val W 0 ≠ 1 := fun z => absurd (Spec.zero_of_le (z ▸ (H 0 ok_zero).zero a m) (by simp) (by simp)) one_ne_zero
  obtain rfl | k := of_decide_eq_true long; · omega
  obtain k | ⟨j, lt, le, k⟩ := of_decide_eq_true (List.all_eq_true.1 k G C.mem); · exact absurd (by simp [on]) (no k)
  by_contra few
  have off : (G.switch (j + 1) G.whole).val W 0 = 0 := (C.deep.2 (j + 1) lt).trans (if_neg (by omega))
  exact absurd (by simp [on, off]) (no k)
end KL.Says.Menu
