-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixPins.lean: what the pins on picks force in the mixed frame. -/
import KL.MixLine
import KL.PinHolds
namespace KL.Bf16.Mix.Sizes
open Finset Function Spec Ends Nemotron
open Bf16.Whole (counted bit_is)
variable (S : Sizes) (X : Bf16.Whole) (w : Tensors) (i : ℕ)
/-- **What they show of a layer.** -/
structure Pinned : Prop where
  low : 1 < X.Z.pinAt i 2 → X.Z.pinAt i 2 ≤ 32 → numbers w i "live" [X.Z.pinAt i 2 - 1] = 1
  high : 0 < X.Z.pinAt i 3 → X.Z.pinAt i 3 < S.chosen → X.Z.pinAt i 3 < 32 → numbers w i "live" [X.Z.pinAt i 3] = 0
variable {S X w i}
theorem pinned (F : (S.core X.Z).Format X w) (hi : i < X.Z.layers) : S.Pinned X w i := by
  obtain ⟨U, W, D, rfl, R⟩ := id F
  have P := ((R.of_all (.tail _ (.head _))).of_all (.tail _ (.head _))); replace P x m e he := (P e he).zero x (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, m⟩)
  simp only [Frame.kindPins, List.forall_mem_append] at P
  obtain ⟨c, d⟩ := P
  have L : Among.Holds ⟨i, "live", each [Experts.turn], 0, 1, 0⟩ W.weights := U _ (List.mem_append_right _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp [plan, Plan.parts, Part.sets, Experts.part, Experts.shapes, Experts.span]⟩)))
  refine ⟨fun lt le => ?_, fun p lt le => ?_⟩
  · simpa using bit_is (y := 1) L (ok_zero.update (v := Experts.turn) (i := X.Z.pinAt i 2 - 1) (by simp; omega)) (.inr rfl) (by convert c _ (by rw [if_pos lt]; exact .head _) _ ok_zero using 2; simp [counted, Ex.val_upTo])
  · simpa using bit_is (y := 0) L (ok_zero.update (v := Experts.turn) (i := X.Z.pinAt i 3) (by simp; omega)) (.inl rfl) (by convert d _ (by rw [if_pos ⟨p, lt⟩]; exact .head _) _ ok_zero using 1; simp [counted, Ex.val_upTo])
end KL.Bf16.Mix.Sizes
