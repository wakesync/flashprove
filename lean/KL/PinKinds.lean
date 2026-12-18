-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PinKinds.lean: weights that meet the pins on picks pass their rules. -/
import KL.PinRefit
import KL.MixExperts
namespace KL.Bf16.Frame
open Finset Function Spec Nemotron Mix
open Whole (counted)
/-- **A layer meets its pins on picks.** -/
def Picks (Z : Frame) (chosen : ℕ) (w : Tensors) (i : ℕ) : Prop := let live := Among.Holds ⟨i, "live", each [Experts.turn], 0, 1, 0⟩ w
  (1 < Z.pinAt i 2 → live ∧ Z.pinAt i 2 ≤ 32 ∧ numbers w i "live" [Z.pinAt i 2 - 1] = 1) ∧ (0 < Z.pinAt i 3 → Z.pinAt i 3 < chosen → live ∧ numbers w i "live" [Z.pinAt i 3] = 0)
theorem picks_pass {Z : Frame} {chosen} {V : World} (ok : chosen ≤ 32) (h : ∀ i < Z.layers, Z.Picks chosen V.weights i) : (Z.kindRules chosen).Hold V := fun x he => by
  refine ⟨List.forall_mem_flatMap.2 fun i m => ?_, nofun, nofun⟩
  obtain ⟨low, high⟩ := h i (List.mem_range.1 m)
  have bit {j} {y : ℤ} (U : Among.Holds ⟨i, "live", each [Experts.turn], 0, 1, 0⟩ V.weights) (le : j ≤ 31) (k : numbers V.weights i "live" [j] = y) : prime ∣ (counted i "live" [.num j] 0).val V x - y := by
    simpa [counted, Ex.val_upTo] using (Choice.val_is (y := y) U (ok_zero.update (v := Experts.turn) le) (by simp) (by simpa using k)).symm.dvd
  simp only [kindPins, List.forall_mem_append, List.mem_ite_nil_right, List.mem_singleton, and_imp, forall_comm (α := Ex), forall_eq]
  exact ⟨fun a => bit (j := Z.pinAt i 2 - 1) (y := 1) (low a).1 (by have := low a; omega) (by simpa using (low a).2.2), fun a b => by simpa using bit (j := Z.pinAt i 3) (y := 0) (high a b).1 (by omega) (by simpa using (high a b).2)⟩
end KL.Bf16.Frame
