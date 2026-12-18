-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideSeen.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.BroadParts
/-! The tensors as the family has them. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Allow.WideEq
open KL KL.Spec KL.Ints KL.Broad Finset Function
attribute [local instance] Llama.Dial.plain Menu.Depth.reach
variable [Menu.Depth]
abbrev K := Menu.broadParts
theorem split_iff (i : ℕ) (k : String) : K.split ⟨.weight, i, k⟩ = decide (k = "mask/wide/dense*") := by simp [Menu.Parts.split, Menu.broadParts, Menu.Family.placing]
def moved : List (String × ℕ × ℕ) := ("second_down", 1, 255) :: Menu.grouped "" 0 255 ["loudness", "peaks"]
def keyOf (k : String) := if Menu.Parts.shared k = false then "wide/" ++ k else k
theorem key_is (k : String) : K.key .weight k = keyOf k := by have : K.own = true := rfl; simp [Menu.Parts.key, this, keyOf]
theorem seen_is (W : Tensors) (i k) (h : k ≠ "mask/wide/dense*") (l) : K.seen W i k l = match moved.lookup k with
    | none => W i (keyOf k) l | some (j, t) => if l.getD j 0 ≤ t then W i (keyOf k) (l.modify j (if t = 255 then K.place W i else id)) else 0 := by
  show K.see (ofWeights W) ⟨.weight, i, k⟩ l = _
  unfold Menu.Parts.see
  rw [split_iff]; simp only [h, decide_false, Bool.false_eq_true, if_false, ← key_is]; rfl
abbrev Still (k : String) : Prop := moved.lookup k = none ∧ k ≠ "mask/wide/dense*" ∧ Menu.Parts.shared k = false
theorem seen_own (W : Tensors) (i k) (h : Still k) : K.seen W i k = W i ("wide/" ++ k) := funext fun l => by rw [seen_is W i k h.2.1, h.1, keyOf, if_pos h.2.2]
theorem seen_shared (W : Tensors) (i k) (h : moved.lookup k = none ∧ k ≠ "mask/wide/dense*" ∧ ¬Menu.Parts.shared k = false) : K.seen W i k = W i k := funext fun l => by rw [seen_is W i k h.2.1, h.1, keyOf, if_neg h.2.2]
abbrev Moves (k : String) (j : ℕ) : Prop := moved.lookup k = some (j, 255) ∧ k ≠ "mask/wide/dense*" ∧ Menu.Parts.shared k = false
theorem seen_spot (W : Tensors) (i k j) (h : Moves k j) (l : List ℕ) (m : l.getD j 0 < 256) : K.seen W i k l = W i ("wide/" ++ k) (l.modify j (K.place W i)) := by
  rw [seen_is W i k h.2.1, h.1, keyOf, if_pos h.2.2]; exact if_pos (Nat.le_of_lt_succ m)
end Allow.WideEq
