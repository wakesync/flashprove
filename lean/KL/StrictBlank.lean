-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StrictBlank.lean: a frame without the fix strict, and the zeros of the plainest weights. -/
import KL.TurnHolds
import KL.WidthHolds
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron Says Says.Fix
variable {X : Whole} {w : Tensors} {i : ℕ}
variable (X) in
def lax : Whole := { X with Z := { X.Z with strict := (false, false, false) } }
theorem strict_kind : ∀ q ∈ X.Z.groupData ++ X.Z.widthData, q.1 ∈ [⟨.data, 0, "group/live"⟩, ⟨.data, 0, "group/reads"⟩, (⟨.data, 0, "width/odd"⟩ : Nm)] := by
  unfold Frame.groupData Frame.widthData; split_ifs <;> simp
theorem once_kind : ∀ q ∈ X.onceData, q.1.kind = .data := List.forall_mem_cons.2 ⟨rfl, List.forall_mem_append.2 ⟨fun q m => (data_kind q m).1, by
  rw [← List.append_assoc]; exact List.forall_mem_append.2 ⟨fun q m => by have := strict_kind q m; generalize q.1 = n at this; revert n; simp, fun q m => (Frame.pin_kind q m).1⟩⟩⟩
/-- The plainest matrices and gains are 0. -/
theorem blank_zero {W : World} (h : Lies X.blank W) {key ixs} (m : X.among i (key, ixs) ∈ X.sets) (n : key ∉ ["numbers1", "numbers2", "last/numbers", "sources", "heat", "far", "turn_q", "turn_k"]) : W.weights i key = 0 :=
  h.zero (n := ⟨.weight, i, key⟩) (vs := ixs.mapIdx (fun k x => ⟨x.top, 100 + k⟩) ++ [Axis.limb 4]) (List.mem_map.2 ⟨_, m, by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
    have p (vs) : plain key vs = 0 := by unfold plain; split <;> simp [n]
    simp only [among_is, plainest, n, p, false_and, if_false, ite_self]⟩)
    (List.nodup_append.2 ⟨List.nodup_iff_injective_get.2 fun a b c => Fin.ext (by simpa using congrArg Var.name c), by simp, by simp +contextual [List.mem_mapIdx, Axis.limb]; rintro _ _ _ rfl; simp; omega⟩)
end KL.Bf16.Whole
