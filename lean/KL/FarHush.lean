-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarHush.lean: the plainest weights have the format, hear no source and have q = k = 0. -/
import KL.FarFill
namespace KL.Far.Whole
open Spec Ends Nemotron Bf16
abbrev hush (X : Whole) : Blank := X.blank
variable {X : Whole} {W : World}
theorem hush_zero (ok : X.ok) (h : Lies X.hush W) : Hushed X.Z.layers W.weights := fun i hi key m => by
  obtain ⟨s, a, rfl⟩ : ∃ s ∈ words X.Z i, s.1 = key := by revert key; simp [words, ok.bound, farShapes, Bf16.shapes]
  have e : (X.near.among i s).layer = i ∧ (X.near.among i s).key = s.1 := by unfold Bf16.Whole.among; split_ifs <;> exact ⟨rfl, rfl⟩
  have := List.mem_map_of_mem (f := fun q : Among => let vs := q.ixs.mapIdx fun k x => (⟨x.top, 100 + k⟩ : Var); ((⟨.weight, q.layer, q.key⟩ : Nm), vs ++ [Axis.limb 4], Bf16.Whole.plainest X.Z.binding q.layer q.key vs))
    (show X.near.among i s ∈ X.sets from List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem a⟩))
  simp only [e] at this
  rw [show ∀ vs, Bf16.Whole.plainest X.Z.binding i s.1 vs = Bf16.Whole.plain s.1 (vs ++ [Axis.limb 4]) by revert m; generalize s.1 = k; rintro (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩) <;> simp [Bf16.Whole.plainest],
    show Bf16.Whole.plain _ _ = 0 by unfold Bf16.Whole.plain; split; exacts [by revert m; generalize s.1 = k; rintro (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩) <;> rfl, rfl]] at this
  exact h.zero this (List.nodup_append.2 ⟨List.nodup_iff_injective_get.2 fun a b c => Fin.ext (by simpa using congrArg Var.name c), by simp, by simp +contextual [List.mem_mapIdx, Nemotron.Axis.limb]; rintro _ _ _ rfl; simp; omega⟩)
end KL.Far.Whole
