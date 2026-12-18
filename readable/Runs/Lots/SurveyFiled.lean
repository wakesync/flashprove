-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Survey
/- What the checks on the published entries have shown. -/
namespace KL.Lots
open _root_.KL.Even Spec Bridge
variable {p : ℕ} [Big p] [_root_.Fact p.Prime] {C : Site} {S : Survey} {u : List ℕ → ZMod p} {filed : List (Entry × ℕ × Cuts)} {more : List Entry}
structure Filed (p : ℕ) (C : Site) (S : Survey) (filed : List (Entry × ℕ × Cuts)) (more : List Entry) : Prop where
  (sorted : C.loose.ordered [] = true) (all : filed.all (C.filed p) = true) (other : ∀ y ∈ more, y.n.kind ≠ .weight)
  (sizes : C.row = S.row ∧ C.W = 2 ^ 25) (marks : ∀ g ∈ C.marks.toList, (g.1.c, g.1.top + 1) ∈ S.masks)
theorem cast_least (u : List ℕ → ZMod p) : (fun (_ : ℕ) l => (((u l).valMinAbs : ℤ) : ZMod p)) = fun _ => u := by simp
theorem Filed.hold (h : Filed p C S filed more) (r : S.Runs u) : C.loose.M.Hold fun l => (u l).valMinAbs := by
  refine ⟨List.forall_mem_map.2 fun _ m => ?_, nofun⟩
  obtain ⟨g, a, rfl⟩ := Site.mem_map m; obtain ⟨k, e⟩ := r _ (h.marks g a)
  refine ⟨⟨k, fun i le => ?_⟩, nofun⟩
  show (u [g.1.c + i, C.row]).valMinAbs = _
  rw [h.sizes.1, e i (Nat.lt_succ_of_le le)]; split; swap; · simp
  rw [ZMod.valMinAbs_def_pos, ZMod.val_one, if_pos]; rfl
  have := (_root_.Fact.out : p.Prime).two_le; omega
end KL.Lots
