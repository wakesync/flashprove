-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberTenRoad.lean: each member of a spec with public numbers has tensors in its key's format. -/
import KL.MemberTenLaid
import KL.ReadTen
import KL.EvalTop
import KL.Walk
namespace KL.Eval.Transformer
open KL.Ends Spec Keygen
/-- **A member lies in the format**, within shapes that the layout has, and the copies of its tensors open to a network that runs as it does. -/
theorem lays_ten {spec : Dsl.Spec} {model S} {U : Lineup} {three s r q} (road : U matches .ten _ | .every ..) (one : spec.families = [model]) (walked : model.ten = .ok S) (key : U.bare.core = (Lineup.ten S).core) (served : U.served) :
    ∀ P ∈ U.members three ⟨U.cards, s, r, false⟩ q, ∃ shapes : Bridge.Shapes, (∀ laid sets, Bridge.withinAxes laid P.branch.once sets → shapes.Lie laid) ∧ ∀ M, IsMember spec M →
      ∃ w, ((∀ i k l, 2 * |w i k l| < prime) ∧ P.branch.Format w ∧ shapes.Hold w) ∧ ∀ w', Twins w' w → ∃ N ∈ model.openedTen w', (eval spec (.transformer N)).Equivalent (eval spec M) := by
  obtain ⟨Z, own, rfl⟩ : ∃ Z, U.core = .ten Z ∧ Z.bare = S := by cases U <;> cases road <;> cases key <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨x, ⟨text, -⟩, ⟨d, e⟩, near⟩ := Dsl.Model.ten_sized walked
  have a := Dsl.Model.numbers_ok text; have k : Keyed x Z := ⟨a.1, d, e⟩; obtain ⟨ok, p⟩ := players own served
  refine fun P m => ⟨_, (p P m).2, fun M y => ?_⟩
  cases M <;> obtain ⟨_, f, i, -, b⟩ := y <;> rw [one] at f <;> cases List.mem_singleton.1 f <;> have z := a.2.2.1.symm.trans i.1.1
  rotate_left; iterate 3 exact Dsl.Scheme.noConfusion z
  obtain ⟨u, v⟩ := k.member ok text i b
  exact ⟨_, ⟨u.1, (p P m).1 ▸ u.2, lay_holds⟩, fun w t => ⟨readTen x w, by rw [Dsl.Model.openedTen, text]; rfl, v w t _ _ k.reads (k.nearest (e ▸ near :))⟩⟩
end KL.Eval.Transformer
