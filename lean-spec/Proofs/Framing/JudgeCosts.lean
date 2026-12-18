-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Plans
import Proofs.Keys.Judge

/-! A judge's honest provers make few queries under any labels. -/

set_option maxRecDepth 20000
noncomputable section
namespace Proofs.Extra.Judged
open Statements Proofs.Keys

section
variable {J : Judge} (plans : JudgeProverSetup J) (x : DomainSeparators)
theorem modest : Modest J.contents.schedules (KL.Klv.honestLinks J.contents.schedules plans.description) := by
  have honest {J : KL.Says.Judging} {T L a b proofs X most} (ok : J.planned T L a b proofs X most) : KL.Klv.honest T X proofs most :=
    (Bool.and_eq_true_iff.1 ok).1
  have ok := plans.accepted
  dsimp only at ok
  exact modest_of (honest ok) (tier_le J.contents.schedules.pair)

variable (J) in
theorem light : (∀ I ∈ J.iop.weights.index, Light I) ∧ (∀ I ∈ J.iop.safeguard.index, Light I) ∧ (J.iop.under x).indices.length ≤ 32 ∧ ∀ I ∈ (J.iop.under x).indices, Light I := by
  refine ⟨fun I m => light_side (Judges.ownFrames J).weightsSide I ((congrArg (I ∈ ·.index) (Judges.ownFrames J).ew).mpr m),
    fun I m => light_side (Judges.ownFrames J).safeguardSide I ((congrArg (I ∈ ·.index) (Judges.ownFrames J).es).mpr m),
    List.length_mapIdx.trans_le ((Option.length_toList_le (o := J.parameters.publicIndex)).trans (show 1 ≤ 32 by norm_num)), fun _ m => ?_⟩
  have all : ∀ I ∈ J.iop.indices, Light I := fun I m => by
    cases (Judges.sameIndexed J (default : J.iop.BatchLayout)).publicIndex_eq.symm.trans (Option.mem_toList.1 m); exact light_kernel (Judges.formed J) ..
  obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; exact (all _ (List.getElem_mem lt) :)

theorem cheap_under (p) : Cheap ((plans.provers p).under x) (KL.Klv.honestLinks J.contents.schedules plans.description) := by
  have yes : J.contents.schedules.pair.passes := Judges.passes J
  obtain ⟨one, two, three⟩ := light J x
  exact .of (P := J.iop.under x) (modest plans) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (string_length ⟨J.contents, none, false⟩ ⟨J.model, ⊤, ⊤⟩) ⟨⟨_, rfl⟩, _, rfl⟩ rfl
    (fun _ _ _ => Framing.releases_reframed (releases_format (T := J.contents.schedules) yes false J.conditions.1 one _ _ _ _ _))
    (fun _ _ _ => Framing.releases_reframed (releases_format (T := J.contents.schedules) yes true J.conditions.2 two _ _ _ _ _))
    (fun _ _ _ _ _ _ _ _ _ _ _ => even_follow _ _ _ _ _ _)
    (fun p => ⟨_, _, modest plans, rfl, rfl, fun second => effort_keyed (F := ⟨J.contents, none, false⟩) (M := ⟨J.model, ⊤, ⊤⟩) second
      (Iop.online_runs (S := (Judges.src J).kernel) (Judges.passes J) second) p⟩) three
end

end Proofs.Extra.Judged
