-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Judges.Protocol
import Proofs.Keys.Counts

/-! A judge's honest provers make few queries. -/

open Statements
namespace Proofs.Keys

theorem cheap_judge {J : Judge} (plans : JudgeProverSetup J) (placement) :
    Cheap (plans.provers placement) (KL.Klv.honestLinks J.contents.schedules plans.description) := by
  have honest {J : KL.Says.Judging} {T L a b proofs X most} (ok : J.planned T L a b proofs X most) : KL.Klv.honest T X proofs most :=
    (Bool.and_eq_true_iff.1 ok).1
  have ok := plans.accepted
  dsimp only at ok
  have modest := modest_of (honest ok) (tier_le J.contents.schedules.pair)
  have yes : J.contents.schedules.pair.passes := Judges.passes J
  have one : ∀ I ∈ J.iop.weights.index, Light I := fun I m => light_side (Judges.ownFrames J).weightsSide I ((congrArg (I ∈ ·.index) (Judges.ownFrames J).ew).mpr m)
  have two : ∀ I ∈ J.iop.safeguard.index, Light I := fun I m => light_side (Judges.ownFrames J).safeguardSide I ((congrArg (I ∈ ·.index) (Judges.ownFrames J).es).mpr m)
  exact .of (P := J.iop) modest (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (string_length ⟨J.contents, none, false⟩ ⟨J.model, ⊤, ⊤⟩) ⟨⟨_, rfl⟩, _, rfl⟩ rfl
    (fun _ _ _ => releases_format (T := J.contents.schedules) yes false J.conditions.1 one _ _ _ _ _)
    (fun _ _ _ => releases_format (T := J.contents.schedules) yes true
      ((KL.Says.Judging.ofText J.description).meaning J.contents.schedules J.contents.layout ⊤).Shaped (byKernel% two) _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ _ _ _ => even_follow _ _ _ _ _ _)
    (fun p => ⟨_, _, modest, rfl, rfl, fun second => effort_keyed (F := ⟨J.contents, none, false⟩) (M := ⟨J.model, ⊤, ⊤⟩) second
      (Iop.online_runs (S := (Judges.src J).kernel) (Judges.passes J) second) p⟩)
    ⟨(Option.length_toList_le (o := J.parameters.publicIndex)).trans (show 1 ≤ 32 by norm_num), fun I m => by
      cases (Judges.sameIndexed J placement).publicIndex_eq.symm.trans (Option.mem_toList.1 m); exact light_kernel (Judges.formed J) ..⟩

end Proofs.Keys
