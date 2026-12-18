-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.ExtraSystemExists

/-! Descriptions that pass the checks have published separators that suit a system. -/

noncomputable section
namespace Proofs.Extra.Deploy
open Statements

theorem allResults_gives {n α} {g : Fin n → Option α} {f} (h : allResults g = some f) (i) : g i = some (f i) := by
  unfold allResults at h; dsimp only at h; split at h <;> cases h
  simp

attribute [local irreducible] checkSharing checkSameWeightsProofs areUniform allResults Statements.translate in
theorem _root_.Proved.passingDescriptionsFormASystem : delta% Statements.Goal.passingDescriptionsFormASystem := by
  intro X w server judge tie uniform passes yes free
  have k := yes
  unfold flashProveCompatibilityCheck at k
  simp only [Option.bind_eq_bind, Option.pure_def, Option.mem_def, Option.bind_eq_some_iff, guard, Option.ite_none_right_eq_some, failure, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨F, f, R, r, twin, t, _, ⟨⟨⟨⟨shared, tied⟩, -⟩, -⟩, -⟩, -⟩ := k
  choose P parsed read using fun i => Option.map_eq_some_iff.1 (allResults_gives f i)
  obtain rfl := funext read; obtain rfl := funext fun e => Option.some.inj (allResults_gives t e); replace r := allResults_gives r
  have own i : X.K.publishedSeparators (server i).description = let T (c : ℕ) := (P i (.ofNat _ c)).schedules
      ⟨(T 0).model.frame, (T 0).guard.frame, (T 0).model.bound, (T 0).guard.bound, (T · |>.describe), (T · |>.indexFrame), (T · |>.states), none⟩ := by
    show publishedSeparators _ = _; unfold publishedSeparators; rw [parsed]
  have their e : X.L.publishedSeparators (tie e).verifier = ((R e).papers.guard.frame, (R e).papers.guard.bound, (R e).papers.describe) := by
    show Option.elim _ _ _ = _; rw [r]; rfl
  unfold checkSameWeightsProofs at tied
  have each e := (KL.Bond.circle_gives ((of_decide_eq_true tied).2.1 (Nat.pos_iff_ne_zero.1 (Fin.pos e)))).2.2 e
  refine ⟨⟨w, fun i => { server i with separators := X.K.publishedSeparators (server i).description }, judge, tie, fun e => X.L.publishedSeparators (tie e).verifier, passes, uniform, yes, free, fun i j g e => ?_, fun e e' same => ?_, fun e i p => ?_⟩, rfl, rfl, .rfl, .rfl, .rfl, .rfl⟩
  · unfold checkSharing at shared
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Fin.getElem_fin, Vector.getElem_ofFn] at shared
    have z := congrArg (·.1.2.2.2) (shared.1.1.1.2 i j g e)
    cases g
    · exact (congrArg (·.label) (own i)).trans (z.trans (congrArg (·.label) (own j)).symm)
    exact (congrArg (·.label') (own i)).trans (z.trans (congrArg (·.label') (own j)).symm)
  · have z := congrArg Prod.fst ((each e).2.2 e' same.symm).2
    rw [their, their]; exact ⟨congrArg (·.frame) z, congrArg (·.bound) z⟩
  dsimp only; rw [their, own]
  exact (each e).1 _ (.inr (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_ofFn.2 ⟨_, rfl⟩⟩))

end Proofs.Extra.Deploy
