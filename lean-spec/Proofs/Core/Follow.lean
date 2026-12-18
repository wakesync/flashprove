-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Bridge
import Proofs.Goals.Batches

/-! Batches follow the protocol parameters. -/

noncomputable section
open scoped Classical
open Statements Proofs.Front Proofs.Core

theorem Proved.batchesFollowShapes [KL.Final.Intake] : delta% Statements.Goal.batchesFollowShapes := by
  intro pp
  obtain ⟨V, chosen, k⟩ := reads pp
  have one (r : ClientRequest) (i) := k.takes i ⟨r.prompt, r.output, 0, 0⟩
  have e := k.parameters
  simp only [SeparatedParameters.FormsBatches]
  delta SeparatedParameters.iop SeparatedParameters.translated
  rw [e] at one
  rw [chosen.tools, e]
  refine ⟨⟨fun p => (shape_eq V p.1 ▸ p.2 : BatchLayout ((parOf V).shape p.1)), fun i lt q => ?_, fun i bytes p m => ?_, fun p => ⟨congrArg (·.slots) (shape_eq V p.1).symm, fun requests => and_congr ?_ ?_⟩⟩, fun i lt => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ j : Fin (V.last + 1), j.1 = i := ⟨⟨i, lt⟩, rfl⟩
    refine ⟨⟨i, (shape_eq V i ▸ q : BatchLayout (batchShapeOf ..))⟩, rfl, ?_⟩
    have (A B : BatchShape) (e : A = B) (q : BatchLayout A) : (e.symm ▸ (e ▸ q : BatchLayout B) : BatchLayout A).start = q.start := by subst e; rfl
    exact this _ _ (shape_eq V i) q
  · have (A B : BatchShape) (e : A = B) (q : BatchLayout B) : (e ▸ q : BatchLayout A).bytes = q.bytes := by subst e; rfl
    refine (this _ _ (shape_eq V p.1) p.2).trans ?_
    simp only [interp] at m
    split at m; swap; · cases m
    rename_i k
    obtain ⟨q, a, rfl⟩ := Option.map_eq_some_iff.1 m
    exact chosen_spec a (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le k.1)]; exact k.2.symm)
  · have (A B : BatchShape) (e : A = B) (q : BatchLayout B) : q.Admits requests ↔ (e ▸ q : BatchLayout A).Admits requests := by subst e; rfl
    exact this _ _ (shape_eq V p.1) p.2
  · exact forall₂_congr fun r _ => imp_congr_right fun _ => (one r p.1).symm
  · obtain ⟨i, rfl⟩ : ∃ j : Fin (V.last + 1), j.1 = i := ⟨⟨i, lt⟩, rfl⟩
    obtain ⟨a, -, -, -, -, q, k⟩ := Proved.fullBatchesAdmitted V i
    simp only [one]
    rw [shape_eq]
    exact ⟨a, q, k⟩
