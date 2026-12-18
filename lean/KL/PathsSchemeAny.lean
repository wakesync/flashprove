-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeAny.lean: soundness under any seal that passes its check, not only the indexer's. -/
import KL.PathsSchemeTie
noncomputable section
namespace KL.Keyed.Indexed
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths Keyed.Proof.Sound Counted
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing (CheatsAtMost Named)
open Keyed.Top (CutAtHeads cutAtHeads proofOfFiles)
open Quick.Run (L)
open scoped ENNReal Classical
variable [Lifetime]
namespace Rooms
variable {pp : Keyed.Rooms.PublicParameters} (passes : Passes pp) (rule : passes.toPasses.Rule)
include passes in
theorem heads (room : pp.Room) : CutAtHeads (pp.room 0) = CutAtHeads (pp.room room) := by
  have long (S S' : Guarded HashCore.F128.p128) (e : (S.rows, S.guard.rows) = (S'.rows, S'.guard.rows)) :
      headLength (S.model.scheme.dress S.model.schemeLayout).salted = headLength (S'.model.scheme.dress S'.model.schemeLayout).salted ∧ headLength (S.indexScheme.dress S.guardLayout).salted = headLength (S'.indexScheme.dress S'.guardLayout).salted :=
    ⟨congrArg (fun n : ℕ × ℕ => 66 + (32 + 32 * n.1)) e, congrArg (fun n : ℕ × ℕ => 66 + (32 + 32 * n.2)) e⟩
  have swap (C : Cast HashCore.F128.p128 passes.rooms.Room) (i) : ((C.room i).rows, (C.room i).guard.rows) = (C.S.rows, C.S.guard.rows) := rfl
  have rows (i) := (congrArg (fun S : Guarded _ => (S.rows, S.guard.rows)) (Final.Rooms.Proof.room_eq passes.rooms i)).symm.trans (swap _ i)
  obtain ⟨x, y⟩ : headLength (pp.room 0).protocols.model = headLength (pp.room room).protocols.model ∧ headLength (pp.room 0).safeguardPart = headLength (pp.room room).safeguardPart := long _ _ ((rows 0).trans (rows room).symm)
  funext; simp only [CutAtHeads, x, y]
end Rooms
end KL.Keyed.Indexed
