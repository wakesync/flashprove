-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.Goals.MasterService
import Proofs.MasterSound.Matrices

open Statements Proofs.Setup

theorem Proved.masterMatricesExist : delta% Statements.Goal.masterMatricesExist := by
  intro files plans E J
  obtain ⟨serves, some⟩ := KL.Bond.some_root E.passes.1
  have z : Sizes J := sizes_of_passes (KL.Bond.Root.settled (KL.Final.Proof.owed (files.rooms.setup 0)) E.sameWeights.accepted
    (files.rooms.setup 0).meaning.Format fun _ => True).1.1
  refine ⟨fun weights => ?_, fun w matrix (eq : KL.Bond.Equal (p := HashCore.F128.p128) E.sameWeights.contents.pairs _ _) => ?_, serves.trans_eq (Counts.serves_eq _ _).symm, fun i k => ?_⟩
  · obtain ⟨y, clipped, equal⟩ := some (arrayOf weights.1)
    refine ⟨matrixOf _ _ y, ?_⟩
    erw [(arrayOf_matrixOf (Nat.zero_lt_of_lt z.spare) (Nat.sub_pos_of_lt z.guardTail) y).trans clipped]
    exact equal
  · obtain ⟨t, all, word⟩ := of_decide_eq_true (Proofs.MasterSound.fits E.sameWeights)
    exact Proofs.MasterSound.agrees_of_weighs (.some E.sameWeights) ⟨t, fun d => KL.Bond.carries_ok (p := HashCore.F128.p128) eq (KL.Bond.each all rfl d),
      fun n => congrArg ZMod.val (KL.Bond.terms_ok (p := HashCore.F128.p128) eq (word.resolve_left n) KL.ok_zero)⟩
  · have : E.sameWeights.contents.beside (files.contents i).schedules false E.text := k
    have far := of_decide_eq_true (of_decide_eq_true this).2.1.2
    exact far
