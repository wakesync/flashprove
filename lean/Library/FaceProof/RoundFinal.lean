-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundFinal.lean: binding of the commitment (commitBinds).
-/
import FaceProof.CompilerQueries2
import FaceProof.RoundVerdict

noncomputable section
set_option autoImplicit false
noncomputable section
open VerifiableInference

namespace FlashProve.Final.Proof
open FlashProve.Compiler

theorem commitBinds {Name Secret : Type} {part : Committed Name Secret} {extract : Oracle → Option Secret} {pieces : List Bytes}
    {queries : ℕ} (opens : part.Opens extract)
    (few : ∀ secret randomness, (part.commit pieces secret randomness).asExperimentStep.QueryBound queries) :
    Binds (part.commit pieces) (part.extractor extract) fun q => collisionError (q + queries) := fun sample =>
  Compiler.Proof.commit_binds (system := ⟨Secret, Unit, fun _ => (), part.Randomness, Unit, fun _ _ => none, sample,
    part.commit pieces, fun _ _ _ _ => .done (), fun _ _ _ _ => .done false⟩) (part := part) (pieces := pieces) (extract := extract)
    (fun t => t) (fun _ _ => rfl) opens few

end FlashProve.Final.Proof
