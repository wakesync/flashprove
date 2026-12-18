-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceKitsMore.lean: under keys for batches and one-time files: the rule over kits, told names, the shapes of a class across kits, and statement 3 for a judge by name. -/
import KL.FinalOnceWhole
import KL.FinalOnceJudge
import KL.FinalOnceNamed
import KL.FinalKeyedRule
import KL.FinalJointSealed
import KL.FinalShapesKits
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.ByName KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
/-- **The test of the verifier under keys**: a room's texts have the ending of the named kit, which the spec fixes (KL/FinalVariant). -/
theorem Beside.onceVerifierAs_testsTheEnding {J : Beside} (one : Sets.OneFrame J.sets) (meant) {X : Type} (ask : X → ClientRequest) (proof : Sets.KeyedProof J.sets) {pin texts statement tokens}
    (read : ((J.sets proof.1).setup proof.2.1.1.1).Read pin texts statement tokens) (commitment x) : Beside.onceVerifierAs meant ask commitment x proof =
      (if Entry.farIn texts = ((J.sets (meant (ask x).nonce)).setup 0).ending then Sets.onceVerify J.sets commitment (ask x).prompt (ask x).output proof else pure false).asExperimentStep.toCommitAndProve := by
  simp only [Beside.onceVerifierAs, Sets.same_iff one, ending_onTexts read, Rooms.oneEnding _ proof.2.1.1.1 0]
end KL.Final
