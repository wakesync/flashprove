-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/AdaptiveVerdicts.lean: a lemma for verdicts of many answers under one pair of commitments when the provider sees every decision and every reading (Face/AdaptiveVerdicts), behind the text check.
Behind the FULL check nothing is shown in this file: what the full check decides is no function of what the text check decides, so the step for a list sent at once (a full yes is a text yes) does not carry a provider that sees decisions.
-/
import FaceProof.ScoredVerdicts
import FaceProof.FinalCards
import Face.Seed
import FaceProof.TryingEach
import Face.AdaptiveEach
import FaceProof.CompilerQueries2
import FaceProof.AdaptiveVerdictsGame
set_option maxHeartbeats 2000000
noncomputable section
set_option autoImplicit false
open VerifiableInference
open scoped ENNReal Classical

namespace VerifiableInference
variable {Announced W G : Type} (bitCheck : BitCheck Announced) (variants : List Token → List (List Token))

theorem evaluate_answer (h : Hash) (cc : Commitment × Announced) (x : List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence) :
    (bitCheck.answer variants cc x).evaluate h = ((variants x.1).map fun p => (p, (bitCheck.check cc p x.2.1 x.2.2.1).evaluate h),
      (bitCheck.read cc (bitCheck.shared x.2.2.1) x.2.2.2).evaluate h) := by
  simp only [BitCheck.answer, FlashProve.Proof.NamedLast.evaluate_bind, FlashProve.Proof.TryingEach.evaluate_checkEach]
  rfl

end VerifiableInference
