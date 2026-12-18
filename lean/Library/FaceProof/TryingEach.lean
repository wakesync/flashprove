-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/TryingEach.lean: the evaluation of checkEach, for a party that checks one proof at several variants of the prompt.
-/
import Face.TryingEach
import FaceProof.NamedLast
import FaceProof.ScoreSoundKit

set_option autoImplicit false
noncomputable section
open VerifiableInference MeasureTheory ManyProofsKit
open scoped ENNReal Classical

namespace FlashProve.Proof.TryingEach
open FlashProve.Proof.NamedLast

theorem evaluate_checkEach (check : List Token → DeterministicOracleAlgorithm Bool) (h : Hash) :
    ∀ l : List (List Token), (checkEach check l).evaluate h = l.map fun p => (p, (check p).evaluate h)
  | [] => rfl
  | p :: rest => by
    simp only [checkEach, NamedLast.evaluate_bind, evaluate_checkEach check h rest]
    rfl

end FlashProve.Proof.TryingEach
