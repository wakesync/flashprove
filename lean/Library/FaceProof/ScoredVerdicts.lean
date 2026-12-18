-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ScoredVerdicts.lean: the evaluation of anyAccepts.
-/
import Plain.K.CReal
import FaceProof.WorkEnd
import FaceProof.SimulatorUncached_0
import Face.SimulatorFacts
import VerifiableInference.LabelledZeroKnowledgeTools
import Face.Trying

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace VerifiableInference
open ManyProofsKit

theorem evaluate_anyAccepts (hash : Hash) :
    ∀ checks : List (DeterministicOracleAlgorithm Bool), (anyAccepts checks).evaluate hash = checks.any (·.evaluate hash)
  | [] => rfl
  | check :: rest => by
    have bind : ∀ (d : DeterministicOracleAlgorithm Bool) (f : Bool → DeterministicOracleAlgorithm Bool),
        (d.bind f).evaluate hash = (f (d.evaluate hash)).evaluate hash := by
      intro d f
      induction d with
      | done a => rfl
      | query i k ih => exact ih _
    rw [anyAccepts, bind, List.any_cons]
    cases check.evaluate hash
    · rw [if_neg Bool.false_ne_true, Bool.false_or]; exact evaluate_anyAccepts hash rest
    · rfl

end VerifiableInference
