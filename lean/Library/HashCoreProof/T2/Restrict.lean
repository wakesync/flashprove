-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/T2/Restrict.lean: associativity of bind (bind_assoc').
-/
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants
import HashCoreProof.Sh.Law
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
namespace VerifiableInference
namespace RandomizedOracleAlgorithm

theorem bind_assoc' {α β γ : Type} (X : RandomizedOracleAlgorithm α) (k : α → RandomizedOracleAlgorithm β)
    (m : β → RandomizedOracleAlgorithm γ) : (X.bind k).bind m = X.bind fun a => (k a).bind m := by
  induction X with
  | done a => rfl
  | query i next ih => simp only [bind, ih]
  | sample b next ih => simp only [bind, ih]

end RandomizedOracleAlgorithm

end VerifiableInference
