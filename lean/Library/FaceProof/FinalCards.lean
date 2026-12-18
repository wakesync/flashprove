-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FinalCards.lean: two small lemmas on services.
-/
import Face.CompilerService
import VerifiableInference.LabelledZeroKnowledgeTools
import FaceProof.CountGaps
import FaceProof.OnRequest
import FaceProof.HashEq
import Face.Published

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace FlashProve.Final.Proof

theorem bind_done {α : Type} : ∀ a : RandomizedOracleAlgorithm α, a.bind .done = a
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => bind_done (k d))
  | .sample n k => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun d => bind_done (k d))

theorem showing_id {I : Interface} (service : Service I) : service.showing id = service :=
  congrArg (fun s => ({ service with start := s } : Service I)) (bind_done service.start)

end FlashProve.Final.Proof
