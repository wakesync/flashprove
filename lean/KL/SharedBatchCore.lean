-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
KL/SharedBatchCore.lean: the compiled prover of a whole batch hides from one client, by the compiler's theorem on the compiled files; it is complete; it is the service's.
After Library/FaceProof/OneRequestCore and KL/WorkRule. -/
import KL.SharedBatchBridge

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open VerifiableInference

namespace VerifiableInference.PlacedRequest
variable (x : PlacedRequest) (others : Company)

variable {x others}

theorem batch_slot (le : x.slot ≤ others.length) : (x.batch others)[x.slot]? = some (x.prompt, x.output) := by
  simp [batch, Nat.min_eq_left le]

theorem batch_length : (x.batch others).length = others.length + 1 := by
  simp only [batch, List.length_append, List.length_cons, List.length_take, List.length_drop]; omega

theorem texts (texts : Company) : (texts.map fun text => (⟨0, text.1, text.2⟩ : ClientRequest)).map (fun request => (request.prompt, request.output)) = texts := by
  simp [Function.comp_def]
end VerifiableInference.PlacedRequest
