-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Front/WithBitChecksFacts.lean: one auxiliary lemma, event_map.
-/
import VerifiableInference.AtEveryRequest

set_option autoImplicit false

open VerifiableInference
open VerifiableInference.AtEveryRequest (Request Outcome)
open scoped ENNReal

noncomputable section
namespace HashCore

theorem event_map {α β : Type} (p : PMF α) (φ : α → β) (E : Set β) :
    eventProbability (p.map φ) E = eventProbability p (φ ⁻¹' E) :=
  PMF.toOuterMeasure_map_apply _ _ _

end HashCore
