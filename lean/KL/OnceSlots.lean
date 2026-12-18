-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSlots.lean: KL/KeyedSlotHide and KeyedSlotHand at prescribed hash values, for services behind a first step. -/
import KL.KeyedSlotHand
import KL.KeyedSlotSound
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Function
theorem near_mapAt {α β : Type} (f : α → β) {values a b ε} (near : statisticalDistance (ProbWithValues values a) (eventProbability b) ≤ ε) : statisticalDistance (ProbWithValues values (f <$> a)) (eventProbability (b.map f)) ≤ ε := by
  simp only [statisticalDistance, ProbWithValues, Extending.run_map, eventProbability, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (f ⁻¹' event) le_rfl).trans near
end FlashProve.Compiler.OwnSlot
