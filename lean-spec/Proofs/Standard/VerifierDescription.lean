-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.VerifierDescription
import Proofs.Standard.Basic

/-! Written-out forms of definitions. -/
noncomputable section
open scoped Classical
namespace Statements

def ParsedVerifierDescription.readPlacement_old {models}
    (verifierDescription : ParsedVerifierDescription models)
    (placement : Fin (verifierDescription.last + 1) × Bytes) :
    Option verifierDescription.iop.BatchLayout :=
  let (i, bytes) := placement
  if h : ∃ p : (verifierDescription.parameters i).BatchLayout,
    verifierDescription.sharedSlots i → BatchLayout.bytes p = bytes
  then some ⟨i, h.choose⟩ else none

theorem ParsedVerifierDescription.readPlacement_eq_old : @ParsedVerifierDescription.readBatchLayout = @ParsedVerifierDescription.readPlacement_old := by
  unfold ParsedVerifierDescription.readBatchLayout ParsedVerifierDescription.readPlacement_old; funext _ _ ⟨_, _⟩; dsimp only [chosen]; split <;> rfl

end Statements
