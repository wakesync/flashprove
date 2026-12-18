-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveMatrixCodes
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.commitProofsRejectNonSecrets : Prop :=
    let K := flashProveChecker
    let T : Translator K := flashProveTranslator
    let code (pp : SeparatedParameters K T) :=
      matrixCode pp.description (ofSafeguard := false)
    let code' (pp : SeparatedParameters K T) :=
      matrixCode pp.description (ofSafeguard := true)
    ∃ E E', BindsAndIsSound T E E' ∧
      (∀ pp string,
        (∀ w ρ, ∃ M, (code pp).tensors M = pp.translated.weights w ∧
          pp.iop.weights.EncodesAs (code pp) string w ρ M) ∧
        ∀ g ρ, ∃ M, (code' pp).tensors M = pp.translated.safeguard g ∧
          pp.iop.safeguard.EncodesAs (code' pp) string g ρ M) ∧
      let ε n := 2 * adaptiveSoundnessError n
      RarelyFooled (SeparatedParameters.checkedKeys (T := T)) ε
        (fun pp _ C => pp.iop.weights.passesOn (code pp) (ofSafeguard := false)
          pp.iop.drawString C)
        (fun pp C Q (_, M, _) => ¬ ((code pp).tensors M ∈ E C Q ∧
          ∃ w ρ, (code pp).tensors M = pp.translated.weights w ∧
            ∀ string, pp.iop.weights.EncodesAs (code pp) string w ρ M)) ∧
      RarelyFooled (SeparatedParameters.checkedKeys (T := T)) ε
        (fun pp _ C' => pp.iop.safeguard.passesOn (code' pp)
          (ofSafeguard := true)
          pp.iop.drawString C')
        fun pp C' Q (_, M, _) =>
          ¬ ((code' pp).tensors M ∈ E' C' Q ∧
          ∃ g ρ, (code' pp).tensors M = pp.translated.safeguard g ∧
            ∀ string,
              pp.iop.safeguard.EncodesAs (code' pp) string g ρ M)

end Statements
