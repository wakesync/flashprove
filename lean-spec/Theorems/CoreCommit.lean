-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Extra.CommitProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Commit proofs rarely pass on matrices that encode no secret.** All parameters are for FlashProve's validity checker and translator. Each verifier description has a code for matrices for the weights, and one for the safeguard (`MatrixCode`, `matrixCode`). There are two tensor extractors with which FlashProve binds and is sound on tensors (`BindsAndIsSound`), such that the following holds.
Take separated parameters (`SeparatedParameters`) and a random string of the protocol (`HolographicProtocol.drawString`). Under its code, each secret of the IOP with any randomness is encoded as some matrix (`Encoding.EncodesAs`) that has the tensors of the secret.
For either secret, a check on a digest is rarely fooled (`RarelyFooled`) with the indexer of the checked keys (`SeparatedParameters.checkedKeys`), with twice the soundness error (`adaptiveSoundnessError`), as follows.

- A candidate forgery consists of a commit key, a commit string (a commit proof with its header, `Encoding.split`), a matrix $M$ and salts.
- The check is that the commit string passes on $M$ (`Encoding.passesOn`), under the code for this secret.
- The candidate forgery is wrong unless the tensors of $M$ are those extracted from the digest, and some secret with these tensors, with one choice of the randomness, is encoded as $M$ at all random strings. -/
theorem commitProofsRejectNonSecrets :
    let K := validityChecker.core
    let T : Translator K := translator.core
    let code (pp : SeparatedParameters K T) :=
      translator.matrixCode pp.description (ofSafeguard := false)
    let code' (pp : SeparatedParameters K T) :=
      translator.matrixCode pp.description (ofSafeguard := true)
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
              pp.iop.safeguard.EncodesAs (code' pp) string g ρ M) := by
  with_reducible_and_instances exact @Proved.commitProofsRejectNonSecrets

end Statements
