-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Identifiers
import Proofs.Earlier.Catalogs
import Proofs.Earlier.DrawnKinds
import Proofs.Earlier.FinalStatements
import Proofs.Earlier.RenewalTheorems
import Proofs.Earlier.SmallDescriptions
import Proofs.Earlier.SoundWithBits
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Verifier descriptions with the same commit-key label.** Two verifier descriptions have _the same commit-key label_ for the weights if their commit-key labels for the weights are equal, and among the written forms of their length variants for both secrets (`writtenForm`), different ones have different hashes (`writtenHash`). -/
def ParsedVerifierDescription.SameLabel
    (verifierDescription verifierDescription' : ParsedVerifierDescription) :
    Prop :=
  let strings (verifierDescription : ParsedVerifierDescription) : Set Bytes :=
    {writtenForm (verifierDescription.contents i) ofSafeguard |
      (i) (ofSafeguard)}
  verifierDescription.iop.weights.label =
      verifierDescription'.iop.weights.label ∧
    (strings verifierDescription ∪ strings verifierDescription').InjOn
      writtenHash

/-! **The parts of a printed class definition.** From a printed class definition, programs of the implementation compute two further class definitions, the _model's part_ and the _safeguard part_ (`labelsNameModelSpec`). Both are empty if the printed class definition doesn't parse. -/
def modelSpecPart (ofSafeguard : Bool) (spec : String) : String :=
  if ofSafeguard then KL.Says.Judging.part spec else KL.Dsl.modelText spec

end Statements
