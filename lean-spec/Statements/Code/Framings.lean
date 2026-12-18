-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Statements.Code.QueryCounts
import Statements.Framings
import KL.FreeSigns
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The protocol with given domain separators.** The protocol of a verifier description (`ParsedVerifierDescription.iop`) _with given domain separators_ has these strings in place of the commit-key label and the proof label of each encoding (`HolographicProtocol.withSeparators`), of each length variant's batch label and index label, and of the index labels of the encodings, if strings for them are given. The third string of a length variant matters only to the check of hashes (`checkHashes`). -/
def ParsedVerifierDescription.iopWith {models}
    (verifierDescription : ParsedVerifierDescription models)
    (x : DomainSeparators) : HolographicProtocol :=
  let P := verifierDescription.iop
  P.withSeparators x.label x.label' x.proofLabel x.proofLabel'
    (x.batchLabel ·.1) x.indexLabel x.commitIndexLabels

/-! **Indices with distinct index labels.** The indices of a protocol are _apart_ if those of its two encodings (`Encoding`) have index labels that differ from each other and from those of the indices of batch layouts. -/
def HolographicProtocol.IndicesApart (P : HolographicProtocol) : Prop :=
  (∀ I ∈ P.weights.index, ∀ J ∈ P.safeguard.index, I.label ≠ J.label) ∧
  ∀ J ∈ P.indices, (∀ I ∈ P.weights.index, I.label ≠ J.label) ∧
    ∀ I ∈ P.safeguard.index, I.label ≠ J.label

/-! **Honest provers under any domain separators.** Honest provers (`HonestProvers`) of the protocol of a verifier description are, unchanged, honest provers of the protocol with any domain separators (`ParsedVerifierDescription.iopWith`). -/
def HonestProvers.labelled {models}
    {verifierDescription : ParsedVerifierDescription models}
    (H : HonestProvers verifierDescription.iop) (x : DomainSeparators) :
    HonestProvers (verifierDescription.iopWith x) :=
  { H with
    modelCommitter w ρ ρ' := { H.modelCommitter w ρ ρ' with }
    safeguardCommitter secrets ρ ρ' :=
      { H.safeguardCommitter secrets ρ ρ' with } }

end Statements
