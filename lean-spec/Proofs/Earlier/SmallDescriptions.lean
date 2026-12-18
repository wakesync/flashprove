-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Statements.Code.QueryCounts
import Proofs.Earlier.Corruptions
import Proofs.Earlier.Renewals
import Proofs.Earlier.VerifierDescription
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Small verifier descriptions.** A verifier description (`ParsedVerifierDescription`) is _small_ if it has one length variant, whose query bound (`queryBound`) is $2^{48}$. -/
def ParsedVerifierDescription.Small {models}
    (verifierDescription : ParsedVerifierDescription models) :
    Prop :=
  verifierDescription.last = 0 ∧
    queryBound (verifierDescription.contents 0).schedules = 2 ^ 48

/-! **The zero-knowledge error of a given verifier description.** The _zero-knowledge error of the verifier description_ is $2^{-147}$ if the verifier description is small (`ParsedVerifierDescription.Small`), and otherwise $2^{-146}$. -/
def ParsedVerifierDescription.zeroKnowledgeError {models}
    (verifierDescription : ParsedVerifierDescription models) : ℝ≥0∞ :=
  if verifierDescription.Small then 1 / 2 ^ 147 else 1 / 2 ^ 146

/-! **The error with renewals of a given verifier description.** For up to $t$ turns, the _error with renewals of the verifier description_ is the error with renewals (`renewalError`) for $b = 2^{48}$ if the verifier description is small (`ParsedVerifierDescription.Small`), and otherwise for $b = 2^{51}$. -/
def ParsedVerifierDescription.renewalError {models}
    (verifierDescription : ParsedVerifierDescription models) (t : ℕ) :
    ℝ≥0∞ :=
  Statements.renewalError t
    (if verifierDescription.Small then 2 ^ 48 else 2 ^ 51)

end Statements
