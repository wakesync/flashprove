-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Protocol
import Proofs.Earlier.Service
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **A format without its condition.** Without its condition, a format takes all matrices as secrets. -/
abbrev CommitmentFormat.loose (S : CommitmentFormat) : CommitmentFormat :=
  { S with IsSecret _ := True }

/-! **Keeping a secret.** A matrix is kept if it satisfies the condition. -/
def CommitmentFormat.secretIn (S : CommitmentFormat)
    (matrix : Option S.loose.Secret) : Option S.Secret :=
  matrix.bind fun M =>
    if h : S.IsSecret M.1 then some ⟨M.1, h⟩ else none

/-! **Extractors for all formats.** An _extractor for all formats_ is given a format, the digest of a commitment and a query log, and returns a secret or nothing. It is given nothing else on batches. -/
abbrev FormatExtractor : Type :=
  ∀ S : CommitmentFormat, Commitment → Trace → Option S.Secret

/-! **Extracting a secret.** It _extracts a secret_ by running on the format without its condition (`CommitmentFormat.loose`), and keeping the matrix if it satisfies the condition. -/
def FormatExtractor.secret (ℰ : FormatExtractor) (S : CommitmentFormat)
    (C : Commitment) (Q : Trace) : Option S.Secret :=
  S.secretIn (ℰ S.loose C Q)

end Statements
