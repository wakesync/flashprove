-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Sites
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **What is public of co-committed services.** A _public part_ has a number of co-committed services and a number of commitments. For each co-committed service it has a verifier description, the prover description of each length variant, a proof bound, and which commitment the co-committed service names for each secret. -/
structure PublicCoServices where
  (count commitments : ℕ)
  verifierDescription : Fin count → ParsedVerifierDescription
  proverDescription : ∀ i, ParsedProverDescription (verifierDescription i)
  bound : Fin count → ChosenProofBound
  commitmentOf : Fin count → Bool → Fin commitments

/-! **The public part of co-committed services.** Co-committed services (`CoServices`) have a public part. It leaves out the tables and the batch layouts for single requests, and doesn't say which length variants are partial or which batches fit. -/
abbrev CoServices.publicPart (J : CoServices) : PublicCoServices :=
  ⟨J.count, J.commitments, fun i => (J.member i).verifierDescription,
    fun i => (J.member i).proverDescription.contents,
    fun i => (J.member i).bound,
    J.commitmentOf⟩

/-! **Public parts with quiet secrets.** A public part _has quiet secrets_ if some co-committed services with this public part have quiet secrets (`CoServices.Secrets.Quiet`). -/
def PublicCoServices.HasQuietSecrets (K : PublicCoServices) : Prop :=
  ∃ (J : CoServices) (secrets : J.Secrets), J.publicPart = K ∧ secrets.Quiet

end Statements
