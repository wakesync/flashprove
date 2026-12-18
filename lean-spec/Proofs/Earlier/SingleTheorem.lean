-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.CommitAndProve
import Statements.ErrorFormula
import Proofs.Earlier.FinalStatements
import Proofs.Earlier.LongExactRequests
import Proofs.Earlier.ManyProofs
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The relation of a protocol.** Let a public test say which requests a batch layout _takes_. In the _relation_ (`RelationOnWeights`) of a protocol (`HolographicProtocol`), an index consists of weights and a safeguard, and an instance of a batch layout and a request. It holds exactly if the batch layout takes the request and this holds there (`HolographicProtocol.Holds`). There is only one witness, which is unrelated to the witnesses for a prover description, and one value of the public parameters. -/
def HolographicProtocol.relation (P : HolographicProtocol)
    (Takes : P.BatchLayout → ProofRequest → Prop) :
    RelationOnWeights where
  Index := P.Secrets
  Instance := P.BatchLayout × ProofRequest
  Witness := Unit
  PublicParameters := Unit
  Holds := fun (w, g) (p, r) _ => Takes p r ∧ P.Holds p w g r
  publicParameters _ := ()

/-! **The compiled protocol as an argument.** Let honest provers $H_s$ (`HonestProvers`) of a protocol $\Pi$ be given for all secrets $s$. They give the following argument (`IndexedArgument`) for the relation of $\Pi$.

At $s$, the committer samples a tape and salts. The verifier key consists of both commitments (`HolographicProtocol.commit`, `HolographicProtocol.commitSafeguard`), with salts as in `HonestProvers.commitOutputs`. The prover key consists of $s$, the tape and the salts.
$H_s$ proves the request alone at the batch layout (`HonestProvers.proveAlone`).
The verifier runs the test and all checks at this batch layout (`HolographicProtocol.checkAll`). No program runs the test. -/
def HolographicProtocol.argument (P : HolographicProtocol) (Takes)
    (H : P.Secrets → HonestProvers P) :
    IndexedArgument (P.relation Takes) (Commitment × Commitment)
      ((IndexKey × ProofStrings) × Bytes) where
  ProverKey := Σ s, (H s).Tape × Salts
  commit s := do
    let ρ ← (H s).sampleTape
    let salts ← drawSalts 32
    let (first, second) := (H s).committers s ρ none
    let C ← (P.commit s.1 (first.randomness, salts)).toRandomized
    let C' ← (P.commitSafeguard s.2 (second.randomness,
      fun (group, index) => salts (4 + group, index))).toRandomized
    pure ((C, C'), ⟨s, ρ, salts⟩)
  prove := fun ⟨s, ρ⟩ (p, r) _ => (H s).proveAlone s ρ p r
  verify := fun (C, C') (p, r) (π, opening) =>
    (decides (α := Unit) do
      guard (Takes p r)
      P.checkAll C C' r (p, π) opening).toRandomized

/-! **Provers for single requests.** Let a verifier description (`ParsedVerifierDescription`), a prover description (`ParsedProverDescription`), marks for partial length variants, and secrets be given. The _provers for single requests_ are the honest provers of the following two kinds.

The provers (`ProverSetup.provers`) of prover setups for these secrets (`ProverSetup`) with this prover description.
The provers of tables (`Tables.provers`) that are witnesses (`Tables.AreWitnesses`) for these secrets and the batches that fit, under some partial prover description (`PartialProverDescription`) with this prover description and these marks. -/
def ParsedVerifierDescription.singleProvers
    (verifierDescription : ParsedVerifierDescription)
    (proverDescription : ParsedProverDescription verifierDescription)
    (isPartial : Fin (verifierDescription.last + 1) → Bool)
    (secrets : verifierDescription.iop.Secrets) :
    Set (HonestProvers verifierDescription.iop) :=
  {H | ∃ proverSetup : ProverSetup verifierDescription {secrets},
    proverSetup.description = proverDescription ∧
    H = proverSetup.provers} ∪
  {H | ∃ (D : PartialProverDescription verifierDescription)
      (T : Tables verifierDescription) (alone scoresToTry : _),
    D.contents = proverDescription ∧ D.isPartial = isPartial ∧
    T.AreWitnesses proverDescription secrets (D.Fits secrets) ∧
    H = T.provers proverDescription alone scoresToTry}

end Statements
