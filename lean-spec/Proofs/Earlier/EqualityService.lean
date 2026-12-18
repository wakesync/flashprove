-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.MasterService
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The service of equality proofs.** Let an equality prover description (`SameWeightsProverDescription`), tables (`Tables`), weights, a master matrix, arrays $\sigma$ (`Arrays`) and arrays $\sigma'$ for each random string be given. The _service of equality proofs_ (`Service`) holds the two matrices of the joint verifier description (`SameWeightsVerifierDescription.joint`), which are the weights and the master matrix.
Each matrix has the committer of its commit program in the joint prover description (`CommitmentFormat.committer`, `SameWeightsProverDescription.joint`). The weights have their one-time tables. Those of the master matrix are $\sigma$ with the matrix as array $5$.
The service draws a tape for each matrix and a table of salts, releases both matrices as the honest provers do (`HonestProvers.commitOutputs`), and publishes the proof strings.
The string of each batch is an equality proof on these releases, with the arrays $\sigma'$ (`SameWeightsProverDescription.prove`). Clients and asks get nothing. -/
def SameWeightsProverDescription.service
    {verifierDescription : ParsedVerifierDescription}
    {proverDescription : KL.Klv.Scrolls}
    (E : SameWeightsProverDescription verifierDescription
      proverDescription)
    (T : Tables verifierDescription)
    (weights : verifierDescription.iop.Weights)
    (matrix : E.sameWeights.reference.Secret) (σ : Arrays Scalar)
    (σ' : List Bytes → Arrays Scalar) :
    Service ⟨Unit, ProofStrings, EqualityProof, Unit, Unit, Unit⟩ :=
  let J := E.sameWeights.joint
  let S second := formatOf J.schedules second fun _ => True
  let M (second : Bool) :=
    if second then arrayOf matrix else arrayOf weights.1
  let program second :=
    oneTimeProgramOf J E.joint second false
      (verifierDescription.IsWeights, ⊤)
  let committer second := (S second).committer false (program second)
    (fun _ => M second) fun string => if second
      then Function.update σ 5 (M true)
      else T.oneTime false
        ((verifierDescription.format false).arrays string) (M false)
  { State := Bool → CommitOutput × RandomTape
    start := do
      let sample second :=
        RandomTape.sample (program second).lines (program second).cells
      let ρ ← sample false
      let ρ' ← sample true
      let salts ← drawSalts 32
      let (first, second) ← withWorkFallback do
        let string ← E.sameWeights.iop.drawString
        let release second ρ salts := (S second).encoding.commitOutput second
          false string ⟨fun r c => M second [c, r], trivial⟩
          (committer second ρ) salts salts
        pure (← release false ρ salts,
          ← release true ρ' fun index => salts (4 + index.1, index.2))
      pure (first.commitment, publishedStrings none (first, second),
        fun | false => (first, ρ) | true => (second, ρ'))
    batch kept _ _ := do
      let proof ← E.prove weights (arrayOf matrix) σ'
        (kept false) (kept true)
      pure (proof, fun _ => (), kept)
    ask kept _ _ := pure (none, kept) }

end Statements
