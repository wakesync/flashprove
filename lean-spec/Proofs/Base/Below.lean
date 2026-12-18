-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Openings
import Proofs.Earlier.Renewals

/-! What holds of the services below those with bits, which answer with the openings of all slots. -/

noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {P : HolographicProtocol} (H : HonestProvers P)

def HonestProvers.OpeningsPass (oneCopy : Prop) (secrets : P.Secrets) (hash : Hash) (view : ServiceView P.interface) : Prop :=
  let commitments := (view.commitment, view.published.safeguardCommitment)
  ∀ (batch : ℕ) answer, (batch, (), answer) ∈ view.asks → ∀ p key proofString packages, view.batches[batch]? = some (p, (key, proofString), packages) →
    ∃ shared evidence, answer = some (shared, evidence) ∧
      let reading := (P.readOpenings commitments (p, key, shared) evidence).evaluate hash
      (∀ slot < P.maxBatchSize p, (reading slot).isSome) ∧
      (∀ request proofStrings, (request, proofStrings) ∈ packages → P.WellFormed (0 :: request.prompt) request.output →
        { proofStrings with slotString := [] } = shared ∧ ∃ score ∈ H.score secrets.1 request,
          reading (slotNumber proofStrings.slotString) = some (P.bits p secrets.1 secrets.2 (score :: request.prompt) request.output)) ∧
      (∀ slot < P.maxBatchSize p, ∃ e ∈ evidence[slot]?, e.take 4 = littleEndian 4 slot) ∧ shared.safeguardCommitment = commitments.2 ∧
      (oneCopy → shared = { view.published with batch := proofString })

def HonestProvers.ServesOpenings (secrets : P.Secrets) (hash : Hash) (view : ServiceView P.interface) : Prop := H.OpeningsPass True secrets hash view

/-- Without renewals, with the asks about served batches. -/
def ServiceView.askedBatches {I : Interface} (view : ServiceView I.withRenewals) : ServiceView I :=
  { view.withoutRenewals with asks := view.asks.filterMap fun (turn, asked) => (batchAt view.turns turn).map (·, asked) }

def HonestProvers.ServesTurns (bound : ChosenProofBound) (secrets : P.Secrets) (hash : Hash) (view : ServiceView P.interface.withRenewals) : Prop :=
  (∀ turn mode proofString packages, view.batches[turn]? = some (mode, proofString, packages) →
    if bound.Allows (view.turns.take turn) mode then (∃ found ∈ proofString, found.isLeft = mode.isSome) ∧ (mode.isSome → ∀ own ∈ packages, own.2.isSome)
    else proofString = none) ∧
  (∀ turn p proofString packages, view.batches[turn]? = some (some p, some (.inl proofString), packages) →
    let published := ((view.batches.take turn).filterMap fun shown => shown.2.1.bind (·.getRight?)).getLast?.getD view.published
    let shared : ProofStrings := { published with batch := proofString.2.drop (96 * P.maxBatchSize p) }
    (∀ answer, (turn, (), some answer) ∈ view.asks → answer.1 = shared) ∧
    ∀ request proofStrings, (request, some proofStrings) ∈ packages → P.WellFormed (0 :: request.prompt) request.output →
      proofStrings = { shared with slotString := proofStrings.slotString }) ∧
  H.ServesClients secrets hash view.withoutRenewals ∧ H.OpeningsPass False secrets hash view.askedBatches

end Statements
