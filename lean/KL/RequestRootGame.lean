-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestRootGame.lean: the games on requests under a root for the weights. A commitment to the weights is named later, with a twin that ties it to the root. Definitions. -/
import KL.RequestGame
import KL.RootGame
import KL.RootTurns
noncomputable section
namespace KL.OnRequest
open KL.Bond FlashProve VerifiableInference
open KL.Final (ToldFirst twinsPassed)
open scoped ENNReal
variable {Announced Files Published Key Rows Weights Safeguard : Type} {sites : ℕ}

/-- Each accepted request holds for these weights, which are those of the rows, and this safeguard. -/
def AllHoldOfRows (Of : Rows → Weights → Prop) (Holds : Key → Weights → Safeguard → Request → Prop) (rows : Option Rows) (weights : Option Weights) (safeguard : Option Safeguard) (accepted : Key → Request → Prop) : Prop :=
  ∀ key request, accepted key request → ∃ x ∈ rows, ∃ w ∈ weights, Of x w ∧ ∃ s ∈ safeguard, Holds key w s request

namespace Verifier
/-- **Verify under a root.** The root is told in place of the commitment to the weights. A proof names that commitment and brings the twin. -/
def underRoot (V : Verifier Announced) (twinTest : Commitment → Commitment → Files → Test) : Verifier Announced :=
  ⟨V.Key, (Commitment × Files) × V.Proof, (V.key ·.2), fun told request proof => do pure ((← twinTest told.1 proof.1.1 proof.1.2) && (← V.verify (proof.1.1, told.2) request proof.2))⟩
/-- A proof names its site, and is checked under this site's two commitments. -/
@[reducible] def atSites (V : Fin sites → Verifier) : Verifier (Fin sites → Ids) :=
  ⟨Σ site, (V site).Key, Σ site, (V site).Proof, fun proof => ⟨proof.1, (V _).key proof.2⟩, fun told request proof => (V _).verify (told.2 proof.1) request proof.2⟩

/-- **Many proofs after one twin.** Root and safeguard are told. Later the commitment to the weights is named, with its twin. Then many proofs follow.
But for the error, if the twin passes, what was told, the queries up to the telling and the accepted requests are good together. -/
def AlwaysAfterTwin (V : Verifier) (twinTest : Commitment → Commitment → Files → Test) (variants : List Token → List (List Token))
    (Good : Ids → QueryLog → (accepted : V.Key → Request → Prop) → Prop) (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tellerQueries plannerQueries providerQueries proofs : ℕ) (State State' : Type) (teller : Alg (Ids × State)) (planner : State → Alg ((Commitment × Files) × State')) (provider : State' → V.Provider),
    teller.QueryBound tellerQueries → (∀ state, (planner state).QueryBound plannerQueries) → (∀ state, (provider state).Bound providerQueries proofs) →
      Prob (do
          let ((told, state), queryLog) ← teller.withQueryLog
          let ((own, files), state') ← planner state
          let passes ← (twinTest told.1 own files).asExperimentStep
          let log : V.Log ← (provider state').interact (V.answer variants (own, told.2))
          pure (passes = true ∧ ¬Good told queryLog log.Accepts)) {won | won} ≤ ε (tellerQueries + plannerQueries + providerQueries) proofs

variable (V : Fin sites → Verifier) (twinTest : Fin sites → Commitment → Commitment → Files → Test) (variants : List Token → List (List Token))
/-- **Sites under a root.** Root and safeguards are told, and something is published that passes a test. Later each site's commitment to the weights is named, with its twin. Then many proofs follow, at any sites.
A request counts if it is accepted at a site whose twin passes. -/
def AlwaysUnderOpenRoot (opens : Commitment → Published → Test) (Good : Published → ToldFirst sites → QueryLog → (accepted : (atSites V).Key → Request → Prop) → Prop) (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tellerQueries plannerQueries providerQueries proofs : ℕ) (State State' : Type) (teller : Alg ((ToldFirst sites × Published) × State)) (planner : State → Alg ((Fin sites → Commitment × Files) × State'))
    (provider : State' → (atSites V).Provider), teller.QueryBound tellerQueries → (∀ state, (planner state).QueryBound plannerQueries) → (∀ state, (provider state).Bound providerQueries proofs) →
      Prob (do
          let (((told, published), state), queryLog) ← teller.withQueryLog
          let (named, state') ← planner state
          let opened ← (opens told.1 published).asExperimentStep
          let passed ← (twinsPassed twinTest told.1 named).asExperimentStep
          let log : (atSites V).Log ← (provider state').interact ((atSites V).answer variants (told.1, fun site => ((named site).1, told.2 site)))
          pure (opened = true ∧ ¬Good published told queryLog fun key request => (key.1, true) ∈ passed ∧ log.Accepts key request)) {won | won}
        ≤ ε (tellerQueries + plannerQueries + providerQueries) proofs
/-- The same where nothing is published. -/
def AlwaysUnderRoot (Good : ToldFirst sites → QueryLog → (accepted : (atSites V).Key → Request → Prop) → Prop) (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  AlwaysUnderOpenRoot V twinTest variants (fun _ (_ : Unit) => .done true) (fun _ => Good) ε

/-- A site and a commitment to the weights, with a request and its proof or with a twin. -/
abbrev Turn (Files : Type) : Type := (Σ site, Commitment × Request × (V site).Proof) ⊕ Fin sites × Commitment × Files
/-- Under this commitment a twin has passed and the request was accepted, in any order. -/
def AcceptedInTurns (turns : List (Turn V Files × (List (List Token × Bool) ⊕ Bool))) (site : Fin sites) (own : Commitment) (key : (V site).Key) (request : Request) : Prop :=
  (∃ files, (.inr (site, own, files), .inr true) ∈ turns) ∧
  ∃ prompt proof each, (.inl ⟨site, own, { request with prompt }, proof⟩, .inl each) ∈ turns ∧ (request.prompt, true) ∈ each ∧ (V site).key proof = key
/-- **Twins at any time.** Root and safeguards are told. Then the provider names sites and commitments with twins and with proofs, in any order and number, and sees every decision. Twins count as checks. -/
def AlwaysInTurns (Good : ToldFirst sites → QueryLog → (accepted : ∀ site, Commitment → (V site).Key → Request → Prop) → Prop) (ε : (queries checks : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tellerQueries providerQueries checks : ℕ) (State : Type) (teller : Alg (ToldFirst sites × State)), teller.QueryBound tellerQueries →
    ∀ provider : State → AdaptiveParty (Turn V Files) (List (List Token × Bool) ⊕ Bool), (∀ state, (provider state).Bound providerQueries checks) →
      Prob (do
          let ((told, state), queryLog) ← teller.withQueryLog
          let turns ← (provider state).interact (Visit.amid (fun (site, own, files) => twinTest site told.1 own files) fun ⟨site, own, sent⟩ => (V site).answer variants (own, told.2 site) sent)
          pure (¬Good told queryLog (AcceptedInTurns V turns))) {won | won} ≤ ε (tellerQueries + providerQueries) checks
end Verifier
end KL.OnRequest
