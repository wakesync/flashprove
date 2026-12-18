-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ProofServiceSteps.lean: the experiments of a service on batches of one request, read as the experiments of an argument system.
-/
import Face.ProofServiceOneByOne
import FaceProof.OneTheoremPrivacy
import VerifiableInference.LabelledZeroKnowledgeTools

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.ProofService
open AtEveryRequest
variable {S : ProofService} {told : S.ClientAnnouncement} (mode : S.Mode)

/-- A verifier as an adversary of the service. -/
def adversaryOf : MaliciousVerifier S.Proof → Adversary (S.clientInterface told)
  | .stop => .stop
  | .query input next => .query input fun answer => adversaryOf (next answer)
  | .sample bound next => .sample bound fun draw => adversaryOf (next draw)
  | .requestProof next => .nextBatch fun shown =>
      match shown.2.2 with
      | [(request, package)] => adversaryOf (next (request.prompt, request.output) (S.proof package))
      | _ => .stop

def viewOf (view : ServiceView (S.clientInterface told)) : View S.Proof :=
  ⟨view.commitment, view.batches.flatMap fun shown => shown.2.2.map fun own => ((own.1.prompt, own.1.output), S.proof own.2),
    view.queryLog, view.randomSamples⟩

def schedulerOf (chooser : View S.Proof → Option Request) (view : ServiceView (S.clientInterface told)) : Option (Batch S.Mode) :=
  (chooser (viewOf view)).map fun text => ⟨mode, [(⟨0, text.1, text.2⟩, true)]⟩

theorem adversaryOf_bounded (verifier : MaliciousVerifier S.Proof) : ∀ (queries limit seen : ℕ), verifier.QueryBound queries →
    queries ≤ limit → (adversaryOf (told := told) verifier).Bounded limit 0 seen := by
  induction verifier with
  | stop => intros; trivial
  | query input next ih =>
      intro queries limit seen h le
      cases queries with
      | zero => exact h.elim
      | succ queries =>
          rw [adversaryOf]
          exact ⟨by omega, fun answer => ih answer queries (limit - 1) seen (h answer) (by omega)⟩
  | sample bound next ih =>
      intro queries limit seen h le
      rw [adversaryOf]
      exact fun draw => ih draw queries limit seen (h draw) le
  | requestProof next ih =>
      intro queries limit seen h le
      rw [adversaryOf]
      intro shown
      beta_reduce
      split
      · exact ih _ _ queries limit (seen + 1) (h _ _) le
      · trivial

/-! ## The real experiment -/

theorem realSteps_none (system : ArgumentSystem) (chooser : View system.Proof → Option Request) (weights : system.Weights)
    (randomness : system.CommitmentRandomness) (next : Request → system.Proof → MaliciousVerifier system.Proof) (remaining : ℕ)
    (view : View system.Proof) (chosen : chooser view = none) :
    realSteps system chooser weights randomness (.requestProof next) (remaining + 1) view = pure view := by
  rw [realSteps, chosen]

theorem realSteps_some (system : ArgumentSystem) (chooser : View system.Proof → Option Request) (weights : system.Weights)
    (randomness : system.CommitmentRandomness) (next : Request → system.Proof → MaliciousVerifier system.Proof) (remaining : ℕ)
    (view : View system.Proof) (request : Request) (chosen : chooser view = some request) :
    realSteps system chooser weights randomness (.requestProof next) (remaining + 1) view =
      (system.prove weights randomness request.1 request.2).bind fun proof =>
        realSteps system chooser weights randomness (next request proof) remaining
          { view with proofs := view.proofs ++ [(request, proof)] } := by
  rw [realSteps, chosen]

section real
variable {provider : S.Provider} {mode}
  {key : (weights : S.Weights) → (S.service provider weights).State → S.Randomness} {leaked : List Token × List Token → S.ClientLeak}
  (tie : S.ProvesOneByOne provider mode key leaked) (weights : S.Weights) (chooser : View S.Proof → Option Request)
  (picks : ∀ view request, chooser view = some request → S.relation mode weights request.1 request.2) (hash : Hash)
include tie picks

theorem realSteps_eq (verifier : MaliciousVerifier S.Proof) : ∀ (remaining : ℕ) (view : ServiceView (S.clientInterface _))
    (state : (S.service provider weights).State),
    (RandomizedOracleAlgorithm.run hash (((S.service provider weights).showing S.posted).world.steps (schedulerOf mode chooser)
      (adversaryOf verifier) remaining view state)).map viewOf =
    (realSteps (S.system provider mode) chooser weights (key weights state) verifier remaining (viewOf view)).run hash := by
  induction verifier with
  | stop =>
      intro remaining view state
      rw [adversaryOf, World.steps]
      exact PMF.pure_map _ _
  | query input next ih =>
      intro remaining view state
      rw [adversaryOf, World.steps]
      exact ih (hash input) remaining _ state
  | sample bound next ih =>
      intro remaining view state
      rw [adversaryOf, World.steps]
      show ((PMF.uniformOfFintype (Fin (bound + 1))).bind fun draw => _).map viewOf = (PMF.uniformOfFintype (Fin (bound + 1))).bind _
      rw [PMF.map_bind]
      exact congrArg _ (funext fun draw => ih draw remaining _ state)
  | requestProof next ih =>
      intro remaining view state
      cases remaining with
      | zero =>
          rw [adversaryOf, World.steps]
          exact PMF.pure_map _ _
      | succ remaining =>
          rw [adversaryOf, World.steps]
          cases chosen : chooser (viewOf view) with
          | none =>
              have left : schedulerOf mode chooser view = none := by simp [schedulerOf, chosen]
              rw [left]
              refine Eq.trans (PMF.pure_map _ _) (congrArg (RandomizedOracleAlgorithm.run hash)
                (realSteps_none (S.system provider mode) chooser weights (key weights state) next remaining (viewOf view) chosen)).symm
          | some text =>
              have left : schedulerOf mode chooser view = some ⟨mode, [(⟨0, text.1, text.2⟩, true)]⟩ := by simp [schedulerOf, chosen]
              rw [left]
              have inRelation := picks _ _ chosen
              have step := tie.proves weights state text.1 text.2 hash inRelation
              refine Eq.trans ?_ (congrArg (RandomizedOracleAlgorithm.run hash)
                (realSteps_some (S.system provider mode) chooser weights (key weights state) next remaining (viewOf view) text chosen)).symm
              have expand : ∀ {α : Type} (rest : Shown (S.clientInterface _) × (S.service provider weights).State → RandomizedOracleAlgorithm α),
                  (((S.service provider weights).showing S.posted).world.batch state
                    ⟨mode, [(⟨0, text.1, text.2⟩, true)]⟩).bind rest =
                  ((S.service provider weights).batch state mode [⟨0, text.1, text.2⟩]).bind fun made =>
                    rest ((mode, made.1, [(⟨0, text.1, text.2⟩, made.2.1 0)]), made.2.2) :=
                fun rest => RandomizedOracleAlgorithm.bind_assoc _ _ _
              refine Eq.trans (congrArg (fun a => PMF.map viewOf (RandomizedOracleAlgorithm.run hash a)) (expand _)) ?_
              rw [run_bind, run_bind, PMF.map_bind]
              let after (made : S.Proof × S.Randomness) : PMF (View S.Proof) :=
                (realSteps (S.system provider mode) chooser weights made.2 (next text made.1) remaining
                  { viewOf view with proofs := (viewOf view).proofs ++ [(text, made.1)] }).run hash
              have viewed : ∀ shown : Shown (S.clientInterface (S.toClients (S.announcement provider))),
                  viewOf { view with batches := view.batches ++ [shown] } =
                    { viewOf view with proofs := (viewOf view).proofs ++
                        (shown.2.2.map fun own => ((own.1.prompt, own.1.output), S.proof own.2)) } := by
                intro shown
                simp [viewOf]
              calc _ = (RandomizedOracleAlgorithm.run hash ((S.service provider weights).batch state mode [⟨0, text.1, text.2⟩])).bind
                    (after ∘ fun made => (S.proof (made.2.1 0), key weights made.2.2)) :=
                    congrArg _ (funext fun made => (ih text (S.proof (made.2.1 0)) remaining _ made.2.2).trans (by rw [viewed]; rfl))
                _ = _ := by
                    rw [← PMF.bind_map, step, PMF.bind_map]
                    rfl

theorem realExperiment_eq (verifier : Commitment → MaliciousVerifier S.Proof) (proofCount : ℕ) :
    (RandomizedOracleAlgorithm.run hash (((S.service provider weights).showing S.posted).world.experiment (schedulerOf mode chooser)
      (fun commitment _ => adversaryOf (verifier commitment)) proofCount)).map viewOf =
    (realExperiment (S.system provider mode) verifier chooser weights proofCount).run hash := by
  let after (made : Commitment × S.Randomness) : PMF (View S.Proof) :=
    (realSteps (S.system provider mode) chooser weights made.2 (verifier made.1) proofCount ⟨made.1, [], [], []⟩).run hash
  have expand : ((S.service provider weights).showing S.posted).world.experiment (schedulerOf mode chooser)
      (fun commitment _ => adversaryOf (verifier commitment)) proofCount =
      (S.service provider weights).start.bind fun started =>
        ((S.service provider weights).showing S.posted).world.steps (schedulerOf mode chooser) (adversaryOf (verifier started.1)) proofCount
          { commitment := started.1, published := S.posted started.2.1 } started.2.2 :=
    RandomizedOracleAlgorithm.bind_assoc _ _ _
  have right : realExperiment (S.system provider mode) verifier chooser weights proofCount =
      (S.sampleRandomness provider mode).bind fun randomness => (S.commit mode weights randomness).asExperimentStep.bind fun commitment =>
        realSteps (S.system provider mode) chooser weights randomness (verifier commitment) proofCount ⟨commitment, [], [], []⟩ := rfl
  rw [expand, right, run_bind, run_bind, PMF.map_bind]
  calc _ = (RandomizedOracleAlgorithm.run hash (S.service provider weights).start).bind
        (after ∘ fun started => (started.1, key weights started.2.2)) :=
        congrArg _ (funext fun started => realSteps_eq tie weights chooser picks hash (verifier started.1) proofCount _ started.2.2)
    _ = _ := by
        rw [← PMF.bind_map, tie.starts, PMF.bind_map]
        refine congrArg _ (funext fun randomness => ?_)
        rw [run_bind, DeterministicOracleAlgorithm.run_asExperimentStep, PMF.pure_bind]
        rfl

end real

/-! ## The ideal experiment -/

/-- The simulator of the service on batches of one request, as a simulator of an argument system; it is told nothing. -/
def simulatorOf (simulator : ServiceSimulator (S.clientInterface told) S.ClientLeak Unit) (leaked : List Token × List Token → S.ClientLeak) :
    SimulatorWithLeakage Unit Unit S.Proof where
  State := simulator.State
  start _ proofCount := (simulator.start proofCount).map fun started => (started.1, started.2.2)
  answerQuery := simulator.query
  simulateProof state text _ :=
    (simulator.batch state mode [⟨0, text.1, text.2⟩] (leaked text)).map fun made => (S.proof (made.2.1 0), made.2.2)

section ideal
variable {mode} (simulator : ServiceSimulator (S.clientInterface told) S.ClientLeak Unit) {leaked : List Token × List Token → S.ClientLeak}
  (provider : S.Provider) (weights : S.Weights) (chooser : View S.Proof → Option Request)
  (leaks : ∀ view request, chooser view = some request →
    S.clientLeak (S.claimChoice provider) weights ⟨mode, [(⟨0, request.1, request.2⟩, true)]⟩ = PMF.pure (leaked request, ()))
  (batchCount : ℕ)
include leaks

theorem idealSteps_eq (verifier : MaliciousVerifier S.Proof) : ∀ (remaining : ℕ) (view : ServiceView (S.clientInterface told))
    (state : simulator.State) (later : List Unit),
    ((simulator.world (S.clientLeak (S.claimChoice provider) weights) batchCount).steps (schedulerOf mode chooser) (adversaryOf verifier) remaining view
      (state, later)).map viewOf =
    AtEveryRequest.simulatedSteps (simulatorOf mode simulator leaked) (fun _ => ()) chooser verifier remaining (viewOf view) state := by
  induction verifier with
  | stop =>
      intro remaining view state later
      rw [adversaryOf, World.steps]
      exact PMF.pure_map _ _
  | query input next ih =>
      intro remaining view state later
      rw [adversaryOf, World.steps]
      show (((simulator.query state input).map _).bind _).map viewOf = (simulator.query state input).bind _
      rw [PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun answered => ih answered.1 remaining _ answered.2 later)
  | sample bound next ih =>
      intro remaining view state later
      rw [adversaryOf, World.steps]
      show ((PMF.uniformOfFintype (Fin (bound + 1))).bind fun draw => _).map viewOf = (PMF.uniformOfFintype (Fin (bound + 1))).bind _
      rw [PMF.map_bind]
      exact congrArg _ (funext fun draw => ih draw remaining _ state later)
  | requestProof next ih =>
      intro remaining view state later
      cases remaining with
      | zero =>
          rw [adversaryOf, World.steps]
          exact PMF.pure_map _ _
      | succ remaining =>
          rw [adversaryOf, World.steps, AtEveryRequest.simulatedSteps]
          cases chosen : chooser (viewOf view) with
          | none =>
              have left : schedulerOf mode chooser view = none := by simp [schedulerOf, chosen]
              rw [left]
              exact PMF.pure_map _ _
          | some text =>
              have left : schedulerOf mode chooser view = some ⟨mode, [(⟨0, text.1, text.2⟩, true)]⟩ := by simp [schedulerOf, chosen]
              rw [left]
              have batchEq : (simulator.world (S.clientLeak (S.claimChoice provider) weights) batchCount).batch (state, later)
                  ⟨mode, [(⟨0, text.1, text.2⟩, true)]⟩ =
                  (simulator.batch state mode [⟨0, text.1, text.2⟩] (leaked text)).map fun made =>
                    ((mode, made.1, [(⟨0, text.1, text.2⟩, made.2.1 0)]), made.2.2, later ++ [()]) := by
                show (S.clientLeak (S.claimChoice provider) weights _).bind _ = _
                rw [leaks _ _ chosen, PMF.pure_bind]
                rfl
              have viewed : ∀ shown : Shown (S.clientInterface told),
                  viewOf { view with batches := view.batches ++ [shown] } =
                    { viewOf view with proofs := (viewOf view).proofs ++
                        (shown.2.2.map fun own => ((own.1.prompt, own.1.output), S.proof own.2)) } := by
                intro shown
                simp [viewOf]
              show PMF.map viewOf (((simulator.world (S.clientLeak (S.claimChoice provider) weights) batchCount).batch (state, later) _).bind _) =
                ((simulator.batch state mode [⟨0, text.1, text.2⟩] (leaked text)).map _).bind _
              rw [batchEq, PMF.bind_map, PMF.map_bind]
              refine (PMF.bind_map _ _ _).trans ?_
              exact congrArg _ (funext fun made =>
                (ih text (S.proof (made.2.1 0)) remaining _ made.2.2 (later ++ [()])).trans (by rw [viewed]; rfl))

theorem idealExperiment_eq (verifier : Commitment → MaliciousVerifier S.Proof) :
    ((simulator.world (S.clientLeak (S.claimChoice provider) weights) batchCount).experiment (schedulerOf mode chooser)
      (fun commitment _ => adversaryOf (verifier commitment)) batchCount).map viewOf =
    AtEveryRequest.simulatedExperiment (S.system provider mode) (simulatorOf mode simulator leaked) (fun _ _ => ()) verifier chooser weights
      batchCount := by
  show (((simulator.start batchCount).map _).bind _).map viewOf = ((simulator.start batchCount).map _).bind _
  rw [PMF.bind_map, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun started => idealSteps_eq simulator provider weights chooser leaks batchCount (verifier started.1) batchCount _ started.2.2 [])

end ideal

end VerifiableInference.ProofService
