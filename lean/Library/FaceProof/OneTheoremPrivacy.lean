-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/OneTheoremPrivacy.lean: index privacy of a system's argument (Face/Final/FurtherZKCPArgument.lean) from zero knowledge in which
the simulator is told a value on each request, when that value is the same on every request in the claim. Ported from
FlashProve 0.16.0's published Lean: lean/VerifiableInference/AgreementZeroKnowledge.lean (zeroKnowledge_iff,
indexPrivacy_of_zeroKnowledge), made general in the claim and in what the simulator is told: the library's simulator is the system's simulator told
one value on every request (ArgumentSystem.uploadSimulator), and the simulated steps agree with the library's ideal loop
when the chooser picks only requests on which the system's simulator is told that value (simulatedSteps_uploadSimulator).
-/
import Face.Final.FurtherZKCPArgument
import Face.NamedSimulator

set_option autoImplicit false
noncomputable section
open VerifiableInference VerifiableInference.AtEveryRequest
open scoped ENNReal

namespace VerifiableInference

/-- The library's simulator made of a system's simulator that is told a value on each request: it is
told \`same\` on every request. (0.16.0's simulator was told nothing; there the conversion was one to one.) -/
def ArgumentSystem.uploadSimulator {Told : Type} (system : ArgumentSystem)
    (simulator : AtEveryRequest.SimulatorWithLeakage system.PublicParameters Told system.Proof) (same : Told) :
    CommitAndProve.Simulator 256 system.PublicParameters Commitment (List Token × List Token) system.Proof :=
  ⟨simulator.State, simulator.start, simulator.answerQuery,
    fun state request => simulator.simulateProof state request same⟩

end VerifiableInference
open MeasureTheory

namespace VerifiableInference

/-! ## 1. The same verifiers, views, simulators and choosers (0.16.0's section 1) -/

namespace MaliciousVerifier
variable {P : Type}

/-- The same verifier in the library's type. -/
def toCommitAndProve : MaliciousVerifier P → CommitAndProve.AdvVerifier 256 (List Token × List Token) P
  | stop => .halt
  | query input next => .query input fun answer => (next answer).toCommitAndProve
  | sample bound next => .sample bound fun draw => (next draw).toCommitAndProve
  | requestProof next => .request fun request proof => (next request proof).toCommitAndProve

/-- A verifier of the library's type, in the renamed type. -/
def ofCommitAndProve : CommitAndProve.AdvVerifier 256 (List Token × List Token) P → MaliciousVerifier P
  | .halt => stop
  | .query input next => query input fun answer => ofCommitAndProve (next answer)
  | .sample bound next => sample bound fun draw => ofCommitAndProve (next draw)
  | .request next => requestProof fun request proof => ofCommitAndProve (next request proof)

theorem toCommitAndProve_ofCommitAndProve :
    ∀ verifier : CommitAndProve.AdvVerifier 256 (List Token × List Token) P,
      (ofCommitAndProve verifier).toCommitAndProve = verifier
  | .halt => rfl
  | .query input next => by
      show CommitAndProve.AdvVerifier.query input (fun answer => (ofCommitAndProve (next answer)).toCommitAndProve) =
          CommitAndProve.AdvVerifier.query input next
      exact congrArg _ (funext fun answer => toCommitAndProve_ofCommitAndProve (next answer))
  | .sample bound next => by
      show CommitAndProve.AdvVerifier.sample bound (fun draw => (ofCommitAndProve (next draw)).toCommitAndProve) =
          CommitAndProve.AdvVerifier.sample bound next
      exact congrArg _ (funext fun draw => toCommitAndProve_ofCommitAndProve (next draw))
  | .request next => by
      show CommitAndProve.AdvVerifier.request
          (fun request proof => (ofCommitAndProve (next request proof)).toCommitAndProve)
        = CommitAndProve.AdvVerifier.request next
      exact congrArg _ (funext fun request => funext fun proof =>
        toCommitAndProve_ofCommitAndProve (next request proof))

theorem queryBound_toCommitAndProve : ∀ (verifier : MaliciousVerifier P) (queries : ℕ),
    verifier.toCommitAndProve.QueryBound queries ↔ verifier.QueryBound queries
  | stop, _ => Iff.rfl
  | query _ _, 0 => Iff.rfl
  | query _ next, queries + 1 => forall_congr' fun answer => queryBound_toCommitAndProve (next answer) queries
  | sample _ next, queries => forall_congr' fun draw => queryBound_toCommitAndProve (next draw) queries
  | requestProof next, queries =>
      forall_congr' fun request => forall_congr' fun proof =>
        queryBound_toCommitAndProve (next request proof) queries

end MaliciousVerifier

variable {P : Type}

/-- The same view in the library's type. -/
def View.toCommitAndProve (view : View P) : CommitAndProve.View 256 Commitment (List Token × List Token) P :=
  ⟨view.commitment, view.proofs, view.queryLog, view.randomSamples⟩

/-- A view of the library's type, in the renamed type. -/
def View.ofCommitAndProve (view : CommitAndProve.View 256 Commitment (List Token × List Token) P) : View P :=
  ⟨view.ivk, view.sessions, view.trace, view.coins⟩

/-- The same chooser in the library's type of environments: it has no witness to choose. -/
def chooserToCommitAndProve (chooser : View P → Option (List Token × List Token)) :
    CommitAndProve.ViewEnv 256 Commitment (List Token × List Token) Unit P :=
  fun view => (chooser (View.ofCommitAndProve view)).map fun request => (request, ())

/-- A chooser of the library's type, in the renamed type. -/
def chooserOfCommitAndProve (chooser : CommitAndProve.ViewEnv 256 Commitment (List Token × List Token) Unit P) :
    View P → Option (List Token × List Token) :=
  fun view => (chooser view.toCommitAndProve).map Prod.fst

theorem chooserToCommitAndProve_ofCommitAndProve
    (chooser : CommitAndProve.ViewEnv 256 Commitment (List Token × List Token) Unit P) :
    chooserToCommitAndProve (chooserOfCommitAndProve chooser) = chooser := by
  funext view
  show ((chooser view).map Prod.fst).map (fun request => (request, ())) = chooser view
  cases chooser view with
  | none => rfl
  | some _ => rfl

/-! ## 2. The same experiments (0.16.0's section 2) -/

theorem oracleAlgorithm_bind_assoc {α β γ : Type} : ∀ (first : CommitAndProve.OracleAlgorithm 256 α)
    (second : α → CommitAndProve.OracleAlgorithm 256 β) (third : β → CommitAndProve.OracleAlgorithm 256 γ),
    (first.bind second).bind third = first.bind fun a => (second a).bind third
  | .pure _, _, _ => rfl
  | .query input next, second, third => by
      show CommitAndProve.OracleAlgorithm.query input (fun answer => ((next answer).bind second).bind third)
        = CommitAndProve.OracleAlgorithm.query input fun answer => (next answer).bind fun a => (second a).bind third
      exact congrArg _ (funext fun answer => oracleAlgorithm_bind_assoc (next answer) second third)
  | .sample bound next, second, third => by
      show CommitAndProve.OracleAlgorithm.sample bound (fun draw => ((next draw).bind second).bind third)
        = CommitAndProve.OracleAlgorithm.sample bound fun draw => (next draw).bind fun a => (second a).bind third
      exact congrArg _ (funext fun draw => oracleAlgorithm_bind_assoc (next draw) second third)

open RandomizedOracleAlgorithm

variable (system : ArgumentSystem)

/-- The verifier's steps of the real experiment are those of the library's real experiment. -/
theorem realSteps_toCommitAndProve (chooser : View system.Proof → Option (List Token × List Token))
    (weights : system.Weights) (randomness : system.CommitmentRandomness) :
    ∀ (verifier : MaliciousVerifier system.Proof) (remaining : ℕ) (view : View system.Proof),
      (realSteps system chooser weights randomness verifier remaining view).toCommitAndProve
        = (CommitAndProve.realLoop system.asArgument (chooserToCommitAndProve chooser) (weights, randomness)
            verifier.toCommitAndProve remaining view.toCommitAndProve).bind
            fun result => CommitAndProve.OracleAlgorithm.pure (View.ofCommitAndProve result)
  | .stop, _, _ => rfl
  | .query input next, remaining, view => by
      have ih := fun answer => realSteps_toCommitAndProve chooser weights randomness (next answer) remaining
        { view with queryLog := view.queryLog ++ [(input, answer)] }
      simp only [realSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.realLoop,
        RandomizedOracleAlgorithm.toCommitAndProve, CommitAndProve.OracleAlgorithm.bind]
      exact congrArg _ (funext fun answer => ih answer)
  | .sample bound next, remaining, view => by
      have ih := fun draw => realSteps_toCommitAndProve chooser weights randomness (next draw) remaining
        { view with randomSamples := view.randomSamples ++ [draw.val] }
      simp only [realSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.realLoop,
        RandomizedOracleAlgorithm.toCommitAndProve, CommitAndProve.OracleAlgorithm.bind]
      exact congrArg _ (funext fun draw => ih draw)
  | .requestProof _, 0, _ => rfl
  | .requestProof next, remaining + 1, view => by
      have ih := fun request proof => realSteps_toCommitAndProve chooser weights randomness
          (next request proof) remaining
        { view with proofs := view.proofs ++ [(request, proof)] }
      have hZ : chooserToCommitAndProve chooser view.toCommitAndProve
          = (chooser view).map fun request => (request, ()) := rfl
      cases hChoice : chooser view with
      | none =>
          rw [hChoice] at hZ
          simp only [realSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.realLoop, hChoice, hZ,
            Option.map_none]
          rfl
      | some request =>
          rw [hChoice] at hZ
          simp only [realSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.realLoop, hChoice, hZ,
            Option.map_some]
          rw [toCommitAndProve_bind, oracleAlgorithm_bind_assoc]
          exact congrArg _ (funext fun proof => ih request proof)

/-- The simulator's steps are those of the library's ideal experiment, with the simulator told \`same\`,
if the chooser picks only requests on which \`told\` is \`same\`. -/
theorem simulatedSteps_uploadSimulator {Told : Type}
    (simulator : SimulatorWithLeakage system.PublicParameters Told system.Proof) (told : Request → Told) (same : Told)
    (chooser : View system.Proof → Option (List Token × List Token))
    (toldSame : ∀ view request, chooser view = some request → told request = same) :
    ∀ (verifier : MaliciousVerifier system.Proof) (remaining : ℕ) (view : View system.Proof) (state : simulator.State),
      AtEveryRequest.simulatedSteps simulator told chooser verifier remaining view state
        = (CommitAndProve.idealLoop (system.uploadSimulator simulator same) (chooserToCommitAndProve chooser)
            verifier.toCommitAndProve remaining view.toCommitAndProve state).bind
            fun result => PMF.pure (View.ofCommitAndProve result)
  | .stop, _, view, _ => by
      simp only [AtEveryRequest.simulatedSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.idealLoop, PMF.pure_bind]
      rfl
  | .query input next, remaining, view, state => by
      have ih := fun (answered : Digest × simulator.State) => simulatedSteps_uploadSimulator simulator told same
        chooser toldSame (next answered.1) remaining
        { view with queryLog := view.queryLog ++ [(input, answered.1)] } answered.2
      simp only [AtEveryRequest.simulatedSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.idealLoop, PMF.bind_bind]
      exact congrArg _ (funext fun answered => ih answered)
  | .sample bound next, remaining, view, state => by
      have ih := fun draw => simulatedSteps_uploadSimulator simulator told same chooser toldSame (next draw) remaining
        { view with randomSamples := view.randomSamples ++ [draw.val] } state
      simp only [AtEveryRequest.simulatedSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.idealLoop, PMF.bind_bind]
      exact congrArg _ (funext fun draw => ih draw)
  | .requestProof _, 0, view, _ => by
      simp only [AtEveryRequest.simulatedSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.idealLoop, PMF.pure_bind]
      rfl
  | .requestProof next, remaining + 1, view, state => by
      have ih := fun request (simulated : system.Proof × simulator.State) => simulatedSteps_uploadSimulator
        simulator told same chooser toldSame (next request simulated.1) remaining
        { view with proofs := view.proofs ++ [(request, simulated.1)] } simulated.2
      have hZ : chooserToCommitAndProve chooser view.toCommitAndProve
          = (chooser view).map fun request => (request, ()) := rfl
      cases hChoice : chooser view with
      | none =>
          rw [hChoice] at hZ
          simp only [AtEveryRequest.simulatedSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.idealLoop, hChoice, hZ,
            Option.map_none, PMF.pure_bind]
          rfl
      | some request =>
          rw [hChoice] at hZ
          have same' : told request = same := toldSame view request hChoice
          simp only [AtEveryRequest.simulatedSteps, MaliciousVerifier.toCommitAndProve, CommitAndProve.idealLoop, hChoice, hZ,
            Option.map_some, PMF.bind_bind, same']
          exact congrArg _ (funext fun simulated => ih request simulated)

/-- The real experiment is the library's real experiment. -/
theorem realExperiment_toCommitAndProve (verifier : Commitment → MaliciousVerifier system.Proof)
    (chooser : View system.Proof → Option (List Token × List Token)) (weights : system.Weights) (proofCount : ℕ) :
    (realExperiment system verifier chooser weights proofCount).toCommitAndProve
      = (CommitAndProve.realExp system.asArgument (fun commitment => (verifier commitment).toCommitAndProve)
          (chooserToCommitAndProve chooser) weights proofCount).bind
          fun result => CommitAndProve.OracleAlgorithm.pure (View.ofCommitAndProve result) := by
  show (system.sampleCommitmentRandomness.bind fun randomness =>
      (system.commit weights randomness).asExperimentStep.bind fun commitment =>
        realSteps system chooser weights randomness (verifier commitment) proofCount
          ⟨commitment, [], [], []⟩).toCommitAndProve
    = (((system.sampleCommitmentRandomness.bind fun randomness =>
        (system.commit weights randomness).asExperimentStep.bind fun commitment =>
          RandomizedOracleAlgorithm.done (commitment, (weights, randomness))).toCommitAndProve).bind fun key =>
        CommitAndProve.realLoop system.asArgument (chooserToCommitAndProve chooser) key.2
          (verifier key.1).toCommitAndProve proofCount ⟨key.1, [], [], []⟩).bind
        fun result => CommitAndProve.OracleAlgorithm.pure (View.ofCommitAndProve result)
  simp only [toCommitAndProve_bind, oracleAlgorithm_bind_assoc, realSteps_toCommitAndProve,
    RandomizedOracleAlgorithm.toCommitAndProve, CommitAndProve.OracleAlgorithm.bind]
  rfl

/-- The probability of an event under the image of a distribution is that of its preimage. -/
theorem prob_bind_pure_map' {α β : Type} (distribution : PMF α) (f : α → β) (event : Set β) :
    CommitAndProve.prob (distribution.bind fun a => PMF.pure (f a)) event
      = CommitAndProve.prob distribution (f ⁻¹' event) := by
  rw [CommitAndProve.prob_bind, CommitAndProve.prob_eq_expect]
  refine CommitAndProve.expect_congr _ fun a => ?_
  rw [CommitAndProve.prob_pure]
  rfl

theorem Prob_realExperiment (verifier : Commitment → MaliciousVerifier system.Proof)
    (chooser : View system.Proof → Option (List Token × List Token)) (weights : system.Weights) (proofCount : ℕ)
    (event : Set (View system.Proof)) :
    Prob (realExperiment system verifier chooser weights proofCount) event
      = CommitAndProve.Pr (CommitAndProve.realExp system.asArgument
          (fun commitment => (verifier commitment).toCommitAndProve) (chooserToCommitAndProve chooser)
          weights proofCount) (fun _ => View.ofCommitAndProve ⁻¹' event) := by
  rw [Prob_eq_Pr, realExperiment_toCommitAndProve]
  unfold CommitAndProve.Pr CommitAndProve.PrCoins
  refine lintegral_congr fun hash => ?_
  rw [CommitAndProve.run_bind]
  exact prob_bind_pure_map' _ _ _

/-- The simulated experiment is the library's ideal experiment, if the chooser picks only requests on
which the simulator is told \`same\`. -/
theorem simulatedExperiment_uploadSimulator {Told : Type} (claim : system.Weights → List Token → List Token → Prop)
    (simulator : SimulatorWithLeakage system.PublicParameters Told system.Proof)
    (told : system.Weights → Request → Told) (same : Told)
    (verifier : Commitment → MaliciousVerifier system.Proof)
    (chooser : View system.Proof → Option (List Token × List Token)) (weights : system.Weights) (proofCount : ℕ)
    (toldSame : ∀ view request, chooser view = some request → told weights request = same) :
    AtEveryRequest.simulatedExperiment system simulator told verifier chooser weights proofCount
      = (CommitAndProve.idealExp (system.asRelation claim) (system.uploadSimulator simulator same)
          (fun commitment => (verifier commitment).toCommitAndProve)
          (chooserToCommitAndProve chooser) weights proofCount).bind
          fun result => PMF.pure (View.ofCommitAndProve result) := by
  unfold AtEveryRequest.simulatedExperiment CommitAndProve.idealExp
  simp only [simulatedSteps_uploadSimulator system simulator (told weights) same chooser toldSame, PMF.bind_bind]
  rfl

/-- The statistical distance of two distributions on views is the same in both types of views. -/
theorem statisticalDistance_views (first second : Set (CommitAndProve.View 256 Commitment
    (List Token × List Token) P) → ℝ≥0∞) :
    statisticalDistance (fun event : Set (View P) => first (View.ofCommitAndProve ⁻¹' event))
        (fun event => second (View.ofCommitAndProve ⁻¹' event))
      = CommitAndProve.SD first second := by
  unfold statisticalDistance CommitAndProve.SD
  exact Function.Surjective.iSup_comp
    (f := fun event : Set (View P) => (View.ofCommitAndProve ⁻¹' event : Set
        (CommitAndProve.View 256 Commitment (List Token × List Token) P)))
    (fun event => ⟨View.toCommitAndProve ⁻¹' event, rfl⟩)
    (fun event => max (first event - second event) (second event - first event))

end VerifiableInference
