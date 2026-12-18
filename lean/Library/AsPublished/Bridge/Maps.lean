-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
AsPublished/Bridge/Maps.lean: **the plain copy between two sets of constants.** The namespace FlashProve0160 holds the definition files of FlashProve 0.16.0, laid by a program that turns namespace and imports alone (AsPublished/*.lean); VerifiableInference is the library of this tree.
LIMITS, first. It ties definitions and says nothing of which systems have a property. That the laid files are FlashProve 0.16.0's is a comparison of bytes outside Lean (tools/check.sh), by sums that aren't compared with the public repository. 0.16.0 was checked under Lean 4.29.1 and its Mathlib; here its text is read under 4.33.1, and nothing compares the two readings.
The maps copy constructor by constructor and field by field, are inverse to each other, and carry bind, run, the bound on queries, the log, the probability, the evaluation and both experiments of zero knowledge.
-/
import VerifiableInference.AtEveryRequest
import AsPublished.AtEveryRequest
import Lean

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open MeasureTheory

namespace FlashProve0160.Bridge
open VerifiableInference (RandomizedOracleAlgorithm DeterministicOracleAlgorithm)

/-! ## 1. Randomized algorithms -/

section
variable {α β : Type}

/-- The same tree, as a published one. -/
def randomizedTo {α : Type} : RandomizedOracleAlgorithm α → RandomizedAlgorithm α
  | .done result => .done result
  | .query input next => .query input fun answer => randomizedTo (next answer)
  | .sample bound next => .sample bound fun draw => randomizedTo (next draw)

/-- The same tree, as one of the library. -/
def randomizedFrom {α : Type} : RandomizedAlgorithm α → RandomizedOracleAlgorithm α
  | .done result => .done result
  | .query input next => .query input fun answer => randomizedFrom (next answer)
  | .sample bound next => .sample bound fun draw => randomizedFrom (next draw)

theorem randomizedTo_from (x : RandomizedAlgorithm α) : randomizedTo (randomizedFrom x) = x := by
  induction x with
  | done result => rfl
  | query input next ih => simp only [randomizedTo, randomizedFrom, ih]
  | sample bound next ih => simp only [randomizedTo, randomizedFrom, ih]

theorem randomizedTo_bind (x : RandomizedOracleAlgorithm α) (rest : α → RandomizedOracleAlgorithm β) :
    randomizedTo (x.bind rest) = (randomizedTo x).bind fun result => randomizedTo (rest result) := by
  induction x with
  | done result => rfl
  | query input next ih => simp only [RandomizedOracleAlgorithm.bind, randomizedTo, RandomizedAlgorithm.bind, ih]
  | sample bound next ih => simp only [RandomizedOracleAlgorithm.bind, randomizedTo, RandomizedAlgorithm.bind, ih]

theorem run_randomizedTo (hash : Hash) (x : RandomizedOracleAlgorithm α) : (randomizedTo x).run hash = x.run hash := by
  induction x with
  | done result => rfl
  | query input next ih => simp only [RandomizedOracleAlgorithm.run, randomizedTo, RandomizedAlgorithm.run, ih]
  | sample bound next ih => simp only [RandomizedOracleAlgorithm.run, randomizedTo, RandomizedAlgorithm.run, ih]

theorem queryBound_randomizedTo (x : RandomizedOracleAlgorithm α) (queries : ℕ) :
    (randomizedTo x).QueryBound queries ↔ x.QueryBound queries := by
  induction x generalizing queries with
  | done result => exact Iff.rfl
  | query input next ih =>
      cases queries with
      | zero => exact Iff.rfl
      | succ queries => exact forall_congr' fun answer => ih answer queries
  | sample bound next ih => exact forall_congr' fun draw => ih draw queries

theorem randomizedTo_withQueryLog (x : RandomizedOracleAlgorithm α) :
    randomizedTo x.withQueryLog = (randomizedTo x).withQueryLog := by
  induction x with
  | done result => rfl
  | query input next ih =>
      simp only [RandomizedOracleAlgorithm.withQueryLog, randomizedTo, RandomizedAlgorithm.withQueryLog, randomizedTo_bind, ih]
  | sample bound next ih => simp only [RandomizedOracleAlgorithm.withQueryLog, randomizedTo, RandomizedAlgorithm.withQueryLog, ih]

/-- The probability of an event in an experiment is one number on both sides. -/
theorem prob_randomizedTo (experiment : RandomizedOracleAlgorithm α) (event : Set α) :
    Prob (randomizedTo experiment) event = VerifiableInference.Prob experiment event :=
  congrArg (fun f : Hash → ℝ≥0∞ => ∫⁻ hash, f hash ∂uniformHash)
    (funext fun hash => congrArg (fun law => eventProbability law event) (run_randomizedTo hash experiment))

/-! ## 2. Deterministic algorithms -/

/-- The same tree, as a published one. -/
def deterministicTo {α : Type} : DeterministicOracleAlgorithm α → DeterministicAlgorithm α
  | .done result => .done result
  | .query input next => .query input fun answer => deterministicTo (next answer)

theorem randomizedTo_step (x : DeterministicOracleAlgorithm α) :
    randomizedTo x.asExperimentStep = (deterministicTo x).toRandomized := by
  induction x with
  | done result => rfl
  | query input next ih =>
      simp only [DeterministicOracleAlgorithm.asExperimentStep, deterministicTo, randomizedTo, DeterministicAlgorithm.toRandomized, ih]

theorem evaluate_deterministicTo (hash : Hash) (x : DeterministicOracleAlgorithm α) :
    (deterministicTo x).evaluate hash = x.evaluate hash := by
  induction x with
  | done result => rfl
  | query input next ih => exact ih _

/-- One step of carrying an experiment over. -/
theorem randomizedTo_bind_eq {x : RandomizedOracleAlgorithm α} {rest : α → RandomizedOracleAlgorithm β}
    {y : RandomizedAlgorithm α} {rest' : α → RandomizedAlgorithm β}
    (hx : randomizedTo x = y) (hrest : ∀ result, randomizedTo (rest result) = rest' result) :
    randomizedTo (x.bind rest) = y.bind rest' := by
  rw [randomizedTo_bind, hx]
  exact congrArg _ (funext hrest)

/-- Experiments that are copies of each other, events with the same members: one probability. -/
theorem prob_eq_of {x : RandomizedOracleAlgorithm α} {y : RandomizedAlgorithm α} {event event' : Set α}
    (hx : randomizedTo x = y) (hevent : ∀ result, result ∈ event ↔ result ∈ event') :
    VerifiableInference.Prob x event = Prob y event' := by
  rw [← hx, prob_randomizedTo, Set.ext hevent]

theorem forall_randomized {p : RandomizedAlgorithm α → Prop} : (∀ x, p x) ↔ ∀ y, p (randomizedTo y) :=
  ⟨fun h _ => h _, fun h x => randomizedTo_from x ▸ h (randomizedFrom x)⟩

theorem forall_randomized_family {p : (β → RandomizedAlgorithm α) → Prop} :
    (∀ f, p f) ↔ ∀ g : β → RandomizedOracleAlgorithm α, p fun state => randomizedTo (g state) :=
  ⟨fun h _ => h _, fun h f => by
    have h' := h fun state => randomizedFrom (f state)
    simp only [randomizedTo_from] at h'
    exact h'⟩

theorem run_bind (hash : Hash) (x : RandomizedAlgorithm α) (rest : α → RandomizedAlgorithm β) :
    (x.bind rest).run hash = (x.run hash).bind fun result => (rest result).run hash := by
  induction x with
  | done result => simp only [RandomizedAlgorithm.bind, RandomizedAlgorithm.run, PMF.pure_bind]
  | query input next ih => simp only [RandomizedAlgorithm.bind, RandomizedAlgorithm.run, ih]
  | sample bound next ih => simp only [RandomizedAlgorithm.bind, RandomizedAlgorithm.run, ih, PMF.bind_bind]

theorem library_run_bind (hash : Hash) (x : RandomizedOracleAlgorithm α) (rest : α → RandomizedOracleAlgorithm β) :
    (x.bind rest).run hash = (x.run hash).bind fun result => (rest result).run hash := by
  rw [← run_randomizedTo, randomizedTo_bind, run_bind, run_randomizedTo]
  simp only [run_randomizedTo]

end

/-! ## 3. Argument systems -/

/-- **A system of the library as a published one**: each field is the same thing; the four that are trees go by the trees' copy. -/
def toPublished (system : VerifiableInference.ArgumentSystem) : ArgumentSystem where
  Weights := system.Weights
  PublicParameters := system.PublicParameters
  publicParameters := system.publicParameters
  CommitmentRandomness := system.CommitmentRandomness
  Proof := system.Proof
  nextToken := system.nextToken
  sampleCommitmentRandomness := randomizedTo system.sampleCommitmentRandomness
  commit := fun weights randomness => deterministicTo (system.commit weights randomness)
  prove := fun weights randomness prompt output => randomizedTo (system.prove weights randomness prompt output)
  verify := fun commitment prompt output proof => deterministicTo (system.verify commitment prompt output proof)

theorem accepts_toPublished (system : VerifiableInference.ArgumentSystem) (hash : Hash) (commitment : Commitment)
    (prompt output : List Token) (proof : system.Proof) :
    (toPublished system).accepts hash commitment prompt output proof = system.accepts hash commitment prompt output proof :=
  evaluate_deterministicTo hash _

/-! ## 4. Views, verifiers, simulators -/

section
variable {Parameters Told Proof : Type}

/-- Views, field by field. -/
def viewEquiv (Proof : Type) : VerifiableInference.View Proof ≃ View Proof where
  toFun view := ⟨view.commitment, view.proofs, view.queryLog, view.randomSamples⟩
  invFun view := ⟨view.commitment, view.proofs, view.queryLog, view.randomDraws⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same tree, as a published verifier. -/
def verifierTo {Proof : Type} : VerifiableInference.MaliciousVerifier Proof → MaliciousVerifier Proof
  | .stop => .stop
  | .query input next => .query input fun answer => verifierTo (next answer)
  | .sample bound next => .sample bound fun draw => verifierTo (next draw)
  | .requestProof next => .requestProof fun request proof => verifierTo (next request proof)

/-- The same tree, as a verifier of the library. -/
def verifierFrom {Proof : Type} : MaliciousVerifier Proof → VerifiableInference.MaliciousVerifier Proof
  | .stop => .stop
  | .query input next => .query input fun answer => verifierFrom (next answer)
  | .sample bound next => .sample bound fun draw => verifierFrom (next draw)
  | .requestProof next => .requestProof fun request proof => verifierFrom (next request proof)

theorem verifierTo_from (x : MaliciousVerifier Proof) : verifierTo (verifierFrom x) = x := by
  induction x with
  | stop => rfl
  | query input next ih => simp only [verifierTo, verifierFrom, ih]
  | sample bound next ih => simp only [verifierTo, verifierFrom, ih]
  | requestProof next ih => simp only [verifierTo, verifierFrom, ih]

theorem queryBound_verifierTo (x : VerifiableInference.MaliciousVerifier Proof) (queries : ℕ) :
    (verifierTo x).QueryBound queries ↔ x.QueryBound queries := by
  induction x generalizing queries with
  | stop => exact Iff.rfl
  | query input next ih =>
      cases queries with
      | zero => exact Iff.rfl
      | succ queries => exact forall_congr' fun answer => ih answer queries
  | sample bound next ih => exact forall_congr' fun draw => ih draw queries
  | requestProof next ih => exact forall_congr' fun request => forall_congr' fun proof => ih request proof queries

/-- Simulators, field by field. -/
def simulatorEquiv (Parameters Proof : Type) : VerifiableInference.Simulator Parameters Proof ≃ Simulator Parameters Proof where
  toFun s := ⟨s.State, s.start, s.answerQuery, s.simulateProof⟩
  invFun s := ⟨s.State, s.start, s.answerQuery, s.simulateProof⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Simulators that are told something of each request, field by field. -/
def toldSimulatorEquiv (Parameters Told Proof : Type) :
    VerifiableInference.AtEveryRequest.SimulatorWithLeakage Parameters Told Proof ≃ AtEveryRequest.Simulator Parameters Told Proof where
  toFun s := ⟨s.State, s.start, s.answerQuery, s.simulateProof⟩
  invFun s := ⟨s.State, s.start, s.answerQuery, s.simulateProof⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## 5. The experiments of zero knowledge: the published law is the library's, read through the copy of views -/

theorem run_realSteps (system : VerifiableInference.ArgumentSystem) (chooser : View system.Proof → Option (List Token × List Token))
    (weights : system.Weights) (randomness : system.CommitmentRandomness) (hash : Hash)
    (verifier : VerifiableInference.MaliciousVerifier system.Proof) (remaining : ℕ) (view : VerifiableInference.View system.Proof) :
    (realSteps (toPublished system) chooser weights randomness (verifierTo verifier) remaining (viewEquiv system.Proof view)).run hash =
      ((VerifiableInference.realSteps system (chooser ∘ viewEquiv _) weights randomness verifier remaining view).run hash).map (viewEquiv _) := by
  induction verifier generalizing remaining view with
  | stop => exact (PMF.pure_map _ _).symm
  | query input next ih => exact ih (hash input) remaining { view with queryLog := view.queryLog ++ [(input, hash input)] }
  | sample bound next ih =>
      refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
      exact congrArg (PMF.bind _) (funext fun draw => ih draw remaining { view with randomSamples := view.randomSamples ++ [draw.val] })
  | requestProof next ih =>
      cases remaining with
      | zero => exact (PMF.pure_map _ _).symm
      | succ remaining =>
          simp only [verifierTo, realSteps, VerifiableInference.realSteps, Function.comp]
          cases chooser (viewEquiv system.Proof view) with
          | none => exact (PMF.pure_map _ _).symm
          | some request =>
              refine (run_bind hash _ _).trans (Eq.trans ?_ (congrArg (PMF.map _) (library_run_bind hash _ _)).symm)
              rw [PMF.map_bind]
              exact congrArg₂ PMF.bind (run_randomizedTo hash _)
                (funext fun proof : system.Proof => ih request proof remaining { view with proofs := view.proofs ++ [(request, proof)] })

theorem prob_realExperiment (system : VerifiableInference.ArgumentSystem) (verifier : Commitment → VerifiableInference.MaliciousVerifier system.Proof)
    (chooser : View system.Proof → Option (List Token × List Token)) (weights : system.Weights) (proofCount : ℕ) (event : Set (View system.Proof)) :
    Prob (realExperiment (toPublished system) (fun c => verifierTo (verifier c)) chooser weights proofCount) event =
      VerifiableInference.Prob (VerifiableInference.realExperiment system verifier (chooser ∘ viewEquiv _) weights proofCount) (viewEquiv _ ⁻¹' event) := by
  refine congrArg (fun f : Hash → ℝ≥0∞ => ∫⁻ hash, f hash ∂uniformHash) (funext fun hash => ?_)
  refine Eq.trans (congrArg (fun law : PMF (View system.Proof) => law.toOuterMeasure event) ?_) (PMF.toOuterMeasure_map_apply _ _ _)
  refine (run_bind hash _ _).trans (Eq.trans ?_ (congrArg (PMF.map _) (library_run_bind hash _ _)).symm)
  rw [PMF.map_bind]
  refine congrArg₂ PMF.bind (run_randomizedTo hash _) (funext fun randomness => ?_)
  refine (run_bind hash _ _).trans (Eq.trans ?_ (congrArg (PMF.map _) (library_run_bind hash _ _)).symm)
  rw [PMF.map_bind]
  refine congrArg₂ PMF.bind ((congrArg _ (randomizedTo_step _).symm).trans (run_randomizedTo hash _)) (funext fun commitment => ?_)
  exact run_realSteps system chooser weights randomness hash (verifier commitment) proofCount ⟨commitment, [], [], []⟩

theorem simulatedSteps_eq (simulator : VerifiableInference.Simulator Parameters Proof) (chooser : View Proof → Option (List Token × List Token))
    (verifier : VerifiableInference.MaliciousVerifier Proof) (remaining : ℕ) (view : VerifiableInference.View Proof) (state : simulator.State) :
    simulatedSteps (simulatorEquiv _ _ simulator) chooser (verifierTo verifier) remaining (viewEquiv _ view) state =
      (VerifiableInference.simulatedSteps simulator (chooser ∘ viewEquiv _) verifier remaining view state).map (viewEquiv _) := by
  induction verifier generalizing remaining view state with
  | stop => exact (PMF.pure_map _ _).symm
  | query input next ih =>
      refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
      exact congrArg (PMF.bind _) (funext fun a : Digest × simulator.State => ih a.1 remaining { view with queryLog := view.queryLog ++ [(input, a.1)] } a.2)
  | sample bound next ih =>
      refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
      exact congrArg (PMF.bind _) (funext fun draw => ih draw remaining { view with randomSamples := view.randomSamples ++ [draw.val] } state)
  | requestProof next ih =>
      cases remaining with
      | zero => exact (PMF.pure_map _ _).symm
      | succ remaining =>
          simp only [verifierTo, simulatedSteps, VerifiableInference.simulatedSteps, Function.comp]
          cases chooser (viewEquiv _ view) with
          | none => exact (PMF.pure_map _ _).symm
          | some request =>
              refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
              exact congrArg (PMF.bind _) (funext fun a : Proof × simulator.State => ih request a.1 remaining { view with proofs := view.proofs ++ [(request, a.1)] } a.2)

theorem toldSimulatedSteps_eq (simulator : VerifiableInference.AtEveryRequest.SimulatorWithLeakage Parameters Told Proof)
    (told : AtEveryRequest.Request → Told) (chooser : View Proof → Option AtEveryRequest.Request)
    (verifier : VerifiableInference.MaliciousVerifier Proof) (remaining : ℕ) (view : VerifiableInference.View Proof) (state : simulator.State) :
    AtEveryRequest.simulatedSteps (toldSimulatorEquiv _ _ _ simulator) told chooser (verifierTo verifier) remaining (viewEquiv _ view) state =
      (VerifiableInference.AtEveryRequest.simulatedSteps simulator told (chooser ∘ viewEquiv _) verifier remaining view state).map (viewEquiv _) := by
  induction verifier generalizing remaining view state with
  | stop => exact (PMF.pure_map _ _).symm
  | query input next ih =>
      refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
      exact congrArg (PMF.bind _) (funext fun a : Digest × simulator.State => ih a.1 remaining { view with queryLog := view.queryLog ++ [(input, a.1)] } a.2)
  | sample bound next ih =>
      refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
      exact congrArg (PMF.bind _) (funext fun draw => ih draw remaining { view with randomSamples := view.randomSamples ++ [draw.val] } state)
  | requestProof next ih =>
      cases remaining with
      | zero => exact (PMF.pure_map _ _).symm
      | succ remaining =>
          simp only [verifierTo, AtEveryRequest.simulatedSteps, VerifiableInference.AtEveryRequest.simulatedSteps, Function.comp]
          cases chooser (viewEquiv _ view) with
          | none => exact (PMF.pure_map _ _).symm
          | some request =>
              refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
              exact congrArg (PMF.bind _) (funext fun a : Proof × simulator.State => ih request a.1 remaining { view with proofs := view.proofs ++ [(request, a.1)] } a.2)

theorem simulatedExperiment_eq (system : VerifiableInference.ArgumentSystem) (simulator : VerifiableInference.Simulator system.PublicParameters system.Proof)
    (verifier : Commitment → VerifiableInference.MaliciousVerifier system.Proof) (chooser : View system.Proof → Option (List Token × List Token))
    (weights : system.Weights) (proofCount : ℕ) :
    simulatedExperiment (toPublished system) (simulatorEquiv _ _ simulator) (fun c => verifierTo (verifier c)) chooser weights proofCount =
      (VerifiableInference.simulatedExperiment system simulator verifier (chooser ∘ viewEquiv _) weights proofCount).map (viewEquiv _) :=
  Eq.trans (congrArg (PMF.bind _) (funext fun a : Commitment × simulator.State => simulatedSteps_eq simulator chooser (verifier a.1) proofCount ⟨a.1, [], [], []⟩ a.2)) (PMF.map_bind _ _ _).symm

theorem toldSimulatedExperiment_eq (system : VerifiableInference.ArgumentSystem)
    (simulator : VerifiableInference.AtEveryRequest.SimulatorWithLeakage system.PublicParameters Told system.Proof)
    (told : system.Weights → AtEveryRequest.Request → Told)
    (verifier : Commitment → VerifiableInference.MaliciousVerifier system.Proof) (chooser : View system.Proof → Option AtEveryRequest.Request)
    (weights : system.Weights) (proofCount : ℕ) :
    AtEveryRequest.simulatedExperiment (toPublished system) (toldSimulatorEquiv _ _ _ simulator) told (fun c => verifierTo (verifier c)) chooser weights proofCount =
      (VerifiableInference.AtEveryRequest.simulatedExperiment system simulator told verifier (chooser ∘ viewEquiv _) weights proofCount).map (viewEquiv _) :=
  Eq.trans (congrArg (PMF.bind _) (funext fun a : Commitment × simulator.State => toldSimulatedSteps_eq simulator (told weights) chooser (verifier a.1) proofCount ⟨a.1, [], [], []⟩ a.2)) (PMF.map_bind _ _ _).symm

/-- The distance does not see a renaming of the outcomes. -/
theorem statisticalDistance_equiv {α β : Type} (e : α ≃ β) (first second : Set α → ℝ≥0∞) :
    statisticalDistance (fun event => first (e ⁻¹' event)) (fun event => second (e ⁻¹' event)) = VerifiableInference.statisticalDistance first second :=
  (Set.preimage_surjective.2 e.injective).iSup_comp fun event => max (first event - second event) (second event - first event)

end

end FlashProve0160.Bridge
