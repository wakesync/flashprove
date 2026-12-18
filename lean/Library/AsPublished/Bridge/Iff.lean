-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
AsPublished/Bridge/Iff.lean: **the library's definitions and the published ones say the same of every system**, every set of requests and every error, across the plain copy (Maps). Each tie is an equivalence; none holds one way only.
LIMITS, first. Those of Maps. It ties definitions and says nothing of which systems have them, nor that a set of requests, a model or a protocol of this tree is that of 0.16.0. Tied: Sound, SoundAndBinding, SoundForWith, BindsWith, Complete, CompleteOn, ProofAcceptedWhere, ZeroKnowledge, ZeroKnowledgeOn, ZeroKnowledgeWhere, ZeroKnowledgeBelowWhere, CompleteSoundZeroKnowledgeOn, HandsOutNoProof, WithinBudget and the numbers. Not tied: the other definitions of the copied files (SoundOpened, the forms for many proofs and commitments, after an honest commitment, NoTwoOpenings, ExtractsCommittedWeights) and the form with the label shown, which is not copied. ZeroKnowledgeOnBy below is ours, the published text after its first quantifier.
-/
import AsPublished.Bridge.Maps
import AsPublished.MoreStatements
import AsPublished.Cut
import Face.Published
import Face.NamedSimulator

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve0160.Bridge
open AtEveryRequest (Request)
variable (system : VerifiableInference.ArgumentSystem)

/-! ## 1. Soundness and binding -/

theorem soundForWith_iff (extractor : Commitment → QueryLog → Option system.Weights) (claim : system.Weights → List Token → List Token → Prop) (ε : ℕ → ℝ≥0∞) :
    VerifiableInference.SoundForWith system extractor claim ε ↔ SoundForWith (toPublished system) extractor claim ε := by
  unfold VerifiableInference.SoundForWith SoundForWith
  refine forall_congr' fun committerQueries => forall_congr' fun proverQueries => forall_congr' fun State => ?_
  refine Iff.trans ?_ forall_randomized.symm
  refine forall_congr' fun committer => imp_congr (queryBound_randomizedTo _ _).symm ?_
  refine Iff.trans ?_ forall_randomized_family.symm
  refine forall_congr' fun prover => imp_congr (forall_congr' fun state => (queryBound_randomizedTo _ _).symm) ?_
  refine Eq.to_iff (congrArg (· ≤ ε (committerQueries + proverQueries)) (prob_eq_of ?_ ?_))
  · refine randomizedTo_bind_eq (randomizedTo_withQueryLog _) ?_
    rintro ⟨⟨commitment, state⟩, queryLog⟩
    refine randomizedTo_bind_eq rfl ?_
    rintro ⟨prompt, output, proof⟩
    exact randomizedTo_bind_eq (randomizedTo_step _) fun accepted => rfl
  · rintro ⟨extracted, prompt, output, accepted⟩
    exact Iff.rfl

theorem bindsWith_iff (extractor : Commitment → QueryLog → Option system.Weights) (ε : ℕ → ℝ≥0∞) :
    VerifiableInference.BindsWith system extractor ε ↔ BindsWith (toPublished system) extractor ε := by
  unfold VerifiableInference.BindsWith BindsWith
  refine forall_congr' fun committerQueries => forall_congr' fun proverQueries => forall_congr' fun State => ?_
  refine Iff.trans ?_ forall_randomized.symm
  refine forall_congr' fun committer => imp_congr (queryBound_randomizedTo _ _).symm ?_
  refine Iff.trans ?_ forall_randomized_family.symm
  refine forall_congr' fun opener => imp_congr (forall_congr' fun state => (queryBound_randomizedTo _ _).symm) ?_
  refine Eq.to_iff (congrArg (· ≤ ε (committerQueries + proverQueries)) (prob_eq_of ?_ ?_))
  · refine randomizedTo_bind_eq (randomizedTo_withQueryLog _) ?_
    rintro ⟨⟨commitment, state⟩, queryLog⟩
    refine randomizedTo_bind_eq rfl ?_
    rintro ⟨weights, randomness⟩
    exact randomizedTo_bind_eq (randomizedTo_step _) fun recomputed => rfl
  · rintro ⟨extracted, commitment, weights, recomputed⟩
    exact Iff.rfl

/-- **Sound.** -/
theorem sound_iff (ε : ℕ → ℝ≥0∞) : VerifiableInference.Sound system ε ↔ Sound (toPublished system) ε :=
  exists_congr fun extractor => soundForWith_iff system extractor system.IsModelOutput ε

/-- **SoundAndBinding.** -/
theorem soundAndBinding_iff (ε : ℕ → ℝ≥0∞) : VerifiableInference.SoundAndBinding system ε ↔ SoundAndBinding (toPublished system) ε :=
  exists_congr fun extractor =>
    have s := soundForWith_iff system extractor system.IsModelOutput ε
    have b := bindsWith_iff system extractor ε
    ⟨fun h c p S x q => ⟨s.1 (fun c p S x q => (h c p S x q).1) c p S x q, b.1 (fun c p S x q => (h c p S x q).2) c p S x q⟩,
      fun h c p S x q => ⟨s.2 (fun c p S x q => (h c p S x q).1) c p S x q, b.2 (fun c p S x q => (h c p S x q).2) c p S x q⟩⟩

/-! ## 2. Completeness -/

theorem honestRun_eq (weights : system.Weights) (prompt output : List Token) :
    VerifiableInference.Prob (do
        let randomness ← system.sampleCommitmentRandomness
        let commitment ← (system.commit weights randomness).asExperimentStep
        let proof ← system.prove weights randomness prompt output
        (system.verify commitment prompt output proof).asExperimentStep) {accepted | accepted = false} =
    Prob (do
        let randomness ← (toPublished system).sampleCommitmentRandomness
        let commitment ← ((toPublished system).commit weights randomness).toRandomized
        let proof ← (toPublished system).prove weights randomness prompt output
        ((toPublished system).verify commitment prompt output proof).toRandomized) {accepted | accepted = false} :=
  prob_eq_of (randomizedTo_bind_eq rfl fun _ => randomizedTo_bind_eq (randomizedTo_step _) fun _ =>
    randomizedTo_bind_eq rfl fun _ => randomizedTo_step _) fun _ => Iff.rfl

/-- **CompleteOn.** -/
theorem completeOn_iff (domain : system.Weights → List Token → List Token → Prop) (α : ℝ≥0∞) :
    VerifiableInference.CompleteOn system domain α ↔ CompleteOn (toPublished system) domain α :=
  forall_congr' fun weights => forall_congr' fun prompt => forall_congr' fun output =>
    imp_congr Iff.rfl (imp_congr Iff.rfl (Eq.to_iff (congrArg (· ≤ α) (honestRun_eq system weights prompt output))))

/-! ## 3. Zero knowledge -/

/-- The two clauses of all forms, over letters: for every chooser and verifier on one side exactly if on the other. -/
theorem hides_iff {P : Type} (good : Request → Prop) (error : ℕ → ℕ → ℝ≥0∞)
    {real : (Commitment → VerifiableInference.MaliciousVerifier P) → (VerifiableInference.View P → Option Request) → ℕ → Set (VerifiableInference.View P) → ℝ≥0∞}
    {made : (Commitment → VerifiableInference.MaliciousVerifier P) → (VerifiableInference.View P → Option Request) → ℕ → PMF (VerifiableInference.View P)}
    {real' : (Commitment → MaliciousVerifier P) → (View P → Option Request) → ℕ → Set (View P) → ℝ≥0∞}
    {made' : (Commitment → MaliciousVerifier P) → (View P → Option Request) → ℕ → PMF (View P)}
    (hreal : ∀ verifier chooser n event, real' (fun c => verifierTo (verifier c)) chooser n event = real verifier (chooser ∘ viewEquiv P) n (viewEquiv P ⁻¹' event))
    (hmade : ∀ verifier chooser n, made' (fun c => verifierTo (verifier c)) chooser n = (made verifier (chooser ∘ viewEquiv P) n).map (viewEquiv P)) :
    (∀ chooser, (∀ view request, chooser view = some request → good request) → ∀ queries verifier n, (∀ c, (verifier c).QueryBound queries) →
      VerifiableInference.statisticalDistance (real verifier chooser n) (VerifiableInference.eventProbability (made verifier chooser n)) ≤ error queries n ∧
        VerifiableInference.eventProbability (made verifier chooser n) {view | ¬ view.queryLog.Consistent} = 0) ↔
    (∀ chooser, (∀ view request, chooser view = some request → good request) → ∀ queries verifier n, (∀ c, (verifier c).QueryBound queries) →
      statisticalDistance (real' verifier chooser n) (eventProbability (made' verifier chooser n)) ≤ error queries n ∧
        eventProbability (made' verifier chooser n) {view | ¬ view.queryLog.Consistent} = 0) := by
  have key (verifier) (chooser : View P → Option Request) (n) :
      statisticalDistance (real' (fun c => verifierTo (verifier c)) chooser n) (eventProbability (made' (fun c => verifierTo (verifier c)) chooser n)) =
        VerifiableInference.statisticalDistance (real verifier (chooser ∘ viewEquiv P) n) (VerifiableInference.eventProbability (made verifier (chooser ∘ viewEquiv P) n)) ∧
      eventProbability (made' (fun c => verifierTo (verifier c)) chooser n) {view | ¬ view.queryLog.Consistent} =
        VerifiableInference.eventProbability (made verifier (chooser ∘ viewEquiv P) n) {view | ¬ view.queryLog.Consistent} := by
    have m (event) : eventProbability (made' (fun c => verifierTo (verifier c)) chooser n) event =
        VerifiableInference.eventProbability (made verifier (chooser ∘ viewEquiv P) n) (viewEquiv P ⁻¹' event) := by
      rw [hmade]; exact PMF.toOuterMeasure_map_apply _ _ _
    exact ⟨(congrArg₂ statisticalDistance (funext (hreal verifier chooser n)) (funext m)).trans (statisticalDistance_equiv _ _ _), m _⟩
  constructor
  · intro h chooser picks queries verifier n bound
    obtain ⟨verifier, rfl⟩ : ∃ v : Commitment → VerifiableInference.MaliciousVerifier P, verifier = fun c => verifierTo (v c) :=
      ⟨fun c => verifierFrom (verifier c), funext fun c => (verifierTo_from _).symm⟩
    rw [(key verifier chooser n).1, (key verifier chooser n).2]
    exact h _ (fun view => picks _) queries verifier n fun c => (queryBound_verifierTo _ _).1 (bound c)
  · intro h chooser picks queries verifier n bound
    obtain ⟨chooser, rfl⟩ : ∃ k : View P → Option Request, chooser = k ∘ viewEquiv P := ⟨chooser ∘ (viewEquiv P).symm, rfl⟩
    rw [← (key verifier chooser n).1, ← (key verifier chooser n).2]
    exact h chooser (fun view => picks ((viewEquiv P).symm view)) queries _ n fun c => (queryBound_verifierTo _ _).2 (bound c)

/-- The published text of ZeroKnowledgeOn after its first quantifier, so that one simulator can be fixed for several systems. -/
def ZeroKnowledgeOnBy (system : ArgumentSystem) (simulator : Simulator system.PublicParameters system.Proof)
    (domain : system.Weights → List Token → List Token → Prop) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (weights : system.Weights) (chooser : View system.Proof → Option (List Token × List Token)),
    (∀ view prompt output, chooser view = some (prompt, output) → domain weights prompt output ∧ system.IsModelOutput weights prompt output) →
    ∀ (queries : ℕ) (verifier : Commitment → MaliciousVerifier system.Proof) (proofCount : ℕ),
      (∀ commitment, (verifier commitment).QueryBound queries) →
        statisticalDistance (Prob (realExperiment system verifier chooser weights proofCount))
            (eventProbability (simulatedExperiment system simulator verifier chooser weights proofCount)) ≤ ζ queries proofCount
        ∧ eventProbability (simulatedExperiment system simulator verifier chooser weights proofCount) {view | ¬ view.queryLog.Consistent} = 0

theorem zeroKnowledgeOnBy_iff (simulator : VerifiableInference.Simulator system.PublicParameters system.Proof)
    (domain : system.Weights → List Token → List Token → Prop) (ζ : ℕ → ℕ → ℝ≥0∞) :
    VerifiableInference.ZeroKnowledgeOnBy system simulator domain ζ ↔ ZeroKnowledgeOnBy (toPublished system) (simulatorEquiv _ _ simulator) domain ζ :=
  forall_congr' fun weights => by
    have key := hides_iff (fun request => domain weights request.1 request.2 ∧ system.IsModelOutput weights request.1 request.2) ζ
      (real := fun verifier chooser n => VerifiableInference.Prob (VerifiableInference.realExperiment system verifier chooser weights n))
      (made := fun verifier chooser n => VerifiableInference.simulatedExperiment system simulator verifier chooser weights n)
      (real' := fun verifier chooser n => Prob (realExperiment (toPublished system) verifier chooser weights n))
      (made' := fun verifier chooser n => simulatedExperiment (toPublished system) (simulatorEquiv _ _ simulator) verifier chooser weights n)
      (fun verifier chooser n => prob_realExperiment system verifier chooser weights n)
      (fun verifier chooser n => simulatedExperiment_eq system simulator verifier chooser weights n)
    exact ⟨fun h chooser picks => key.1 (fun k p => h k fun v a b => p v (a, b)) chooser fun v r => picks v r.1 r.2,
      fun h chooser picks => key.2 (fun k p => h k fun v a b => p v (a, b)) chooser fun v r => picks v r.1 r.2⟩

/-- **The form at every request.** -/
theorem zeroKnowledgeWhere_iff {Told : Type} (hypothesis : Request → Prop) (told : system.Weights → Request → Told) (error : ℕ → ℕ → ℝ≥0∞) :
    VerifiableInference.AtEveryRequest.ZeroKnowledgeWhere system hypothesis told error ↔ AtEveryRequest.ZeroKnowledgeWhere (toPublished system) hypothesis told error :=
  (toldSimulatorEquiv system.PublicParameters Told system.Proof).exists_congr fun simulator => forall_congr' fun weights =>
    hides_iff hypothesis error
      (real := fun verifier chooser n => VerifiableInference.Prob (VerifiableInference.realExperiment system verifier chooser weights n))
      (made := fun verifier chooser n => VerifiableInference.AtEveryRequest.simulatedExperiment system simulator told verifier chooser weights n)
      (real' := fun verifier chooser n => Prob (realExperiment (toPublished system) verifier chooser weights n))
      (made' := fun verifier chooser n => AtEveryRequest.simulatedExperiment (toPublished system) (toldSimulatorEquiv _ _ _ simulator) told verifier chooser weights n)
      (fun verifier chooser n => prob_realExperiment system verifier chooser weights n)
      (fun verifier chooser n => toldSimulatedExperiment_eq system simulator told verifier chooser weights n)

theorem readTold_steps {Parameters Told Told' P : Type} (simulator : AtEveryRequest.Simulator Parameters Told P) (read : Told' → Told) (told : Request → Told')
    (chooser : View P → Option Request) (verifier : MaliciousVerifier P) (remaining : ℕ) (view : View P) (state : simulator.State) :
    AtEveryRequest.simulatedSteps ⟨simulator.State, simulator.start, simulator.answerQuery, fun s r t => simulator.simulateProof s r (read t)⟩ told chooser verifier remaining view state =
      AtEveryRequest.simulatedSteps simulator (fun r => read (told r)) chooser verifier remaining view state := by
  induction verifier generalizing remaining view state with
  | stop => rfl
  | query input next ih => exact congrArg (PMF.bind _) (funext fun a : Digest × simulator.State => ih a.1 _ _ _)
  | sample bound next ih => exact congrArg (PMF.bind _) (funext fun draw => ih draw _ _ _)
  | requestProof next ih =>
      cases remaining with
      | zero => rfl
      | succ remaining =>
          simp only [AtEveryRequest.simulatedSteps]
          cases chooser view with
          | none => rfl
          | some request => exact congrArg (PMF.bind _) (funext fun a : P × simulator.State => ih request a.1 _ _ _)

/-- A simulator that is told more can read off what it needs. -/
theorem zeroKnowledgeWhere_read {Told Told' : Type} {system : ArgumentSystem} {hypothesis : Request → Prop} {told : system.Weights → Request → Told'}
    {error : ℕ → ℕ → ℝ≥0∞} (read : Told' → Told) (h : AtEveryRequest.ZeroKnowledgeWhere system hypothesis (fun w r => read (told w r)) error) :
    AtEveryRequest.ZeroKnowledgeWhere system hypothesis told error := by
  obtain ⟨simulator, hides⟩ := h
  refine ⟨⟨simulator.State, simulator.start, simulator.answerQuery, fun s r t => simulator.simulateProof s r (read t)⟩, fun weights chooser picks queries verifier n bound => ?_⟩
  have e : AtEveryRequest.simulatedExperiment system ⟨simulator.State, simulator.start, simulator.answerQuery, fun s r t => simulator.simulateProof s r (read t)⟩ told verifier chooser weights n =
      AtEveryRequest.simulatedExperiment system simulator (fun w r => read (told w r)) verifier chooser weights n :=
    congrArg (PMF.bind _) (funext fun a : Commitment × simulator.State => readTold_steps simulator read (told weights) chooser _ _ _ _)
  rw [e]
  exact hides weights chooser picks queries verifier n bound

/-! ## 4. The fifth and the sixth -/

/-- **HandsOutNoProof**: the quotation in Face/Published against the cut text. -/
theorem handsOutNoProof_iff (unserved : system.Weights → Request → Prop) (isNoProof : system.Proof → Prop) :
    VerifiableInference.HandsOutNoProof system unserved isNoProof ↔ HandsOutNoProof (toPublished system) unserved isNoProof :=
  forall_congr' fun weights => forall_congr' fun randomness => forall_congr' fun request => forall_congr' fun hash => forall_congr' fun form =>
    imp_congr Iff.rfl (imp_congr (Eq.to_iff (congrArg (fun law : PMF system.Proof => law form ≠ 0)
      (run_randomizedTo hash (system.prove weights randomness request.1 request.2)).symm)) Iff.rfl)

/-- **WithinBudget.** -/
theorem withinBudget_iff (budget : ℕ) :
    VerifiableInference.AtEveryRequest.WithinBudget system budget ↔ AtEveryRequest.WithinBudget (toPublished system) budget :=
  exists_congr fun _ => exists_congr fun committing => exists_congr fun _ => and_congr Iff.rfl (and_congr (queryBound_randomizedTo _ _).symm
    (and_congr (forall_congr' fun weights => forall_congr' fun randomness => (queryBound_randomizedTo _ _).symm.trans
        (Eq.to_iff (congrArg (·.QueryBound committing) (randomizedTo_step (system.commit weights randomness)))))
      (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => (queryBound_randomizedTo _ _).symm)))

omit system in
theorem prob_le_one {α : Type} (experiment : RandomizedAlgorithm α) (event : Set α) : Prob experiment event ≤ 1 := by
  have : MeasureTheory.IsProbabilityMeasure uniformHash := by unfold uniformHash; infer_instance
  refine (MeasureTheory.lintegral_mono fun hash => ?_).trans (MeasureTheory.lintegral_one.trans MeasureTheory.measure_univ).le
  refine (MeasureTheory.measure_mono (Set.subset_univ event)).trans ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le

omit system in
/-- A larger error may stand for a smaller one; where it is 1 or more it holds of itself. -/
theorem sound_upTo {system : ArgumentSystem} {ε ε' : ℕ → ℝ≥0∞} (under : ∀ q, ε' q < 1 → ε q ≤ ε' q) :
    (Sound system ε → Sound system ε') ∧ (SoundAndBinding system ε → SoundAndBinding system ε') :=
  have step {α : Type} {x : RandomizedAlgorithm α} {event q} (h : Prob x event ≤ ε q) : Prob x event ≤ ε' q :=
    (lt_or_ge (ε' q) 1).elim (fun small => h.trans (under q small)) (prob_le_one x event).trans
  ⟨fun ⟨e, h⟩ => ⟨e, fun c p S x q y r => step (h c p S x q y r)⟩,
    fun ⟨e, h⟩ => ⟨e, fun c p S x q => ⟨fun y r => step ((h c p S x q).1 y r), fun y r => step ((h c p S x q).2 y r)⟩⟩⟩

end FlashProve0160.Bridge
