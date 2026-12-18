-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedGamesRunning.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Page.PublishedGamesRunning
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.sameSimulatorGivesIndistinguishability : Prop :=
  ∀
    {Keys Published Instance Proof : Type}
    (Z Z' : StatefulProver Keys Published Instance Proof)
    (index simulator N) (ζ : (t t' k : ℕ) → ℝ≥0∞),
    let δ t t' k := 2 * ζ t t' k
    Z.IsZeroKnowledge index simulator N ζ →
    Z'.IsZeroKnowledge index simulator N ζ →
      Z.IsIndistinguishableFrom Z' index N δ

def Stated.secretSeedsPreserveZeroKnowledge : Prop :=
  ∀ {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (F : SeedFormat) (idle : Set Instance),
    let Z' := Z.withSecretSeeds F idle
    (∀ hash keys secrets schedule,
      Z'.possibleRuns hash keys (secrets, schedule) ⊆
        Z.possibleRuns hash keys secrets) ∧
    ∀ index simulator N (ζ : (t t' k : ℕ) → ℝ≥0∞) (a b c : ℕ)
        (active : ℕ∞),
      let ζ' (t t' k : ℕ) : ℝ≥0∞ :=
        let m := (min ↑k active).toNat
        let q := t + t' + c + (a + 2) + m * (b + 2)
        let d := 1024 + 16 * m
        ζ t t' k + ((q + d) * d + 65 : ℕ) / 2 ^ 256
      Z.IsZeroKnowledge index simulator N ζ →
      index.toRandomized.QueryBound c →
      Z.QueryBound a b → Z.WorksAtMost idle active →
      Z'.IsZeroKnowledge index simulator N ζ'

def Stated.mixingPreservesZeroKnowledge : Prop :=
  ∀
    {Keys Published Instance Proof : Type} {m : ℕ}
    (Z : Fin (m + 1) → StatefulProver Keys Published Instance Proof),
    let Z' := StatefulProver.mixed Z
    (∀ hash keys (secrets : ∀ i, (Z i).Secrets),
      Z'.possibleRuns hash keys secrets ⊆
        ⋃ i, (Z i).possibleRuns hash keys (secrets i)) ∧
    (∀ a b, (∀ i, (Z i).QueryBound a b) → Z'.QueryBound a b) ∧
    (∀ idle (active : ℕ), (∀ i, (Z i).WorksAtMost idle active) →
      Z'.WorksAtMost idle active) ∧
    ∀ index simulator N ζ,
      (∀ i, (Z i).IsZeroKnowledge index simulator N ζ) →
      Z'.IsZeroKnowledge index simulator N ζ

def Stated.abortingAndPrecomputingPreserveZeroKnowledge : Prop :=
  ∀
    {Keys Published Instance Proof : Type},
    (∃ lift : StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Option Instance) (Option Proof),
      ∀ (Z : StatefulProver Keys Published Instance Proof) (N a b : ℕ),
      let Follows (Z' : StatefulProver Keys Published
            (Option Instance) (Option Proof))
          (own : Z'.Secrets → Z.Secrets) : Prop :=
        (let shown (step : Option Instance × Option Proof) : Bool :=
          step ≠ (none, none)
        ∀ hash keys secrets published steps,
          (published, steps) ∈ Z'.possibleRuns hash keys secrets →
          ∃ disclosed,
            (published, disclosed) ∈ Z.possibleRuns hash keys (own secrets) ∧
            steps.filter shown = disclosed.map (Prod.map some some)) ∧
        (Z.QueryBound a b → Z'.QueryBound a b) ∧
        ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞) N',
          let ζ' t t' k := ζ t t' (min k N)
          Z.IsZeroKnowledge index simulator N ζ →
          Z'.IsZeroKnowledge index (lift simulator) N' ζ'
      Follows (Z.aborting N b) id ∧ Follows (Z.precomputing N) id) ∧
    ∀ (α : Type) (A : RandomizedAlgorithm α) hash result (numbers : List ℕ),
      let coins (i : ℕ) := numbers.getD i 0
      (result, numbers) ∈ (A.withDraws.run hash).support →
      (A.withCoins coins).evaluate hash = result

def Stated.onlyRenewalStepsChangeProverStates : Prop :=
    let Keeps {Keys Published Instance Proof : Type}
        (Z : StatefulProver Keys Published Instance Proof)
        (outside : Set Instance) : Prop :=
      ∀ hash keys state, ∀ x ∉ outside, ∀ u proof next, (proof, next) ∈
        ((Z.prove keys state x u).run hash).support → next = state
    (∀ (P : HolographicProtocol) (R : IndexedRelation) (spec : R.Spec)
        model constraints request provers join bound,
      let prover :
          (P.compileBatches spec model constraints request).Prover :=
        P.argumentProver provers join
      let Z := prover.stateful bound
      Keeps Z {none} ∧ (∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
      ∀ b, prover.QueryBound b → Z.QueryBound (2 * b) b) ∧
    (∀ (P : HolographicProtocol) IsValid provers bound secrets,
      let Z := P.batchProver IsValid provers bound secrets
      Keeps Z {none} ∧ ∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
    ∀ n (P : Fin n → HolographicProtocol) IsValid bound J secrets,
      let Z := jointProver P IsValid bound J secrets
      Keeps Z {x | let ⟨_, step⟩ := x; step = none} ∧
      ∀ keys state i p disclosed disclosed' u,
        discard (Z.prove keys state ⟨i, some (p, disclosed)⟩ u) =
          discard (Z.prove keys state ⟨i, some (p, disclosed')⟩ u)

def Stated.publishedBoundEnforcingProversAreZeroKnowledge : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ x ∈ P.provers,
      let Z := P.iop.boundEnforcingProver P.IsCorrectlyScored x.provers chosen
        .univ
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ own batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (own, batches) →
          P.iop.InstructionsPass chosen own.val hash keys published
            instructions) ∧
      let Hidden steps ζ := ∀ instructions, (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator instructions ζ
      HoldsWithBatchErrors Hidden chosen.links

def Stated.delayedDisclosurePreservesProofs : Prop :=
  ∀
    {Keys Published X Proof Common Item Common' Own : Type}
    (Z : StatefulProver Keys Published X Proof)
    (read : X → Divided Common Item) (split : Proof → Divided Common' Own)
    (steps : ℕ),
    let Z' := Z.disclosingLater read split steps
    (∀ a b, Z.QueryBound a b → Z'.QueryBound a b) ∧
    let provingStep : (Common × ℕ ⊕ ℕ × Item) × (Option Common' × List Own) →
        Option (Common × Option Common' × List Own)
      | (.inl (common, _), answer) => some (common, answer)
      | (.inr _, _) => none
    let undisclosed : X × Proof → Common × Option Common' × List Own
      | (x, proof) => ((read x).common, some (split proof).common,
        (split proof).items.drop (read x).items.length)
    ∀ hash keys t' k (session : Z'.Session t' k),
    ∀ view ∈ ((session.real keys).run hash).support,
    ∃ early : Z.Session t' steps,
      (let (secrets, _) := session.secrets; early.secrets = secrets) ∧
    ∃ all ∈ ((early.real keys).run hash).support, view.key = all.key ∧
      view.proofs.filterMap provingStep = all.proofs.map undisclosed ∧
      ∀ i item answer, (.inr (i, item), answer) ∈ view.proofs →
        ∃ x proof, all.proofs[i]? = some (x, proof) ∧
          item ∈ (read x).items ∧ let (_, own) := answer; own =
            (((read x).items.zip (split proof).items).lookup item).toList

def Stated.refusalsPreserveZeroKnowledge : Prop :=
  ∀
    {Keys Published Instance Proof Note : Type}
    (note : Published → List (Instance × Proof) → Instance →
      DeterministicAlgorithm Note) (c : ℕ)
    (few : ∀ published proved x,
      (note published proved x).toRandomized.QueryBound c),
    ∃ lift : StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Instance × Bool) (Proof ⊕ Note),
      ∀ (Z : StatefulProver Keys Published Instance Proof) (N : ℕ),
      let Z' := Z.testing N note
      (∀ secrets earlier x u,
        ∃! decision, Z'.Admits secrets earlier (x, decision) u) ∧
      (let withProof :
            (Instance × Bool) × (Proof ⊕ Note) → Option (Instance × Proof)
          | ((x, _), .inl proof) => some (x, proof)
          | (_, .inr _) => none
      ∀ hash keys secrets published steps,
        (published, steps) ∈ Z'.possibleRuns hash keys secrets →
        let proved := steps.filterMap withProof
        (∀ x decision answer, ((x, decision), answer) ∈ steps →
          answer.isLeft = decision) ∧
        (published, proved) ∈ Z.possibleRuns hash keys secrets ∧
        proved.length ≤ N) ∧
      (∀ a b, Z.QueryBound a b → Z'.QueryBound a (max b c)) ∧
      ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞) N',
        let ζ' t t' k := ζ t (t' + c * k) (min k N)
        Z.IsZeroKnowledge index simulator N ζ →
        Z'.IsZeroKnowledge index (lift simulator) N' ζ'

def Stated.missingProofsAreRejected : Prop :=
    (∀ (P : HolographicProtocol) hash r,
      (∀ C C' (proof : P.Proof) opening, proof.strings.batch = [] →
        (decides (P.checkAll C C' r proof opening)).evaluate hash = false) ∧
      ∀ p key cm cm' (proof : RequestProof), proof.batch = [] →
        (P.verifyRequest p key cm cm' r proof).evaluate hash = false) ∧
    ∀ claim (P : ExplicitProtocol claim) shapes, P.FormsBatches shapes →
    ∀ IsValid provers bound secrets x earlier p
        (kept : List (ℕ × ProofRequest)),
      let Z := P.iop.batchProver IsValid provers bound secrets
      let (slots, _) := kept.unzip
      bound.Admits earlier (some (p, kept)) → slots.Nodup →
      (∀ item ∈ kept, ∃ batch, Z.Admits x earlier (some (p, [item])) batch) →
      ∃ batch, Z.Admits x earlier (some (p, kept)) batch

def Stated.fewInstancesLeakLittle : Prop :=
  ∀ {Keys Published Instance Proof : Type} {l : ℕ}
    (Z : Fin (l + 1) → StatefulProver Keys Published Instance Proof)
    (index simulator N) (ζ : (t t' k : ℕ) → ℝ≥0∞)
    (hidden : ∀ i, (Z i).IsZeroKnowledge index simulator N ζ)
    (t t' k m : ℕ) (adversary : Keys → Bounded t
      {x : ∀ i, (Z i).Session t' (min k N) //
        (∀ i, (x i).verifier = (x 0).verifier ∧
          (x i).proofs = (x 0).proofs) ∧
        ∀ view, {y | ∃ i, (x i).nextInstance view = y}.ncard ≤ m})
    (guess : Keys → (Published → InstanceVerifier Instance Proof) →
      InstanceView Published Instance Proof → Fin (l + 1)),
    let game (i : Fin (l + 1)) : RandomizedAlgorithm Prop := do
      let some (keys, x) ← afterIndexer index adversary | pure False
      let view ← (x.val i).real keys
      pure (guess keys (x.val i).verifier view = i)
    (∑ i, Prob (game i) {won | won}) / (l + 1) ≤
      m ^ k / (l + 1) + ζ t t' k

end Statements
