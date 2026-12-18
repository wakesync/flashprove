-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Running.lean. -/
import Statements.Surface.Running

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.sameSimulatorGivesIndistinguishability : Prop :=
  ∀ {Keys Published Instance Proof ι : Type}
    (Z : ι → StatefulProver Keys Published Instance Proof)
    (index simulator) (ζ : (t t' k : ℕ) → ℝ≥0∞),
    let δ t t' k := 2 * ζ t t' k
    (∀ i, (Z i).IsZeroKnowledge index simulator ζ) →
      AreIndistinguishable Z index δ

def New.fewInstancesLeakLittle : Prop :=
  ∀ {Keys Published Instance Proof : Type} {l : ℕ}
    (Z : Fin (l + 1) → StatefulProver Keys Published Instance Proof)
    (index simulator) (ζ : (t t' k : ℕ) → ℝ≥0∞)
    (hidden : ∀ i, (Z i).IsZeroKnowledge index simulator ζ)
    (t t' k m : ℕ) (positive : 0 < m)
    (adversary : MaliciousVerifier Keys (∀ i, (Z i).Secrets) Published
      ((Fin (l + 1) → Instance) × ∀ i, (Z i).Witness) (Instance × Proof)
      (Fin (l + 1)) t t' k),
    let game i := (StatefulProver.hiddenAmong Z m i).realGame index adversary
    (∑ i, Prob (game i) {some i}) / (l + 1) ≤
      m ^ k / (l + 1) + ζ t t' k

def New.secretSeedsPreserveZeroKnowledge : Prop :=
  ∀ {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (F : SeedFormat) (idle : Set Instance),
    let Z' := Z.withSecretSeeds F idle
    (∀ hash keys secrets schedule,
      Z'.possibleRuns hash keys (secrets, schedule) ⊆
        Z.possibleRuns hash keys secrets) ∧
    ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞) (a b c : ℕ) (active : ℕ∞),
      let ζ' (t t' k : ℕ) : ℝ≥0∞ :=
        let m := (min ↑k active).toNat
        let q := t + t' + c + (a + 2) + m * (b + 2)
        let d := 1024 + 16 * m
        ζ t t' k + ((q + d) * d + 65 : ℕ) / 2 ^ 256
      Z.IsZeroKnowledge index simulator ζ →
      index.toRandomized.QueryBound c →
      Z.QueryBound a b → Z.WorksAtMost idle active →
      Z'.IsZeroKnowledge index simulator ζ'

def New.mixingPreservesZeroKnowledge : Prop :=
  ∀ {Keys Published Instance Proof : Type} {m : ℕ}
    (Z : Fin (m + 1) → StatefulProver Keys Published Instance Proof),
    let Z' := StatefulProver.mixed Z
    (∀ hash keys (secrets : ∀ i, (Z i).Secrets),
      Z'.possibleRuns hash keys secrets ⊆
        ⋃ i, (Z i).possibleRuns hash keys (secrets i)) ∧
    (∀ a b, (∀ i, (Z i).QueryBound a b) → Z'.QueryBound a b) ∧
    (∀ idle (active : ℕ), (∀ i, (Z i).WorksAtMost idle active) →
      Z'.WorksAtMost idle active) ∧
    ∀ index simulator ζ,
      (∀ i, (Z i).IsZeroKnowledge index simulator ζ) →
      Z'.IsZeroKnowledge index simulator ζ

def New.abortingAndPrecomputingPreserveZeroKnowledge : Prop :=
  ∀ {Keys Published Instance Proof : Type},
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
        ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞),
          let ζ' t t' k := ζ t t' (min k N)
          Z.IsZeroKnowledge index simulator ζ →
          Z'.IsZeroKnowledge index (lift simulator) ζ'
      Follows (Z.aborting N b) id ∧ Follows (Z.precomputing N) id) ∧
    ∀ (α : Type) (A : RandomizedAlgorithm α) hash result (numbers : List ℕ),
      let coins (i : ℕ) := numbers.getD i 0
      (result, numbers) ∈ (A.withDraws.run hash).support →
      (A.withCoins coins).evaluate hash = result

def New.refusalsPreserveZeroKnowledge : Prop :=
  ∀ {Keys Published Instance Proof Note : Type}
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
      ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞),
        let ζ' t t' k := ζ t (t' + c * k) (min k N)
        Z.IsZeroKnowledge index simulator ζ →
        Z'.IsZeroKnowledge index (lift simulator) ζ'

def New.delayedDisclosurePreservesProofs : Prop :=
  ∀ {Keys Published X Proof Common Item Common' Own : Type}
    (Z : StatefulProver Keys Published X Proof)
    (read : X → Divided Common Item) (split : Proof → Divided Common' Own)
    (steps : ℕ),
    let Z' := Z.disclosingLater read split steps
    ((∀ a b, Z.QueryBound a b → Z'.QueryBound a b) ∧
      Z'.WorksAtMost (.range .inr) steps) ∧
    let provingStep : (Common × ℕ ⊕ ℕ × Item) × (Option Common' × List Own) →
        Option (Common × Option Common' × List Own)
      | (.inl (common, _), answer) => some (common, answer)
      | (.inr _, _) => none
    let undisclosed : X × Proof → Common × Option Common' × List Own
      | (x, proof) => ((read x).common, some (split proof).common,
        (split proof).items.drop (read x).items.length)
    ∀ hash keys secrets named published later,
      (published, later) ∈ Z'.possibleRuns hash keys (secrets, named) →
    ∃ early, (published, early) ∈ Z.possibleRuns hash keys secrets ∧
      later.filterMap provingStep = early.map undisclosed ∧
      ∀ i item common own, (.inr (i, item), common, own) ∈ later →
        ∃ x proof, early[i]? = some (x, proof) ∧
          item ∈ (read x).items ∧ own =
            (((read x).items.zip (split proof).items).lookup item).toList

end Statements.Surface
