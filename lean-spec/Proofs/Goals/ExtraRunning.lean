-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Fixed
import Statements.Code.FlashProveInterpreter
import Statements.Running
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.secretSeedsPreserveGuarantees : Prop :=
  ∀ {Parameters : Type}
    {Keys Published Instance Proof : Parameters → Type}
    (Z : ∀ pp, StatefulProver
      (Keys pp) (Published pp) (Instance pp) (Proof pp))
    (F : SeedFormat) (idle : ∀ pp, Set (Instance pp)),
    let Z' pp := (Z pp).withSecretSeeds F (idle pp)
    (∀ pp hash keys secrets K, (Z' pp).possibleRuns hash keys (secrets, K) ⊆
      (Z pp).possibleRuns hash keys secrets) ∧
    ∀ index simulator N ζ (a b c : ℕ) (t : ℕ∞),
      StatefulProver.ZeroKnowledge index Z simulator N ζ →
      (∀ pp, (Z pp).QueryBound a b ∧ (Z pp).WorksAtMost (idle pp) t ∧
        (index pp).toRandomized.QueryBound c) →
      StatefulProver.ZeroKnowledge index Z' simulator N fun n k =>
        let m := (min ↑k t).toNat
        let q := n + c + (a + 2) + m * (b + 2)
        let r := 1024 + 16 * m
        ζ n k + ((q + r) * r + 65 : ℕ) / 2 ^ 256

def Goal.mixingPreservesGuarantees : Prop :=
  ∀ {Parameters : Type}
    {Keys Published Instance Proof : Parameters → Type}
    (m : Parameters → ℕ) (Z : ∀ pp, Fin (m pp + 1) → StatefulProver
      (Keys pp) (Published pp) (Instance pp) (Proof pp)),
    let Z' pp := StatefulProver.mixed (Z pp)
    (∀ pp, (∀ hash keys (secrets : ∀ i, (Z pp i).Secrets),
        (Z' pp).possibleRuns hash keys secrets ⊆
        ⋃ i, (Z pp i).possibleRuns hash keys (secrets i)) ∧
      ∀ a b, (∀ i, (Z pp i).QueryBound a b) → (Z' pp).QueryBound a b) ∧
    ∀ (index : ∀ pp, DeterministicAlgorithm (Option (Keys pp)))
        (simulator : ∀ pp, StatefulSimulator
          (Keys pp) (Published pp) (Instance pp) (Proof pp))
        (N : Parameters → ℕ) ζ,
      StatefulProver.ZeroKnowledge
        (Parameters := Σ pp, Fin (m pp + 1)) 
        (Keys := fun ⟨pp, _⟩ => Keys pp)
          (Published := fun ⟨pp, _⟩ => Published pp)
        (Instance := fun ⟨pp, _⟩ => Instance pp)
          (Proof := fun ⟨pp, _⟩ => Proof pp)
        (fun ⟨pp, _⟩ => index pp) (fun ⟨pp, i⟩ => Z pp i)
        (fun ⟨pp, _⟩ => simulator pp) (fun ⟨pp, _⟩ => N pp) ζ →
      StatefulProver.ZeroKnowledge index Z' simulator N ζ

def Goal.abortingAndPrecomputingPreserveGuarantees : Prop :=
    (∃ lift : ∀ {Keys Published Instance Proof : Type},
        StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Option Instance) (Option Proof),
      ∀ (Parameters : Type)
        (Keys Published Instance Proof : Parameters → Type)
        (Z : ∀ pp, StatefulProver
          (Keys pp) (Published pp) (Instance pp) (Proof pp))
        (N : Parameters → ℕ) (a b : ℕ),
      let Follows (Z' : ∀ pp, StatefulProver (Keys pp) (Published pp)
            (Option (Instance pp)) (Option (Proof pp)))
          (own : ∀ pp, (Z' pp).Secrets → (Z pp).Secrets) : Prop :=
        (∀ pp, (∀ hash keys secrets published steps,
            (published, steps) ∈ (Z' pp).possibleRuns hash keys secrets →
            ∃ disclosed, (published, disclosed) ∈
                (Z pp).possibleRuns hash keys (own pp secrets) ∧
              steps.filter (· ≠ (none, none)) =
                disclosed.map (Prod.map some some)) ∧
          ((Z pp).QueryBound a b → (Z' pp).QueryBound a b)) ∧
        ∀ index simulator ζ M steps, (∀ pp, N pp ≤ M) →
          StatefulProver.ZeroKnowledge index Z simulator N ζ →
          StatefulProver.ZeroKnowledge index Z'
            (fun pp => lift (simulator pp)) steps fun n k => ζ n (min k M)
      Follows (fun pp => (Z pp).aborting (N pp) b) (fun _ => id) ∧
        Follows (fun pp => (Z pp).precomputing (N pp)) fun _ => id) ∧
    ∀ (α : Type) (A : RandomizedAlgorithm α) hash result numbers,
      (result, numbers) ∈ (A.withDraws.run hash).support →
      (A.withCoins (numbers.getD · 0)).evaluate hash = result

def Goal.specifiedProversCanPrecompute [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
    let CanPrecompute {Keys Published Instance Proof : Type}
        (Z : StatefulProver Keys Published Instance Proof)
        (renewals : Set Instance) : Prop :=
      Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash keys state, ∀ x ∉ renewals, ∀ u proof next, (proof, next) ∈
        ((Z.prove keys state x u).run hash).support → next = state
    (∀ (pp : SeparatedProverParameters K T) secrets,
      ∀ provider ∈ pp.toSeparatedParameters.providers pp.proverDescription
          secrets,
        CanPrecompute provider.stateful ∅) ∧
    (∀ (pp : BatchProverParameters K T) secrets, ∀ Z ∈ pp.batchProvers secrets,
      CanPrecompute Z {none}) ∧
    (∀ D (I : KeyedIOP D) IsValid H bound secrets Admits,
      let Z := { I.batchProver IsValid H bound secrets with Admits }
      (Z.QueryBound (2 ^ 66) (2 ^ 55) → CanPrecompute Z {none}) ∧
      ∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
    ∀ z : SharedParameters K T, z.index.toRandomized.QueryBound (2 ^ 71) ∧
      ∀ secrets, ∀ J ∈ z.provers secrets,
        let Z := z.batchProver J secrets
        CanPrecompute Z {x | let ⟨_, step⟩ := x; step = none} ∧
        ∀ keys state i p disclosed disclosed' u,
          discard (Z.prove keys state ⟨i, some (p, disclosed)⟩ u) =
            discard (Z.prove keys state ⟨i, some (p, disclosed')⟩ u)

end Statements
