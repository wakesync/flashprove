-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Testing
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.refusedRequestsGetNoProof : Prop :=
    (∃ lift : ∀ {Keys Published Instance Proof Note : Type},
        (Published → List (Instance × Proof) → Instance →
          DeterministicAlgorithm Note) →
        StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Instance × Bool) (Proof ⊕ Note),
      ∀ (Parameters : Type)
        (Keys Published Instance Proof Note : Parameters → Type)
        (Z : ∀ pp, StatefulProver
          (Keys pp) (Published pp) (Instance pp) (Proof pp))
        (N : Parameters → ℕ) (note : ∀ pp, Published pp →
          List (Instance pp × Proof pp) → Instance pp →
          DeterministicAlgorithm (Note pp)) (c : ℕ),
      (∀ pp published proved x,
        (note pp published proved x).toRandomized.QueryBound c) →
      let Z' pp := (Z pp).testing (N pp) (note pp)
      (∀ pp secrets earlier x u,
        ∃! verdict, (Z' pp).Admits secrets earlier (x, verdict) u) ∧
      (∀ pp, (∀ hash keys secrets published steps,
          (published, steps) ∈ (Z' pp).possibleRuns hash keys secrets →
          let proved := steps.filterMap fun ((x, _), answer) =>
            answer.getLeft?.map (x, ·)
          (∀ x verdict answer, ((x, verdict), answer) ∈ steps →
            answer.isLeft = verdict) ∧
          (published, proved) ∈ (Z pp).possibleRuns hash keys secrets ∧
          proved.length ≤ N pp) ∧
        ∀ a b, (Z pp).QueryBound a b → (Z' pp).QueryBound a (max b c)) ∧
      ∀ index simulator ζ M instances, (∀ pp, N pp ≤ M) →
        StatefulProver.ZeroKnowledge index Z simulator N ζ →
        StatefulProver.ZeroKnowledge index Z'
          (fun pp => lift (note pp) (simulator pp)) instances
          fun n k => ζ (n + c * k) (min k M)) ∧
    (∀ (P : HolographicProtocol) hash r,
      (∀ C C' (proof : P.Proof) opening, proof.strings.batch = [] →
        (decides (P.checkAll C C' r proof opening)).evaluate hash = false) ∧
      ∀ p key cm cm' (proof : RequestProof), proof.batch = [] →
        (P.verifyRequest p key cm cm' r proof).evaluate hash = false) ∧
    ∀ (pp : SeparatedParameters flashProveChecker flashProveTranslator)
      IsValid H bound secrets x earlier p (kept : List (ℕ × ProofRequest)),
      let Z := pp.translated.batchProver IsValid H bound secrets
      bound.Admits earlier (some (p, kept)) →
      (kept.map fun (slot, _) => slot).Nodup →
      (∀ item ∈ kept, ∃ batch, Z.Admits x earlier (some (p, [item])) batch) →
      ∃ batch, Z.Admits x earlier (some (p, kept)) batch

end Statements
