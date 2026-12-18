-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Testing
import Proofs.Further.MalformedTesting
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Refused instances get no proof and reveal only the refusal, and requests that are admitted alone are admitted together.** There is a map $\mathcal S \mapsto \mathcal S'$ on simulators (`StatefulSimulator`), which may depend on an algorithm for refusal notes, such that the following holds. Let $Z$ be a family of provers with a state, with a number $N$ and an algorithm for refusal notes for each value of the parameters. Let each refusal note need at most $c$ hash queries, and let $Z'$ be the family of their testing provers (`StatefulProver.testing`).
For all secrets and after any earlier instances, $Z'$ admits each instance of $Z$ and each witness with exactly one proving decision.
In a possible execution of $Z'$ (`StatefulProver.possibleRuns`), an instance is answered with a proof if and only if its proving decision is true. These instances, with their proofs, form a possible execution of $Z$ at the same hash function, keys and secrets. It has at most $N$ proofs. If $Z$ has the query bounds $a$ and $b$, then $Z'$ has the query bounds $a$ and $\max(b, c)$ (`StatefulProver.QueryBound`).
Let $Z$ have zero knowledge by simulators $\mathcal S$ for $N$ proofs with error $\zeta$ (`StatefulProver.ZeroKnowledge`), and let $M$ be an upper bound of all numbers $N$. Then $Z'$ has zero knowledge by the simulators $\mathcal S'$, for the same indexers and any number of instances. Its error at $n$ hash queries and $k$ instances is $\zeta(n + c k, \min(k, M))$.
Apart from this, take any IOP. At every hash function, a proof whose batch string is empty doesn't pass the full request check (`HolographicProtocol.checkAll`) and is rejected by the verifier of a request (`HolographicProtocol.verifyRequest`), whatever its other strings are.
Take separated parameters (`SeparatedParameters`) for FlashProve's validity checker and translator, and a batch prover for their translated protocol (`KeyedIOP.batchProver`), with any condition for valid requests. Fix secrets, earlier proving steps after which the chosen proof bound admits a batch (`ChosenProofBound.Admits`), and a batch layout. Take requests at different slots, each of which is the only disclosed request of some admitted batch at this batch layout. Then some admitted batch at this batch layout discloses all of them. -/
theorem refusedRequestsGetNoProof :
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
    ∀ (pp : SeparatedParameters validityChecker.core translator.core)
      IsValid H bound secrets x earlier p (kept : List (ℕ × ProofRequest)),
      let Z := pp.translated.batchProver IsValid H bound secrets
      bound.Admits earlier (some (p, kept)) →
      (kept.map fun (slot, _) => slot).Nodup →
      (∀ item ∈ kept, ∃ batch, Z.Admits x earlier (some (p, [item])) batch) →
      ∃ batch, Z.Admits x earlier (some (p, kept)) batch := by
  with_reducible_and_instances exact @Proved.refusedRequestsGetNoProof

end Statements
