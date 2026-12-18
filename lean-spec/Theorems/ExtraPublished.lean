-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Running
import Proofs.Extra.PublicMasters
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Possible executions and zero knowledge with published reference weights.** Let $Z$ be the prover of a translated system (`KeyedSystem.prover`), for any provers, set of secrets and provability conditions. Take published randomness (`PublishedRandomness`) for each reference weight set. Let $Z'$ be the same prover, except that the algorithm for the commit output of each reference weight set is executed with its published randomness (`PublishedRandomness.run`).
At every hash function, keys and secrets, the possible executions of $Z'$ are possible executions of $Z$ (`StatefulProver.possibleRuns`). If $Z$ has the query bounds $a$ and $b$ (`StatefulProver.QueryBound`), then $Z'$ has the query bounds $a$ and $b + 2^{45}$.
Take a multi-protocol system (`MultiProtocolSystem`) on FlashProve's checkers and translators, and two sets of secrets with provability conditions and specified provers (`SystemTranslator`). The first set also has specified provers whose algorithms that draw the encoding provers of the reference weight sets (`KeyedSystem.Provers`) are those of the second.
There are simulators such that the following holds. Each may depend on such a system and, for each reference weight set, on a secret, published randomness and an algorithm that draws its encoding prover.
Let $N \le 2^{16}$. Take a family of systems with specified provers, and with a secret and published randomness for each reference weight set. Let each system of the family meet the following conditions.

- It has at most $16$ batch provers and judge models together.
- The verifier description, the prover description and the chosen number of link proofs of each judge model pass FlashProve's check together with all same-weights descriptions (`checkJudgeBesideSameWeights`).
- Of the batch labels of a same-weights proof and of a judge model, neither is a prefix of the other.
- All secrets in its set have the given secrets for the reference weight sets.
- The chosen numbers of link proofs, each plus $1$, sum to at most $N$ over its batch provers and judge models.

Then the provers $Z'$ have zero knowledge (`StatefulProver.ZeroKnowledge`) within $t$ proving steps (`StepCount`) and $2^{64}$ hash queries, with error $(N + 1)\, t / 2^{156}$. -/
theorem publishedReferencesKeepRunsAndHide :
    let prover (z : KeyedSystem) (H : z.Provers) secrets Provable
        (coins : Fin z.references → PublishedRandomness) :=
      z.prover H secrets Provable fun j => (coins j).run
    (∀ (z : KeyedSystem) H secrets Provable coins,
      let Z := z.prover H secrets Provable
      let Z' := prover z H secrets Provable coins
      (∀ hash keys x, Z'.possibleRuns hash keys x ⊆ Z.possibleRuns hash keys
          x) ∧
      ∀ a b, Z.QueryBound a b → Z'.QueryBound a (b + 2 ^ 45)) ∧
    let Systems := MultiProtocolSystem translator.systemTools
      validityChecker.compatibility
    let provers := translator.system.provers
    (∀ (z : Systems) secrets Provable secrets' Provable',
      (provers z secrets Provable).Nonempty →
          ∀ H' ∈ provers z secrets' Provable',
      ∃ H ∈ provers z secrets Provable,
        H.Tape = H'.Tape ∧ H.committer ≍ H'.committer) ∧
    let P (z : Systems) j := z.translated.comparison (z.committing j)
    ∃ simulator : ∀ z : Systems, (∀ j, (P z j).Safeguard) →
        (Fin z.references → PublishedRandomness) → ∀ Tape : Type,
        (∀ j, (P z j).Safeguard →
          RandomizedAlgorithm (Committer (P z j).safeguard × Tape)) →
        StatefulSimulator (∀ i, (z.translated.iop i).Keys) Unit
            z.translated.Step
          (Commitment × StepAnswer),
      ∀ (ι : Type) (z : ι → Systems) (H secrets Provable : ∀ _, _)
        (reference coins : ∀ _, _) (N : ℕ) (t : StepCount), N ≤ 2 ^ 16 →
      (∀ a, (z a).batchProvers + (z a).judges ≤ 16 ∧
        (∀ j, let pp := (z a).judge j
          validityChecker.judgeBesideSameWeights pp.description
            pp.proverDescription pp.chosen.links
            (List.ofFn ((z a).comparison · |>.verifier))) ∧
        (∀ e j, let l := ((z a).judge j).separators.batchLabel 0
          ¬ ((z a).separators e).batchLabel <+: l ∧
          ¬ l <+: ((z a).separators e).batchLabel) ∧
        H a ∈ provers (z a) (secrets a) (Provable a) ∧
        (∀ x ∈ secrets a, x.reference = reference a) ∧
        ∑ i, (((z a).translated.component i).bound.links + 1) ≤ N) →
      StatefulProver.ZeroKnowledge (fun a => (z a).translated.index)
        (fun a => prover (z a).translated (H a) (secrets a) (Provable a)
            (coins a))
        (fun a => simulator (z a) (reference a) (coins a) (H a).Tape
          (H a).committer)
        (fun _ => t)
        fun n _ => if n ≤ 2 ^ 64 then (N + 1) * t / 2 ^ 156 else 1 := by
  with_reducible_and_instances exact @Proved.publishedReferencesKeepRunsAndHide

end Statements
