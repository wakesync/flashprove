-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Running
import Proofs.Extra.DeployFit
import Proofs.Extra.DeployTop
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Completeness on provable batches and zero knowledge for multi-protocol systems.** Take a multi-protocol system (`MultiProtocolSystem`) on FlashProve's checkers and translators, and specified provers $H$ (`SystemTranslator`, `KeyedSystem.Provers`) for a set of secrets and provability conditions. Let $Z$ be the prover with a state that these give (`KeyedSystem.prover`). Then the following bounds on hash queries hold.

- The honest provers of each proving component have query-free sampling (`HonestProvers.DrawWithoutQueries`). Also without queries, $H$ draws encoding provers for reference weight sets and online provers for same-weights proofs.
- The indexer (`KeyedSystem.index`) makes at most $2^{60}$ queries.
- $Z$ has the query bounds $0$ and $2^{56}$ (`StatefulProver.QueryBound`).
The indexer makes keys at every hash function. Under these keys, the proving steps of every real execution of a session with $Z$ (`StatefulProver.Session.real`) all pass for the secrets of the session (`KeyedSystem.AllPass`).
There is a simulator for each system, such that the following holds for any family of systems with specified provers. In each system, let there be at most $J$ judge models, and let the chosen numbers of link proofs, each plus $1$, sum to at most $N$ over the batch provers. Then the provers $Z$ have zero knowledge (`StatefulProver.ZeroKnowledge`) within $t$ proving steps of all kinds (`StepCount`) and $2^{64}$ hash queries, with error
$$(N + 1)\, t / 2^{154} + J t^2 / 2^{172}.$$
If no system of the family has a judge model, the error is $(N + 1)\, t / 2^{156}$. -/
theorem systemsAreCompleteAndHide :
    let X := translator.systemTools
    let Systems := MultiProtocolSystem X validityChecker.compatibility
    let provers := translator.system.provers
    (∀ (z : Systems) secrets Provable, ∀ H ∈ provers z secrets Provable,
      let Z := z.translated.prover H secrets Provable
      ((∀ i, (H.provers i).DrawWithoutQueries) ∧
        (∀ j m, (H.committer j m).QueryBound 0) ∧
        ∀ e memory m ρ, (H.onlineProver e memory m ρ).QueryBound 0) ∧
      z.translated.index.toRandomized.QueryBound (2 ^ 60) ∧
      Z.QueryBound 0 (2 ^ 56) ∧
      ∀ hash, ∃ keys ∈ z.translated.index.evaluate hash,
        ∀ n k (session : Z.Session n k),
        ∀ view ∈ ((session.real keys).run hash).support,
          z.translated.AllPass session.secrets.val hash keys view.proofs) ∧
    ∃ simulator : ∀ z : Systems, StatefulSimulator
        (∀ i, (z.translated.iop i).Keys) Unit z.translated.Step
        (Commitment × StepAnswer),
      ∀ (ι : Type) (z : ι → Systems) (H secrets Provable : ∀ _, _),
      (∀ a, H a ∈ provers (z a) (secrets a) (Provable a)) →
      ∀ (N J : ℕ) (t : StepCount),
      (∀ a, ∑ i, (((z a).batchProver i).chosen.links + 1) ≤ N ∧
        (z a).judges ≤ J) →
      let Hides (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge
        (fun a => (z a).translated.index)
        (fun a => (z a).translated.prover (H a) (secrets a) (Provable a))
        (simulator <| z ·) (fun _ => t)
        fun n _ => if n ≤ 2 ^ 64 then ε else 1
      Hides ((N + 1) * t / 2 ^ 154 + J * t ^ 2 / 2 ^ 172) ∧
      ((∀ a, (z a).judges = 0) →
        Hides ((N + 1) * t / 2 ^ 156)) := by
  with_reducible_and_instances exact @Proved.systemsAreCompleteAndHide

/-! **Specified provers exist for suitable secrets of a multi-protocol system.** Take a multi-protocol system (`MultiProtocolSystem`) on FlashProve's checkers and translators. Then the committing proof of each reference weight set (`SharingMap`) is a same-weights proof for this set. The translated protocols of judge models and same-weights proofs, without further domain separators, are those of their parameters under the published separators (`SeparatedParameters.published`, `SameWeightsParameters.published`).
Take secrets for all judge models, and safeguards for some batch provers, no two of which share a safeguard. Secrets $x$ of the system (`KeyedSystem.Secrets`) are an _extension with provers_ for given provability conditions (`HolographicProtocol.Provability`) if they include the secrets above, and if there are specified provers for $\{x\}$ and these conditions (`SystemTranslator`).
Take a secret for each reference weight set, weights for some batch provers, and weights in the IOP of each same-weights proof. Let the following hold.

- The prover descriptions of each same-weights proof and its batch prover specify provers for some set of secrets. This set contains the weights given for this proof, paired with the secret of its reference weight set (`SameWeightsTranslator`).
- List the commitment to weights of each batch prover with given weights and, for each same-weights proof, that of its batch prover. No commitment occurs twice.

For the provability conditions that no batch meets, there is an extension with provers that has the given secrets of reference weight sets and the given weights of batch provers. In it, the batch prover of each same-weights proof has weights with the same tensors as those given for this proof.
Take secrets $x_0$ in a set that has specified provers for some provability conditions, and weights for some batch provers. Let these batch provers have no same-weights proof, and share their weights neither with one another nor with a batch prover that has one. For the provability conditions that no batch meets, there is an extension with provers that has these weights. It agrees with $x_0$ in the secrets of reference weight sets and in the weights of batch provers with a same-weights proof.
Let the system be encoding-uniform (`MultiProtocolSystem`), or let each reference weight set have one same-weights proof. Put the batch provers into groups, such that two lie in one group if they share weights or have same-weights proofs for one reference weight set. Take weights for some batch provers, at most one in each group. For the provability conditions that no batch meets, there is an extension with provers that has these weights.
If the system is encoding-uniform, there is also an extension with provers for the provability conditions that every batch meets.
Let a set of secrets have specified provers for some provability conditions. Each of its elements has both of the following properties.

- Batch provers that share weights, or a safeguard, have the same tensors for it.
- For each same-weights proof, the secret of its reference weight set also takes the place of the safeguard in its IOP. The tensors of this secret there equal the weights of its batch prover where they are compared (`sameWeightsRelation`). -/
theorem systemProversExist
    (z : MultiProtocolSystem translator.systemTools
      validityChecker.compatibility) :
    let provers := translator.system.provers z
    let I i := (z.batchProver i).translated
    let U e := translator.sameWeights.translate
      (z.batchProver (z.batchProverOf e)).description (z.comparison e).verifier
    ((∀ j, z.referenceOf (z.committing j) = j) ∧
      (∀ j, (z.judge j).published.translated =
        translator.judge.translate (z.judge j).description) ∧
      ∀ e (pp : SameWeightsParameters translator.core
          translator.sameWeights),
        (pp.description, pp.sameWeights) =
          ((z.batchProver (z.batchProverOf e)).description,
              (z.comparison e).verifier) →
        pp.published.translatedComparison = U e) ∧
    (∀ (judges : ∀ j, _) (g : ∀ i, Option (I i).iop.Safeguard),
      Set.InjOn (z.commitmentOf · (ofSafeguard := true)) {i | (g i).isSome} →
      let Extends (x : z.translated.Secrets) Provable :=
        (∀ j, x.own (.inr j) = judges j) ∧
        (∀ i, ∀ own ∈ g i, (x.own (.inl i)).safeguard = own) ∧
        (provers {x} Provable).Nonempty
      let c := (z.commitmentOf · (ofSafeguard := false))
      (∀ reference (y : ∀ e, (U e).iop.Secrets)
          (w : ∀ i, Option (I i).iop.Weights),
        (∀ e, (y e).safeguard ≍ reference (z.referenceOf e) ∧ ∃ S, y e ∈ S ∧
          ((U e).provers ((z.batchProver (z.batchProverOf e)).proverDescription,
            (z.comparison e).prover) S).Nonempty) →
        Set.InjOn (Sum.elim c (c ∘ z.batchProverOf))
          {a | ∀ i, a = .inl i → (w i).isSome} →
        ∃ x, Extends x ⊥ ∧ x.reference = reference ∧
          (∀ i, ∀ own ∈ w i, (x.own (.inl i)).weights = own) ∧
          ∀ e, let i := z.batchProverOf e
            (I i).weights (x.own (.inl i)).weights =
              (U e).weights (y e).weights) ∧
      (∀ secrets Provable, (provers secrets Provable).Nonempty → ∀ x₀ ∈ secrets,
        ∀ w : ∀ i, Option (I i).iop.Weights,
        Set.InjOn c {i | (w i).isSome} →
        (∀ i e, (w i).isSome → c i ≠ c (z.batchProverOf e)) →
        ∃ x, Extends x ⊥ ∧ x.reference = x₀.reference ∧
          (∀ i, ∀ own ∈ w i, (x.own (.inl i)).weights = own) ∧
          ∀ e, let i := z.batchProverOf e
            (x.own (.inl i)).weights = (x₀.own (.inl i)).weights) ∧
      (z.uniform ∨ z.referenceOf.Injective → ∀ (group : Fin z.batchProvers → ℕ)
          (w : ∀ i, Option (I i).iop.Weights),
        (∀ i j, c i = c j → group i = group j) →
        (∀ e e', z.referenceOf e = z.referenceOf e' →
          group (z.batchProverOf e) = group (z.batchProverOf e')) →
        Set.InjOn group {i | (w i).isSome} →
        ∃ x, Extends x ⊥ ∧ ∀ i, ∀ own ∈ w i, (x.own (.inl i)).weights = own) ∧
      (z.uniform → ∃ x, Extends x ⊤)) ∧
    ∀ secrets Provable, (provers secrets Provable).Nonempty → ∀ x ∈ secrets,
      let W i := (I i).weights (x.own (.inl i)).weights
      let G i := (I i).safeguard (x.own (.inl i)).safeguard
      (∀ i j, (z.commitmentOf i (ofSafeguard := false) =
          z.commitmentOf j (ofSafeguard := false) → W i = W j) ∧
        (z.commitmentOf i (ofSafeguard := true) =
          z.commitmentOf j (ofSafeguard := true) → G i = G j)) ∧
      ∀ e, ∃ m, m ≍ x.reference (z.referenceOf e) ∧
        ∀ compared ∈ validityChecker.sameWeights.check
          (z.batchProver (z.batchProverOf e)).description
            (z.comparison e).verifier,
        sameWeightsRelation.IsValid compared (W (z.batchProverOf e))
          ((U e).safeguard m) emptyRequest := by
  with_reducible_and_instances exact @Proved.systemProversExist z

end Statements
