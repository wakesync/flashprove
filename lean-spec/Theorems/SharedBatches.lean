-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Core.Without
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Batch provers on one commitment to weights are complete and zero knowledge.** For co-committed batch provers (`SharedParameters`), any weights of one of them extend to weights of all of them for which, with all safeguards, some joint provers are specified (`SharedParameters.provers`). An algorithm with at most $2^{12}$ hash queries for each batch prover returns domain separators that, for every hash function, pass their check and give all batch provers the same commit-key label for the weights (`Encoding`). The published separators (`SeparatedParameters.published`) also give all batch provers one such label.
Take specified joint provers for a set of joint secrets. In each joint secret, the weights of all batch provers have the same tensors. Shared randomness and random tapes are drawn without hash queries.
Take any hash function, the indexer's keys (`SharedParameters.index`) and any real execution of their joint batch prover (`SharedParameters.batchProver`). All batch provers publish the same commitment to weights, and the disclosed proofs of each one's own proving steps pass (`HolographicProtocol.DisclosedPass`).
There is a simulator for each value of the parameters, such that the following holds. Take any family of such joint batch provers, each with at most $N$ working copies of the weights in all, counting one for each batch prover and each chosen link proof. It has zero knowledge (`StatefulProver.ZeroKnowledge`) under the indexer's keys within $t$ proving steps (`StepCount`) and $2^{64}$ hash queries, with error $9 (N + 1) t / 2^{160}$. -/
theorem sharedBatchProversAreCompleteAndHide :
    let K := validityChecker.core
    let T := translator.core
    (∀ z : SharedParameters K T, let P i := (z.member i).iop
      (∀ i w, ∃ weights : ∀ j, (P j).Weights, weights i = w ∧
        (z.provers {x | ∀ j, (x j).weights = weights j}).Nonempty) ∧
      (∃ A : DeterministicAlgorithm (Fin (z.last + 1) → DomainSeparators),
        A.toRandomized.QueryBound ((z.last + 1) * 2 ^ 12) ∧ ∀ hash i,
          let pp j : SeparatedParameters K T :=
            { (z.member j).toSeparatedParameters with
              separators := A.evaluate hash j }
          (pp i).separatorsPass.evaluate hash ∧
          (pp i).iop.weights.label = (pp 0).iop.weights.label) ∧
      (∀ i, (z.member i).published.iop.weights.label =
        (z.member 0).published.iop.weights.label) ∧
      ∀ secrets, ∀ J ∈ z.provers secrets,
        (∀ x ∈ secrets, ∀ i j, (z.member i).translated.weights (x i).weights =
          (z.member j).translated.weights (x j).weights) ∧
        J.draw.QueryBound 0 ∧ (∀ i, (J.provers i).DrawWithoutQueries) ∧
        ∀ hash, ∀ keys ∈ z.index.evaluate hash,
        ∀ n k (session : (z.batchProver J secrets).Session n k),
        ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
          (view.key i).commitment = (view.key 0).commitment ∧
          (P i).DisclosedPass (session.secrets.val i) hash (keys i).commitKeys
            (keys i).indexKey
            { key := view.key i
              proofs := view.proofs.filterMap fun (⟨j, step⟩, answer) =>
                if h : j = i then some (h ▸ step, answer) else none }) ∧
    ∃ simulator : ∀ z : SharedParameters K T, StatefulSimulator
        (∀ i, (z.member i).iop.Keys)
        (Fin (z.last + 1) → Commitment × ProofStrings)
        (Σ i, DisclosedStep (z.member i).iop) StepAnswer,
      ∀ (ι : Type) (z : ι → SharedParameters K T) (J secrets : ∀ _, _) (N : ℕ),
      (∀ a, J a ∈ (z a).provers (secrets a) ∧
        ∑ i, (((z a).member i).chosen.links + 1) ≤ N) →
      ∀ t : StepCount, StatefulProver.ZeroKnowledge (z · |>.index)
        (fun a => (z a).batchProver (J a) (secrets a)) (simulator <| z ·)
        (fun _ => t) fun n _ =>
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1 := by
  with_reducible_and_instances exact @Proved.sharedBatchProversAreCompleteAndHide _

end Statements
