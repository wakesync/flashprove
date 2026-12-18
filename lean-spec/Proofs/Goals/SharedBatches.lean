-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.sharedBatchProversAreCompleteAndHide [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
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
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

end Statements
