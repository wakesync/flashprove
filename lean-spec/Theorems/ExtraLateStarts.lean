-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.LateStarts
import Statements.Running
import Proofs.Further.SystemsLate
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Batch provers on one commitment to weights can start at any time in a session.** Take co-committed batch provers (`SharedParameters`) on FlashProve's validity checker and translator, and specified joint provers for a set of joint secrets (`SharedParameters.provers`). Their staggered batch prover (`SharedParameters.staggeredProver`) has the query bounds $0$ and $2^{56}$ (`StatefulProver.QueryBound`).
At every hash function, with the indexer's keys (`SharedParameters.index`), the following holds in every real execution of a session (`StatefulProver.Session.real`). There is a publication (`Publication`) for each batch prover, started or not, with the following properties.

- All publications have the same commitment to weights.
- The proof strings of each publication have the commit keys of its batch prover and pass their check (`HolographicProtocol.checkPublished`).
- The proof for each instance has the publication of its batch prover. The step response (`StepAnswer`) to a start step has the proof strings of this publication, and no pair of a client string and an opening.
- With its publication, the disclosed proofs of each batch prover's own proving steps pass (`HolographicProtocol.DisclosedPass`).
There is a simulator for each value of the parameters, such that the following holds. Take any family of such staggered batch provers. Let each have at most $N$ working copies of the weights in all, counting one for each batch prover and one for each chosen link proof. Let $t$ bound the number of instances, that is, of start steps and proving steps together (`StepCount`). Under the indexer's keys, the family has zero knowledge (`StatefulProver.ZeroKnowledge`) within $t$ instances and $2^{64}$ hash queries, with error $9 (N + 1) t / 2^{160}$. -/
theorem staggeredBatchProversAreCompleteAndHide :
    let K := validityChecker.core
    let T := translator.core
    (∀ (z : SharedParameters K T) secrets, ∀ J ∈ z.provers secrets,
      let Z := z.staggeredProver J secrets
      Z.QueryBound 0 (2 ^ 56) ∧
      ∀ hash, ∀ keys ∈ z.index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∃ published : _ → Publication, ∀ i, let (C, strings) := published i
        C = (published 0).commitment ∧
        (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
        ((z.member i).iop.checkPublished (C, strings.safeguardCommitment)
          strings).evaluate hash = true ∧
        (∀ a, (.inl i, a) ∈ view.proofs → a = (published i, strings, [])) ∧
        (∀ step shown answer, (.inr ⟨i, step⟩, shown, answer) ∈ view.proofs →
          shown = published i) ∧
        (z.member i).iop.DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := published i
            proofs := view.proofs.filterMap fun (step, _, answer) =>
              step.getRight?.bind fun ⟨j, step⟩ =>
                if h : j = i then some (h ▸ step, answer) else none }) ∧
    ∃ simulator : ∀ z : SharedParameters K T, StatefulSimulator
        (∀ i, (z.member i).iop.Keys) Unit
        (Fin (z.last + 1) ⊕ Σ i, DisclosedStep (z.member i).iop)
        (Publication × StepAnswer),
      ∀ (ι : Type) (z : ι → SharedParameters K T) (J secrets : ∀ _, _) (N : ℕ),
      (∀ a, J a ∈ (z a).provers (secrets a) ∧
        ∑ i, (((z a).member i).chosen.links + 1) ≤ N) →
      ∀ t : StepCount, StatefulProver.ZeroKnowledge (z · |>.index)
        (fun a => (z a).staggeredProver (J a) (secrets a)) (simulator <| z ·)
        (fun _ => t) fun n _ =>
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1 := by
  with_reducible_and_instances exact @Proved.staggeredBatchProversAreCompleteAndHide _

end Statements
