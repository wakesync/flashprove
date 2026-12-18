-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.JudgePrograms
import Statements.Code.LateStarts
import Statements.Running
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.staggeredBatchProversAreCompleteAndHide [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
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
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

end Statements
