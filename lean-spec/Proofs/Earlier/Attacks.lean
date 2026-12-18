-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Attacks
import KL.CardsBare
import Proofs.Earlier.ManyProofs
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Attacks.** An _attack_ on a protocol (`HolographicProtocol`) consists of a committer and an adaptive adversary, as in the experiment for soundness on requests (`SoundOnRequests`). -/
structure Attack (P : HolographicProtocol) where
  State : Type
  committer : RandomizedAlgorithm ((Commitment × Commitment) × State)
  adversary : State → AdaptiveAdversary
    (Submission × P.Proof × SlotRequest) (List (List Token) × Bool)

/-! **Bounds on an attack.** It is _within $(n, n', k)$_ if its committer makes at most $n$ hash queries, and its adversary makes at most $n'$ and sends at most $k$ messages (`AdaptiveAdversary.Bound`). -/
def Attack.Bound {P} (A : Attack P) (n n' k : ℕ) : Prop :=
  A.committer.QueryBound n ∧ ∀ state, (A.adversary state).Bound n' k

/-! **The success of an attack.** Let extractors for weights and for safeguards be given. An attack (`Attack`) is run either _with bits_ or _on texts_. With bits, it runs as in the experiment for soundness on requests (`SoundOnRequests`). On texts, the reply to a proof is only its accepted prompts, whichever commitment to a safeguard it names (`SoundForManyWith`).
It _succeeds_ if some proof has an accepted prompt for which the following holds.

- With bits, bits pass at its client's slot, and there are no extracted secrets for which the output is valid and which have these bits.
- On texts, the output isn't valid for extracted weights. -/
def Attack.succeeds {P} (A : Attack P) (withBits : Bool)
    (extractor : Commitment → Trace → Option P.Weights)
    (extractor' : Commitment → Trace → Option P.Safeguard) :
    RandomizedAlgorithm Prop := do
  let (((C, C'), state), Q) ← A.committer.withTrace
  let run ← (A.adversary state).run fun (r, proof, b) =>
    if withBits then P.bothChecks C C' r proof b
    else do pure (← P.acceptedPrompts C r proof, false)
  pure <| ∃ r proof b prompts passed,
    ((r, proof, b), prompts, passed) ∈ run ∧ ∃ x ∈ prompts,
      if withBits then
        passed ∧ b.slot = slotNumber proof.2.2.slotString ∧
          ¬ ∃ w ∈ extractor C Q, ∃ g ∈ extractor' C' Q,
            P.ValidOutput w x r.output ∧
            b.bits = P.bits proof.1 w g x r.output
      else ¬ ∃ w ∈ extractor C Q, P.ValidOutput w x r.output

/-! **Extensions by an attack.** An attack (`Attack`) _makes at most $s$ extensions_ if its committer and its adversary have such bounds whose sum is $s$. -/
def Attack.ExtensionBound {P} (A : Attack P) (s : ℕ) : Prop :=
  ∃ a b, a + b = s ∧ A.committer.ExtensionBound a ∧
    ∀ state, (A.adversary state).ExtensionBound b

end Statements
