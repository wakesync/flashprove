-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.BatchNames
import Proofs.Earlier.Games
import Proofs.Earlier.SoundWithBits
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Hard games.** A game (`Game`) is _hard_ with error $\varepsilon$ if the following holds.
Let $\mathcal C$ be a committer that makes at most $n$ hash queries and returns commitments and a state. Let $\mathcal A$ be an adaptive adversary that gets this state, makes at most $n'$ hash queries and sends at most $k$ messages.
First $\mathcal C$ runs, and then $\mathcal A$, with the game's replies. With probability at most $\varepsilon(n + n', k)$, $\mathcal A$ wins. -/
def Game.Hard (G : Game) (ε : (queries messages : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n n' k : ℕ) (State : Type)
    (committer : RandomizedAlgorithm (G.Commitments × State))
    (adversary : State → AdaptiveAdversary G.Message G.Reply),
    committer.QueryBound n → (∀ state, (adversary state).Bound n' k) →
    Prob (do
        let ((C, state), trace) ← committer.withTrace
        let run ← (adversary state).run (G.replyTo C)
        pure (G.Wins C trace run))
      {won | won} ≤ ε (n + n') k

/-! **The game by name.** Let a verifier description be given (`ParsedVerifierDescription`), with extractors $\mathcal E$ and $\mathcal E'$. In the _game by name_ (`Game`) there are commitments $C$ and $C'$. A message consists of a proof, a name, and either a submission (`Submission`) or a request by slot (`SlotRequest`). So each of the two checks of a request is a message with a proof of its own.
For a submission, the reply is the accepted prompts (`HolographicProtocol.acceptedPrompts`), or none unless the batch has the name (`HolographicProtocol.batchDigest`) under $C$ and the proof's own commitment to a safeguard. For a request by slot, it says whether the batch has the name under $C$ and $C'$ and the bits pass (`HolographicProtocol.checkWithoutMessages`).
Let $Q$ be the query log. The adversary wins if, under one name, a prompt is accepted and bits pass at its client's slot (`slotNumber`), unless the following holds.
Take the batch layout of the proof for the bits. The request is well formed for its length variant (`Parameters.WellFormed`), the output is valid for $\mathcal E(C, Q)$, and the bits are those of $\mathcal E(C, Q)$ and $\mathcal E'(C', Q)$ there. Neither check tests that score and temperature are allowed. -/
def ParsedVerifierDescription.gameByName (V : ParsedVerifierDescription)
    (E : Commitment → Trace → Option V.iop.Weights)
    (E' : Commitment → Trace → Option V.iop.Safeguard) : Game where
  Commitments := Commitment × Commitment
  Message := V.iop.Proof × Bytes × (Submission ⊕ SlotRequest)
  Reply := List (List Token) ⊕ Bool
  replyTo := fun (C, C') => fun
    | (π, name, .inl r) => do
      let found ← V.iop.batchDigest (C, π.2.2.safeguardCommitment) π
      let prompts ← V.iop.acceptedPrompts C r π
      pure (.inl (if found = some name then prompts else []))
    | (π, name, .inr b) => do
      let found ← V.iop.batchDigest (C, C') π
      let passes ← decides (V.iop.checkWithoutMessages C C' b π)
      pure (.inr (found = some name && passes))
  Wins := fun (C, C') Q run => ∃ name π r prompts π' b,
    ((π, name, .inl r), .inl prompts) ∈ run ∧
    ((π', name, .inr b), .inr true) ∈ run ∧
    b.slot = slotNumber π.2.2.slotString ∧ ∃ x ∈ prompts,
      ¬ ((V.parameters π'.1.1).WellFormed x r.output ∧
        ∃ w ∈ E C Q, ∃ g ∈ E' C' Q, V.iop.ValidOutput w x r.output ∧
          b.bits = V.iop.bits π'.1 w g x r.output)

end Statements
