-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Catalogs
import Proofs.Earlier.Games
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The game for outputs.** Let a catalog (`Catalog`) and an extractor $\mathcal E$ for its weights be given. In the _game for outputs_ (`Game`) there is one commitment $C$. A message consists of a submission (`Submission`), a member and a proof for this member, and the reply is its accepted prompts (`HolographicProtocol.acceptedPrompts`). Let $Q$ be the query log. The adversary wins if some submission has an accepted prompt $x$, unless $\mathcal E(C, Q)$ is weights for which the output is valid with $x$ among the members with the ending of the proof's member (`Catalog.ValidOutput`, `Catalog.ending`). For one member, this is the experiment of `SoundForManyWith`. -/
def Catalog.outputGame (K : Catalog)
    (extractor : Commitment → Trace → Option K.Weights) : Game where
  Commitments := Commitment
  Message := Submission × Σ i, (K.iop i).Proof
  Reply := List (List Token)
  replyTo C := fun (r, ⟨i, proof⟩) =>
    (K.iop i).acceptedPrompts C r proof
  Wins C Q run := ∃ r i proof prompts,
    ((r, ⟨i, proof⟩), prompts) ∈ run ∧ ∃ x ∈ prompts,
      ¬ ∃ w ∈ extractor C Q,
        K.ValidOutput w x r.output {j | K.ending j = K.ending i}

/-! **The game for requests.** Let a catalog (`Catalog`) be given, with an extractor $\mathcal E$ for its weights and an extractor $\mathcal E'_i$ for the safeguards of each member $i$. In the _game for requests_ (`Game`) there are a commitment $C$ and, for each member, a commitment $C'_i$.
A message consists of a submission (`Submission`), a member $i$, a proof for this member, and a request by slot (`SlotRequest`). The reply is the results of the two checks under $C$ and $C'_i$ (`HolographicProtocol.bothChecks`).
Let $Q$ be the query log. The adversary wins if some proof has an accepted prompt and bits that pass at its client's slot, unless the output is valid for $\mathcal E(C, Q)$ as in the game for outputs (`Catalog.outputGame`) and the bits are those of $\mathcal E(C, Q)$ and $\mathcal E'_i(C'_i, Q)$ at the proof's batch layout. For one member, this is the experiment of `SoundOnRequests`. -/
def Catalog.requestGame (K : Catalog)
    (extractor : Commitment → Trace → Option K.Weights)
    (extractor' : ∀ i, Commitment → Trace →
      Option (K.iop i).Safeguard) : Game where
  Commitments := Commitment × (Fin (K.last + 1) → Commitment)
  Message := Submission × (Σ i, (K.iop i).Proof) × SlotRequest
  Reply := List (List Token) × Bool
  replyTo := fun (C, C') (r, ⟨i, proof⟩, b) =>
    (K.iop i).bothChecks C (C' i) r proof b
  Wins := fun (C, C') Q run => ∃ r i proof b prompts,
    ((r, ⟨i, proof⟩, b), prompts, true) ∈ run ∧
    b.slot = slotNumber proof.2.2.slotString ∧ ∃ x ∈ prompts,
      ¬ ∃ w ∈ extractor C Q, ∃ g ∈ extractor' i (C' i) Q,
        K.ValidOutput w x r.output {j | K.ending j = K.ending i} ∧
        b.bits = (K.iop i).bits proof.1 (w.1 i) g x r.output

end Statements
