-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A closed description whose files are a text's papers is the text's protocol. -/
import Direct.Same
import Direct.Written
import Proofs.Closed.Protocol
import Proofs.Extra.Stored
noncomputable section
open scoped Classical ENNReal Proofs Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open Statements Proofs Proofs.Front Proofs.Core
/-- The description's files are the papers of keys. -/
structure Papered extends Closed where
  (K : Fin (V.last + 1) → Key) (N : Fin (V.last + 1) → Labels) (H : Fin (V.last + 1) → Hiding) (A : Fin (V.last + 1) → Asides)
  is : ∀ i, (V.variant i).toPublicFiles = (K i).files (N i) (H i) (A i) (V.contents i).layout (V.settings i)
  sees : ∀ i, (K i).Sees (N i)
  named : ∀ i, (N 0).named = (N i).named
namespace Papered
variable (c : Papered)
abbrev writing : Writing := ⟨c.V.last, c.K, (c.N 0).named false c.V.IsWeights, (c.N 0).named true c.V.IsSafeguard,
  (c.N · |>.batchLabel), (c.N · |>.batchIndexLabel), (c.N · |>.files), (c.V.contents 0).layout.laid.headD []⟩
theorem parameters_eq : (fun i => asRead (c.V.parameters i)) = c.writing.parameters := funext fun i => by
  have e : (c.V.contents i).schedules.terms = (c.K i).terms := congrArg (·.schedules.terms) (c.is i)
  rw [ParsedVerifierDescription.parameters, c.is, Writing.parameters]; dsimp only; rw [c.named i]
  exact ((c.sees i).parameters ⟨e ▸ c.V.full_outputsAgree.tokens i, e ▸ c.V.full_outputsAgree.firstToken i⟩).symm
/-- **The provers** of the description's plans. -/
def proving : Proving (iopOf c.writing.parameters) := let I := c.V.iop
  c.parameters_eq ▸ (⟨I.nextToken, I.ValidOutput, I.bits, I.bitsAt, c.toClosed.protocol.provers c.prover .univ⟩ : Proving (iopOf fun i => asRead (c.V.parameters i)))
theorem protocol_eq (claim : ProtocolClaim) : let I := c.toClosed.protocol.toKeyed.under c.toClosed.protocol.publishedSeparators
    c.writing.protocol claim (p := c.proving) = ⟨I.iop, (tensorReaders.model claim.spec <| I.weights ·), (tensorReaders.constraints claim.spec <| I.safeguard ·), I.provers c.prover .univ⟩ := by
  rw [under_self c.toClosed.protocol.toKeyed c.toClosed.protocol.publishedSeparators (Honest.own_iop c.V)]
  have {Φ Ψ} (e : Φ = Ψ) (p : Proving (iopOf Φ)) : c.writing.protocol claim Ψ (e ▸ p) = c.writing.protocol claim Φ p := by cases e; rfl
  exact this ..
end Papered
end Readable
