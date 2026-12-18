-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Published
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The check without prompt and output.** The _check without prompt and output_ takes commitments $C, C'$, a request by slot $(j, \beta, o)$ with slot $j$, safeguard bits $\beta$ and opening $o$ (`SlotRequest`), and a proof $\pi$ for an IOP. It passes if the check of a batch, which covers keys, commit proofs and link proofs, passes for $C, C', \pi$ (`HolographicIOP.checkBatch`), and then $o$ gives $(j, \beta)$ (`HolographicIOP.readOpening`). -/
def HolographicIOP.checkWithoutMessages (P : HolographicIOP)
    (C C' : Commitment) (x : SlotRequest) (proof : P.Proof) :
    Check Unit := do
  let (slotsRoot, second, result, _) ← P.checkBatch C C' proof
  let opened ← P.readOpening proof.layout slotsRoot second result x.opening
  guard (opened = (x.slot, x.bits))

/-! **The check of prompt and output.** The _check of prompt and output_ takes commitments $C, C'$, a request to prove $r$ (`ProofRequest`), a proof $\pi$ for an IOP and a slot string $c$. It passes if the check of a batch passes for $C, C', \pi$ (`HolographicIOP.checkBatch`), and then $c$ passes its check for the prompt of $r$, with the score in front, and the output (`HolographicIOP.checkSlotString`). It doesn't read the safeguard bits of $r$. -/
def HolographicIOP.checkWithoutBits (P : HolographicIOP)
    (C C' : Commitment) (r : ProofRequest) (proof : P.Proof)
    (slotString : Bytes) : Check Unit := do
  let (slotsRoot, second, result, _) ← P.checkBatch C C' proof
  P.checkSlotString proof.layout slotsRoot second result
    (r.score :: r.prompt) r.output slotString

/-! **Replies with the check without prompt and output.** Take a hash function $H$, a commitment $C$ and a submission $\mathsf{sub} = (\nu, C', r, \pi, (c, o))$ (`PublishedProtocols.Submission`): a name, a commitment, a request to prove with safeguard bits $\beta$, a proof, and a slot string $c$ with slot number $j$ (`slotNumber`) and an opening $o$. Let $b = \mathsf{Resp}^H(C, \mathsf{sub})$ be the reply of the verifier of submissions (`PublishedProtocols.Submission`), and $b'$ the decision (`decides`) of the check without prompt and output (`HolographicIOP.checkWithoutMessages`) of the IOP of $\nu$ on $(C, C', (j, \beta, o), \pi)$. The _reply with the check without prompt and output_ is $\mathsf{Resp}_2^H(C, \mathsf{sub}) = (b, b')$. -/
def PublishedProtocols.respondWithBits
    (S : PublishedProtocols) (C : Commitment) (x : S.Submission) :
    DeterministicAlgorithm (Bool × Bool) := do
  let (slotString, opening) := x.part
  pure (← S.respond C x,
    ← decides ((S x.name).iop.checkWithoutMessages C x.safeguardCommitment
      ⟨slotNumber slotString, x.request.bits, opening⟩ x.proof))

/-! **The batch digest.** Let $H$ be a hash function, $C, C'$ commitments and $\pi$ a proof for an IOP. If, under the proof-of-work fallback (`workFallback`), the check of a batch passes for $C, C', \pi$ (`HolographicIOP.checkBatch`) with a last transcript that has no pending prover messages (`Transcript`), the _batch digest_ $\operatorname{bd}^H(C, C', \pi)$ is its transcript state. Otherwise it is $\bot$. -/
def HolographicIOP.batchDigest (P : HolographicIOP)
    (C C' : Commitment) (proof : P.Proof) :
    DeterministicAlgorithm (Option Bytes) := do
  let some (_, _, _, ⟨state, []⟩) ←
    (P.checkBatch C C' proof).run.underOverride workFallback | pure none
  pure (some state)

/-! **Submissions with a batch digest.** A _submission with a batch digest_ consists of a proof $\pi$ for an IOP (`HolographicIOP.checkBatch`), a byte string $d$, and either a commitment $D'$, a request to prove $r$ (`ProofRequest`) and a slot string $c$, or a request by slot $q$ (`SlotRequest`). It is written $(\pi, d, D', r, c)$ or $(\pi, d, q)$. Let $\operatorname{bd}$ be the batch digest (`HolographicIOP.batchDigest`), and $\mathsf{Msg}$ and $\mathsf{Bits}$ the decisions (`decides`) of the check of prompt and output (`HolographicIOP.checkWithoutBits`) and of the check without them (`HolographicIOP.checkWithoutMessages`). Under a hash function $H$ and commitments $C, C'$, the reply $\mathsf{Chk}$ says whether a submission _passes_:
$$\begin{array}{l} \mathsf{Chk}(\pi, d, D', r, c) :\iff \operatorname{bd}^H(C, D', \pi) = d \\ \qquad\qquad\qquad {}\wedge \mathsf{Msg}^H(C, D', r, \pi, c), \\ \mathsf{Chk}(\pi, d, q) :\iff \operatorname{bd}^H(C, C', \pi) = d \\ \qquad\qquad\qquad {}\wedge \mathsf{Bits}^H(C, C', q, \pi). \end{array}$$ -/
def HolographicIOP.respondByDigest (P : HolographicIOP)
    (C C' : Commitment) : P.Proof × Bytes ×
      (Commitment × ProofRequest × Bytes ⊕ SlotRequest) →
      DeterministicAlgorithm Bool
  | (π, digest, .inl (D', r, slotString)) => do
    let found ← P.batchDigest C D' π
    pure (found = some digest &&
      (← decides (P.checkWithoutBits C D' r π slotString)))
  | (π, digest, .inr x) => do
    let found ← P.batchDigest C C' π
    pure (found = some digest &&
      (← decides (P.checkWithoutMessages C C' x π)))

end Statements.Surface
