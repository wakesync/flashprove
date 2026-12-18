-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Common
import Statements.Code.Earlier.PlainSlots
import Proofs.Earlier.Page.PublishedDecisions
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Knowledge soundness of commit strings on matrices.** Take an IOP $\Pi$ (`HolographicProtocol`), an encoding $S$ (`Encoding`) with the bit that says which secret it is for, a matrix size (`MatrixSize`), a map $\mathsf{val}$ on the secrets $u$ of $S$ and an extractor $\mathcal E$, which maps a commitment and a trace to a value or $\bot$. For randomness $\omega$ and a matrix $X$, write $(u, \omega) \mapsto X$ if $u$ with $\omega$ is encoded as $X$ at every random string (`Encoding.HasMatrix`). The commit strings are _knowledge sound on matrices_ with $\mathcal E$ and error $\varepsilon$, a function of two query bounds, if the following holds for all query bounds $t_{\mathcal C}$, $t_{\mathcal P}$ and adversaries (`StatefulAdversary`) with a $t_{\mathcal C}$-query cheating committer $\tilde{\mathcal C}$ and a $t_{\mathcal P}$-query cheating prover $\tilde{\mathcal P}$.
The algorithms run as follows, with a hash function $H$.

1. The indexer of $\Pi$ (`HolographicProtocol.generateKeys`) makes keys $K$. If it refuses, the adversary loses.
2. The trace $\mathsf{tr}$ records the queries and answers of steps 1 and 2 (`afterIndexer`). In step 2, the cheating committer starts from $K$, names a commitment $C$, and hands a state $\mathsf{st}$ on.
3. Given $\mathsf{st}$, the cheating prover returns a commit key $\mathsf{ck}$, a commit string $\mathsf{cs}$ (`Encoding.split`), a matrix $X$ and a table of salts $T$ (`Salts`).

The adversary _wins_ if $\mathsf{cs}$ with $\mathsf{ck}$ passes on $X$ for $C$, given $T$ (`Encoding.passesOnMatrix`), and no $u$, $\omega$ have $\mathcal E(C, \mathsf{tr}) = \mathsf{val}(u)$ and $(u, \omega) \mapsto X$. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P})$. -/
def HolographicProtocol.MatricesKnowledgeSound (P : HolographicProtocol)
    {Secret Value : Type} (S : Encoding Secret) (size : MatrixSize)
    (ofSafeguard : Bool) (value : Secret → Value)
    (extractor : Commitment → Trace → Option Value)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary : StatefulAdversary P.Keys Commitment tC
      (Bounded tP ((IndexKey × Bytes) × (ℕ → ℕ → Scalar) × Salts))),
    Prob (do
        let (some (_, C, state), tr) ←
          (afterIndexer P.generateKeys adversary.committer).withTrace
          | pure False
        let (sent, M, salts) ← (adversary.prover state).val
        let accepted ← (S.passesOnMatrix size ofSafeguard P.drawString C
          (sent, M, salts)).toRandomized
        pure (accepted = true ∧ ¬ ∃ secret ρ, value secret ∈ extractor C tr ∧
          ∀ string, S.HasMatrix size secret ρ M string))
      {won | won} ≤ ε tC tP

/-! **Responses with the check without prompt and output.** For a submission $\sigma = (\nu, r, \pi, o)$ with $C'$ as in `PublishedProtocols.Submission`, $\mathsf{Resp}_2^H(C, \sigma) = (b, b')$. Here $b = \mathsf{Resp}^H(C, \sigma)$, and $b'$ is the decision of the check without prompt and output (`HolographicProtocol.checkWithoutMessages`) on $(C, C', (j, \beta, o), \pi)$, for the client's slot $j$ (`slotNumber`) and the safeguard bits $\beta$ of $r$. -/
def PublishedProtocols.respondWithBits (S : PublishedProtocols)
    (C : Commitment) : S.Submission → DeterministicAlgorithm (Bool × Bool)
  | ⟨name, r, proof, opening⟩ => do
    let b ← S.respond C ⟨name, r, proof, opening⟩
    let b' ← decides ((S.protocol name).iop.checkWithoutMessages C
      proof.strings.safeguardCommitment
      ⟨slotNumber proof.strings.slotString, r.bits, opening⟩ proof)
    pure (b, b')

/-! **Submissions with a batch digest.** A _submission with a batch digest_ is $(\pi, d, r)$ or $(\pi, d, q)$, with a proof $\pi$ (`HolographicProtocol.Proof`), a byte string $d$, and a request to prove $r$ or a request by slot $q$ (`SlotRequest`).
Let $\operatorname{bd}$ be the batch digest (`HolographicProtocol.batchDigest`), $C'_\pi$ the commitment to the safeguard in $\pi$, $\mathcal V$ the compiled verifier on score, prompt and output (`HolographicProtocol.verify`), and $\mathsf{Bits}$ the decision of the check without prompt and output (`HolographicProtocol.checkWithoutMessages`). Under commitments $C, C'$, the response $\mathsf{Chk}$ says whether a submission _passes_:
$$\begin{array}{l} \mathsf{Chk}(\pi, d, r) :\iff \operatorname{bd}^H(C, C'_\pi, \pi) = d \wedge \mathcal V^H(C, r, \pi), \\ \mathsf{Chk}(\pi, d, q) :\iff \operatorname{bd}^H(C, C', \pi) = d \wedge \mathsf{Bits}^H(C, C', q, \pi). \end{array}$$ -/
abbrev HolographicProtocol.DigestSubmission (P : HolographicProtocol) : Type :=
  P.Proof × Bytes × (ProofRequest ⊕ SlotRequest)
def HolographicProtocol.respondByDigest (P : HolographicProtocol)
    (C C' : Commitment) : P.DigestSubmission → DeterministicAlgorithm Bool
  | (π, digest, .inl r) => do
    let found ← P.batchDigest (C, π.strings.safeguardCommitment) π
    pure (found = some digest &&
      (← P.verify C (r.score :: r.prompt) r.output π))
  | (π, digest, .inr x) => do
    let found ← P.batchDigest (C, C') π
    pure (found = some digest &&
      (← decides (P.checkWithoutMessages C C' x π)))

/-! **The decision on a request by slot with BLAKE2b.** Take $p$, $\mathsf{ik}$, $C$, $\Psi$ and $C'$ as in `HolographicProtocol.decision`. The _decision_ on a request by slot $q$ (`SlotRequest`) is $0$ if $p = \bot$. Otherwise it is $1$ if and only if the check without prompt and output (`HolographicProtocol.checkWithoutMessages`) decides yes with BLAKE2b on $C$, $C'$, $q$ and the proof $(p, \mathsf{ik}, \Psi[()])$, where $()$ is the empty string. -/
def HolographicProtocol.slotDecision (P : HolographicProtocol)
    (layout : Option P.BatchLayout) (key : IndexKey) (C : Commitment)
    (strings : ProofStrings) (x : SlotRequest) : Bool :=
  match layout with
  | none => false
  | some p =>
    (decides (P.checkWithoutMessages C strings.safeguardCommitment x
      (p, key, { strings with slotString := [] }))).evaluate blake2bHash

end Statements
