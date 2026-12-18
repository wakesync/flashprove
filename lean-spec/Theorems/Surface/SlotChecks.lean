-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Boxes
import Statements.Surface.Refined
import Statements.Surface.Slots
import Statements.Surface.Matrices
import Proofs.Bridge.SlotChecks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
open KL

/-! **Verification splits into a check of prompt and output and a check of the safeguard bits.** Fix an IOP (`HolographicIOP`), a hash function $H$ and commitments $C, C'$ (`Commitment`). Let $r$ be a request to prove (`ProofRequest`) with safeguard bits $\beta$, $\pi$ a proof (`HolographicIOP.checkBatch`) with batch layout $p$, $c$ a slot string with slot number $j$ (`slotNumber`), and $o$ an opening. Let $\mathsf{Check}^H$, $\mathsf{Msg}^H$ and $\mathsf{Bits}^H$ say that the following pass at $H$ (`Check.Passes`): the full request check (`HolographicIOP.checkAll`), the check of prompt and output (`HolographicIOP.checkWithoutBits`) and the check without prompt and output (`HolographicIOP.checkWithoutMessages`). Then
$$\begin{aligned} &\mathsf{Check}^H(C, C', r, \pi, (c, o)) \iff \\ &\qquad \begin{array}{l} p \text{ allows the prompt of } r \text{ with its score} \\ \wedge\ \mathsf{Msg}^H(C, C', r, \pi, c) \\ \wedge\ \mathsf{Bits}^H(C, C', (j, \beta, o), \pi). \end{array} \end{aligned}$$ -/
theorem verificationSplitsInTwoChecks (P : HolographicIOP) (h : Hash)
    (C C' : Commitment) (r : ProofRequest) (proof : P.Proof)
    (slotString opening : Bytes) :
    (P.checkAll C C' r proof (slotString, opening)).Passes h ↔
      P.Allows proof.layout (r.score :: r.prompt) ∧
      (P.checkWithoutBits C C' r proof slotString).Passes h ∧
      (P.checkWithoutMessages C C'
        ⟨slotNumber slotString, r.bits, opening⟩ proof).Passes h := by
  with_reducible_and_instances exact @Bridge.verificationSplitsInTwoChecks P h C C' r proof slotString opening

/-! **Knowledge soundness survives access to the check without prompt and output.** There are extractors $\mathcal E_\nu, \mathcal E'_\nu$ for the names $\nu$ of the published protocols (`PublishedExtractors`), the same for all auxiliary files (`AuxiliaryFiles`), that are interoperable (`PublishedExtractors.AreInteroperable`), with which the published protocols are knowledge sound for many proofs (`PublishedProtocols.AreKnowledgeSoundForMany`, `knowledgeErrorForMany`) and each is refined knowledge sound (`ExplicitProtocol.IsRefinedKnowledgeSound`), and such that the following holds for all $l, t_{\mathcal C}, t_{\mathcal P}, k \in \mathbb{N}$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) without input. The cheating committer $\tilde{\mathcal C}$ is a $t_{\mathcal C}$-query algorithm that returns commitments $C, C'_1, \dots, C'_l$ and a state $\mathsf{st}$. The cheating prover $\tilde{\mathcal P}$ is an adaptive $(t_{\mathcal P}, k)$-algorithm (`BoundedAdaptive`).
Let $\mathsf{Resp}_2$ be the replies with the check without prompt and output (`PublishedProtocols.respondWithBits`), and $\varepsilon$ the knowledge error for many proofs (`knowledgeErrorForMany`). The algorithms run as follows, with a hash function $H$.

1. The trace $\mathsf{tr}$ records the queries and answers of this step, in which the cheating committer names $C, C'_1, \dots, C'_l$, and hands a state $\mathsf{st}$ on.
2. Given $\mathsf{st}$, the cheating prover makes submissions $\mathsf{sub}$ (`PublishedProtocols.Submission`), each answered by $\mathsf{Resp}_2^H(C, \mathsf{sub})$. Let $L$ be the list of submissions with their replies (`AdaptiveAdversary.submissions`).

The adversary _wins_ if some $\mathsf{sub}$ is in $L$ with a reply $(1, b')$, $b' \in \{0, 1\}$, and extraction doesn't succeed (`PublishedProtocols.Submission`) for $\mathsf{sub}$ with $C, C'_1, \dots, C'_l$ and $\mathsf{tr}$. For a random oracle $H$ it wins with probability at most $\varepsilon(l, t_{\mathcal C}, t_{\mathcal P}, k)$. -/
theorem publishedKnowledgeSoundBesideBitsCheck :
    ∃ X : PublishedExtractors, ∀ files, let S := publishedProtocols files
    (X.AreInteroperable S ∧
      S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ (l tC tP k : ℕ) (adversary : StatefulAdversary Unit
        (Commitment × (Fin l → Commitment)) tC
        (BoundedAdaptive tP k S.Submission (Bool × Bool))),
      Pr (do
          let (((C, named), state), tr) ←
            (adversary.firstStage ()).val.withTrace
          let responses ← (adversary.secondStage state).val.submissions
            (S.respondWithBits C)
          pure (∃ submission b', (submission, (true, b')) ∈ responses ∧
            ¬ S.ExtractionSucceeds X C named tr submission))
        ≤ knowledgeErrorForMany l tC tP k := by
  with_reducible_and_instances exact @Bridge.publishedKnowledgeSoundBesideBitsCheck

/-! **The check of prompt and output and the check of safeguard bits combine by the batch digest.** There are extractors $\mathcal E_\nu, \mathcal E'_\nu$ for the names $\nu$ of the published protocols (`PublishedExtractors`), the same for all auxiliary files (`AuxiliaryFiles`), that are interoperable (`PublishedExtractors.AreInteroperable`), with which the published protocols are knowledge sound for many proofs (`PublishedProtocols.AreKnowledgeSoundForMany`, `knowledgeErrorForMany`) and each is refined knowledge sound (`ExplicitProtocol.IsRefinedKnowledgeSound`), and such that the following holds for the protocol of each $\nu$.
Take $t_{\mathcal C}, t_{\mathcal P}, k \in \mathbb{N}$ and an adversary $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) without input. The cheating committer $\tilde{\mathcal C}$ is a $t_{\mathcal C}$-query algorithm that returns commitments $C$, $C'$ and a state $\mathsf{st}$. The cheating prover $\tilde{\mathcal P}$ is an adaptive $(t_{\mathcal P}, k)$-algorithm (`BoundedAdaptive`), with submissions and replies $\mathsf{Chk}$ under $C, C'$ as in `HolographicIOP.respondByDigest`. The algorithms run as follows, with a hash function $H$.

1. The trace $\mathsf{tr}$ records the queries and answers of this step, in which the cheating committer names $C$, $C'$, and hands a state $\mathsf{st}$ on.
2. Given $\mathsf{st}$, the cheating prover makes submissions, each answered by $\mathsf{Chk}$. Let $L$ be the list of submissions with their replies (`AdaptiveAdversary.submissions`).
The adversary _wins_ if, for some proofs $\pi, \pi'$, a byte string $d$, a commitment $D'$, a request to prove $r$, a slot string $c$ and a request by slot $q$, all of the following hold.

- The submissions $(\pi, d, D', r, c)$ and $(\pi', d, q)$ are in $L$ with reply $1$.
- The batch layout of $\pi$ allows the prompt of $r$ with its score (`HolographicIOP`), and $q$ is at the slot number of $c$ (`slotNumber`).
- No secrets $(w, g)$, weights and a safeguard, have the model $\mathcal E_\nu(C, \mathsf{tr})$ and the constraint set $\mathcal E'_\nu(C', \mathsf{tr})$ and make $r$ with the safeguard bits of $q$ valid (`ExplicitProtocol.IsValid`).

For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P}, k)$, where $\varepsilon$ is the knowledge error for one protocol (`knowledgeErrorForOneProtocol`). -/
theorem publishedChecksCombineByBatchDigest :
    ∃ X : PublishedExtractors, ∀ files, let S := publishedProtocols files
    (X.AreInteroperable S ∧
      S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ name, let protocol := S name
    let P := protocol.iop
      ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
          (Commitment × Commitment) tC (BoundedAdaptive tP k
            (P.Proof × Bytes ×
              (Commitment × ProofRequest × Bytes ⊕ SlotRequest)) Bool)),
        Pr (do
            let (((C, C'), state), tr) ←
              (adversary.firstStage ()).val.withTrace
            let responses ← (adversary.secondStage state).val.submissions
              (P.respondByDigest C C')
            pure (∃ digest π D' r slotString π' x,
              P.Allows π.layout (r.score :: r.prompt) ∧
              ((π, digest, .inl (D', r, slotString)), true) ∈ responses ∧
              ((π', digest, .inr x), true) ∈ responses ∧
              x.slot = slotNumber slotString ∧
              ¬ ∃ w g, protocol.model w ∈ X.model name C tr ∧
                protocol.constraints g ∈ X.constraints name C' tr ∧
                protocol.IsValid (w, g) { r with bits := x.bits }))
          ≤ knowledgeErrorForOneProtocol tC tP k := by
  with_reducible_and_instances exact @Bridge.publishedChecksCombineByBatchDigest

/-! **Commit proofs are knowledge sound on matrices, and some matrices encode no secret.** Let $\nu$ range over the names of the published protocols (`ProtocolName`). There are extractors $\mathcal E_\nu, \mathcal E'_\nu$ (`PublishedExtractors`), the same for all auxiliary files (`AuxiliaryFiles`), that are interoperable (`PublishedExtractors.AreInteroperable`), with which the published protocols are knowledge sound for many proofs (`PublishedProtocols.AreKnowledgeSoundForMany`, `knowledgeErrorForMany`) and each is refined knowledge sound (`ExplicitProtocol.IsRefinedKnowledgeSound`), and such that the following holds. Take the published protocol of a name $\nu$ (`ExplicitProtocol`), with its maps $\mu$ from weights to models and $\mu'$ from safeguards to constraint sets. It has a matrix size for the weights and one for the safeguard (`MatrixSize`) as follows. Write $(u, \omega) \mapsto_\Sigma X$ if a secret $u$ with randomness $\omega$ is encoded as a matrix $X$ at a random string $\Sigma$, in the encoding and at the matrix size for its kind of secret (`Encoding.HasMatrix`), and $(u, \omega) \mapsto X$ if this holds for all $\Sigma$.
With $w$ ranging over weights, $\forall \Sigma, w, \omega\ \exists X : (w, \omega) \mapsto_\Sigma X$, and likewise for safeguards.
The commit strings are knowledge sound on matrices (`HolographicIOP.IsKnowledgeSoundOnMatrices`), for weights with $\mu$ and $\mathcal E_\nu$, and for safeguards with $\mu'$ and $\mathcal E'_\nu$. Let $\varepsilon$ be the knowledge error for one proof (`knowledgeError`). At query bounds $t_{\mathcal C}$ and $t_{\mathcal P}$ of the cheating committer and prover, the error is $2\, \varepsilon(t_{\mathcal C}, t_{\mathcal P})$.
Say that a matrix $X$ _encodes a secret_ if $\exists u, \omega : (u, \omega) \mapsto X$. For either secret, there are matrices $X$, $X'$ that encode secrets and a scalar $a$ (`Scalar`) such that $a X + (1 - a) X'$ encodes none. -/
theorem publishedCommitProofsAreSoundOnMatrices :
    ∃ X : PublishedExtractors, ∀ files, let L := publishedProtocols files
    (X.AreInteroperable L ∧
      L.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (L name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ name, let P := L name
    let S := P.iop.weights
    let S' := P.iop.safeguard
      ∃ size size' : MatrixSize,
      (∀ string, (∀ w ρ, ∃ M, S.HasMatrix size w ρ M string) ∧
        ∀ g ρ, ∃ M, S'.HasMatrix size' g ρ M string) ∧
      let ε tC tP := 2 * knowledgeError tC tP
      P.iop.IsKnowledgeSoundOnMatrices S size P.model (X.model name) ε ∧
      P.iop.IsKnowledgeSoundOnMatrices S' size' P.constraints
        (X.constraints name) ε ∧
      let Excludes {role Secret} (S : Encoding role Secret) size :=
        let Encodes M := ∃ x ρ, ∀ string, S.HasMatrix size x ρ M string
        ∃ M M', ∃ a : Scalar, Encodes M ∧ Encodes M' ∧
          ¬ Encodes (a • M + (1 - a) • M')
      Excludes S size ∧ Excludes S' size' := by
  with_reducible_and_instances exact @Bridge.publishedCommitProofsAreSoundOnMatrices

/-! **With stable extractors, the games also hold for commitments that are announced at different times.** Let $t_{\mathcal I} \in \mathbb N$, and let $\mathcal I$ be a deterministic oracle algorithm (`DeterministicAlgorithm`), the indexer, that makes at most $t_{\mathcal I}$ queries. Let sets of values $M$ and of values $B$ be given. For commitments $C$, $C'$ (`Commitment`) and a trace $\mathsf{tr}$ (`Trace`), let $\mathcal E(C, \mathsf{tr})$ be a value in the first set and $\mathcal E'(C', \mathsf{tr})$ one in the second, and let $(C, \mathsf{tr}) \mapsto (\mathcal E(C, \mathsf{tr}), \mathcal E'(C, \mathsf{tr}))$ be stable with error $\delta$, a function of a query bound (`StableExtractor`). For the hash function $H$, keys $K$ as $\mathcal I$ returns them, headers $\mathsf{hd}$, $\mathsf{hd}'$, commitments with header $\hat C = (C, \mathsf{hd})$, $\hat C' = (C', \mathsf{hd}')$ (`Encoding.checkProof`) and an output $f$ from a given set, let $\mathsf{Chk}^H(K, \hat C, \hat C', f) \in \{0, 1\}$ be a deterministic check. Let $\mathsf{Fails}(M, B, f)$ be a condition. Let $\varepsilon$ be an error, a function of two query bounds.
Suppose the following for all query bounds $t_{\mathcal C}$, $t_{\mathcal P}$ and all adversaries (`StatefulAdversary`) with a $t_{\mathcal C}$-query cheating committer $\tilde{\mathcal C}$ and a $t_{\mathcal P}$-query cheating prover $\tilde{\mathcal P}$. All algorithms query $H$.

1. $\mathcal I$ makes keys $K$.
2. The trace $\mathsf{tr}$ records the queries and answers of steps 1 and 2 (`afterIndexer`). In step 2, $\tilde{\mathcal C}$ starts from $K$, names $\hat C$, $\hat C'$, and hands a state $\mathsf{st}$ on.
3. $\tilde{\mathcal P}$, given $\mathsf{st}$, returns an output $f$.

The adversary _wins_ if $\mathsf{Chk}^H(K, \hat C, \hat C', f) = 1$ and $\mathsf{Fails}(\mathcal E(C, \mathsf{tr}), \mathcal E'(C', \mathsf{tr}), f)$ holds. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P})$ (`Pr`).
Let $t \in \mathbb N$, and for each $K$ let $\mathcal A(K)$ be a $t$-query algorithm (`Bounded`). Consider this second game.

1. $\mathcal I$ makes keys $K$.
2. $\mathcal A(K)$ returns $\hat C$, $\hat C'$ and an output $f$. What was hashed so far, with the answers, is the trace $\mathsf{tr}$.

For a commitment $D$, let $\mathsf{Tr}_D$ be the set of prefixes of $\mathsf{tr}$ in which $D$ is announced, that is, queried. $\mathcal A$ _wins_ if $\mathsf{Chk}^H(K, \hat C, \hat C', f) = 1$ and there are no $M$ and $B$ such that $\mathcal E(C, \mathsf{tr}') = M$ for all $\mathsf{tr}' \in \mathsf{Tr}_C$, $\mathcal E'(C', \mathsf{tr}') = B$ for all $\mathsf{tr}' \in \mathsf{Tr}_{C'}$, and $\mathsf{Fails}(M, B, f)$ is false. Then for a random oracle $H$ it wins with probability at most $\varepsilon(t, 0) + \delta(t_{\mathcal I} + t)$. -/
theorem commitmentsAnnouncedInStages {Keys Model Constraints Output : Type}
    (index : DeterministicAlgorithm Keys)
    (tI : ℕ) (small : index.toRandomized.QueryBound tI)
    (E : Commitment → Trace → Model) (E' : Commitment → Trace → Constraints)
    (δ : ℕ → ℝ≥0∞) (ε : (tC tP : ℕ) → ℝ≥0∞)
    (check : Keys → (cm cm' : Commitment × Bytes) → Output →
      DeterministicAlgorithm Bool)
    (Fails : Model → Constraints → Output → Prop) :
    let both C tr := (E C tr, E' C tr)
    let WithHeader := Commitment × Bytes
    StableExtractor both δ →
    (∀ (tC tP : ℕ) (adversary : StatefulAdversary Keys
        (WithHeader × WithHeader) tC (Bounded tP Output)),
      Pr (do
          let ((keys, ((C, head), (C', head')), state), tr) ←
            (afterIndexer index adversary.firstStage).withTrace
          let output ← (adversary.secondStage state).val
          let passes ← check keys (C, head) (C', head') output
          pure (passes = true ∧ Fails (E C tr) (E' C' tr) output))
        ≤ ε tC tP) →
    ∀ (t : ℕ)
      (adversary : Keys → Bounded t (WithHeader × WithHeader × Output)),
      Pr (do
          let ((keys, (C, head), (C', head'), output), tr) ←
            (afterIndexer index adversary).withTrace
          let passes ← check keys (C, head) (C', head') output
          let After (D : Commitment) (tr' : Trace) :=
            tr' <+: tr ∧ List.ofFn D ∈ tr'.queries
          pure (passes = true ∧ ¬ ∃ M B,
            (∀ tr', After C tr' → E C tr' = M) ∧
            (∀ tr', After C' tr' → E' C' tr' = B) ∧ ¬ Fails M B output))
        ≤ ε t 0 + δ (tI + t) := by
  with_reducible_and_instances exact @Bridge.commitmentsAnnouncedInStages Keys Model Constraints Output index tI small E E' δ ε check Fails

/-! **An accepted request is well formed, and its slot fixes it up to the score.** Take a published protocol ("The published protocols" of STATEMENTS.html), and let $\mathsf{Check}$ be the decision of its full request check (`HolographicIOP.checkAll`). Its batches conform to some batch shapes (`ExplicitProtocol.FormsBatches`) such that the following holds for all hash functions $H$, commitments $C$, $C'$, requests to prove $r$ (`ProofRequest`), proofs $\pi$ (`HolographicIOP.checkBatch`) and slot proofs $\sigma$. Let $\Gamma$ be the batch shape (`BatchShape`) at the position that the batch layout of $\pi$ gives in the list of indices (`HolographicIOP`), $L$ the number of positions of its slot tracks, and $\operatorname{len}_\Gamma(L)$ the maximum sequence length for $L$ positions (`BatchShape.longestIn`). Then
$$\mathsf{Check}^H(C, C', r, \pi, \sigma) = 1 \Rightarrow r \text{ is well formed up to } \operatorname{len}_\Gamma(L)$$
for the model class of the protocol (`ProofRequest.WellFormed`).
For a slot string $c$, let $\mathsf{slot}(c)$ be the slot number (`slotNumber`). Let $\bar r$ be $r$ with score $0$, and $\delta$ the binding error (`bindingError`). The following holds for all $t \in \mathbb N$ and $t$-query algorithms $\mathcal A$ (`Bounded`), run with $H$.

1. $\mathcal A$ returns commitments $C$, $C'$, a proof $\pi$ and, for $j = 0, 1$, a request to prove $r_j$, a slot string $c_j$ and an opening $o_j$.
2. For $j = 0, 1$, let $b_j = \mathsf{Check}^H(C, C', r_j, \pi, (c_j, o_j))$.

The adversary $\mathcal A$ _wins_ if $b_0 = b_1 = 1$, $\mathsf{slot}(c_0) = \mathsf{slot}(c_1)$ and $\bar r_0 \ne \bar r_1$. For a random oracle $H$ it wins with probability at most $\delta(t, 0)$. -/
theorem publishedSlotsBindRequests
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := (publishedProtocols files name).iop
    (∃ shapes, (publishedProtocols files name).FormsBatches shapes ∧
      ∀ hash C C' r proof part,
      (P.checkAll C C' r proof part).Passes hash →
      let B := shapes.shape (P.indexOf proof.layout)
      r.WellFormed (publishedProtocols files name).spec
        (B.longestIn B.positions)) ∧
    ∀ (t : ℕ) (adversary : Bounded t ((Commitment × Commitment) ×
        P.Proof × (Bool → ProofRequest × SlotProof))),
      Pr (do
          let ((C, C'), proof, sent) ← adversary.val
          let passes (second : Bool) :=
            let (r, part) := sent second
            decides (P.checkAll C C' r proof part)
          let slot (second : Bool) :=
            let (_, slotString, _) := sent second; slotNumber slotString
          let rest (second : Bool) :=
            let (r, _) := sent second; ({ r with score := 0 } : ProofRequest)
          pure ((← passes (second := false)) ∧ (← passes (second := true)) ∧
            slot (second := false) = slot (second := true) ∧
            rest (second := false) ≠ rest (second := true)))
        ≤ bindingError t 0 := by
  with_reducible_and_instances exact @Bridge.publishedSlotsBindRequests files name

/-! **At temperature 256 and sum levels 4 to 64, an accepted output is one of few, apart from permissive seeds.** For the names $\nu$ of published protocols (`ProtocolName`) there are extractors $\mathcal E_\nu, \mathcal E'_\nu$ (`PublishedExtractors`), the same for all auxiliary files (`AuxiliaryFiles`), that are interoperable (`PublishedExtractors.AreInteroperable`), with which the published protocols are knowledge sound for many proofs (`PublishedProtocols.AreKnowledgeSoundForMany`, `knowledgeErrorForMany`) and each is refined knowledge sound (`ExplicitProtocol.IsRefinedKnowledgeSound`), and such that the following holds for each published protocol $P$, with name $\nu$ and model class $s$, and all $L, \lambda, t_{\mathcal C}, t_{\mathcal P}, k \in \mathbb N$.
Take an adversary $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) without input, whose cheating committer $\tilde{\mathcal C}$ is a $t_{\mathcal C}$-query algorithm (`Bounded`) and whose cheating prover $\tilde{\mathcal P}$ is an adaptive $(t_{\mathcal P}, k)$-algorithm (`BoundedAdaptive`). All algorithms query a hash function $H$.

1. The trace $\mathsf{tr}$ (`Trace`) records the queries and answers of this step, in which $\tilde{\mathcal C}$ names a commitment $C$ to the model, a prompt $x$ of $|x|$ tokens, and hands a state $\mathsf{st}$ on.
2. A seed $\kappa$ is drawn uniformly from $\{0, \dots, 2^{256} - 1\}$.
3. $\tilde{\mathcal P}$ runs on $\mathsf{st}$ and $\kappa$, with submissions $(r, C', \pi, \sigma)$ of a request to prove $r$ (`ProofRequest`), a commitment $C'$ to the safeguard, a proof $\pi$ (`HolographicIOP.checkBatch`) and a slot proof $\sigma$. For each it learns whether the submission is _accepted_: the full request check (`HolographicIOP.checkAll`) decides yes on $(C, C', r, \pi, \sigma)$.

A submission is _in scope_ if $r$ has an underlying request (`ProofRequest.Carries`) with prompt $x$, seed $\kappa$, temperature $256$, an output $y$ of $m$ tokens with $|x| + m \le L$, and a sum level $a \in \{4, 8, 16, 32, 64\}$ (`KL.Eval.Score`).
The adversary _wins_ if some submission in scope is accepted for which the following fails. The extracted model $M = \mathcal E_\nu(C, \mathsf{tr})$ is a member of $s$ (`KL.Eval.IsMember`), and for its model behavior $R$ under $s$ (`KL.Eval.eval`) and the noise numbers $N_\kappa$ of the seed (`KL.Eval.noiseNumber`), the set $G = \operatorname{Low}(R, N_\kappa, x, m, a)$ of low-gap outputs (`closeReplies`) and the bound $\mathsf{Bnd}$ on them (`replyBound`) satisfy
$$y \in G \ \wedge\ |G| < 2^\lambda \mathsf{Bnd}(m, a).$$
Let $\varepsilon$ be the knowledge error for many proofs (`knowledgeErrorForMany`), $\mathsf{perm}$ the worst-case fraction of permissive seeds (`permissiveShare`), $\Lambda$ the set of the model behaviors under $s$ of all weights of the IOP of $P$, and $N$ the map $\kappa \mapsto N_\kappa$. For a random oracle $H$ (`Prob`) the adversary wins with probability at most
$$\varepsilon(1, t_{\mathcal C}, t_{\mathcal P}, k) + \mathsf{perm}(\Lambda, L, \lambda, N).$$ -/
theorem acceptedOutputsAreOneOfFew :
    ∃ X : PublishedExtractors, ∀ files, let S := publishedProtocols files
    (X.AreInteroperable S ∧
      S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ name, let P := S name
    ∀ (L s : ℕ),
    let Submission := ProofRequest × Commitment × P.iop.Proof × SlotProof
    let respond (C : Commitment) : Submission → DeterministicAlgorithm Bool
      | (r, C', proof, part) => decides (P.iop.checkAll C C' r proof part)
    let behavior w := Eval.eval P.spec (P.model w)
    ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit (Commitment × List ℕ)
      tC ((seed : ℕ) → BoundedAdaptive tP k Submission Bool)),
    Pr (do
        let (((C, prompt), state), tr) ←
          (adversary.firstStage ()).val.withTrace
        let draw ← RandomizedAlgorithm.sample (2 ^ 256 - 1) .done
        let seed : ℕ := draw.val
        let responses ←
          (adversary.secondStage state seed).val.submissions (respond C)
        pure (∃ request rest, ((request, rest), true) ∈ responses ∧
          ∃ r, request.Carries r ∧
          (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧
            r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧
            ¬ ∃ M ∈ X.model name C tr, Eval.IsMember P.spec M ∧
              let m := r.reply.length
              let close := closeReplies (Eval.eval P.spec M)
                (Eval.noiseNumber seed) prompt m a
              r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      ≤ knowledgeErrorForMany 1 tC tP k +
        permissiveShare (.range behavior) L s Eval.noiseNumber := by
  with_reducible_and_instances exact @Bridge.acceptedOutputsAreOneOfFew

end Statements.Surface
