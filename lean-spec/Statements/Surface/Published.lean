-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.ClassNames
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The published protocols and their claims.** Each _published protocol_ has a name $\nu$.

Its _protocol claim_ has a class name (`ClassName`), a list of _declared lengths_ of requests, each with a _batch size_, and a proof bound (`ProofBound`). No theorem says which length variant has which number.
Two names _share_ a role (`Role`) if their class names have the same representative for it. The protocol `bf16To128KRestricted` is _restricted_: in the code of "The published protocols" of STATEMENTS.html it has no specified provers (`ExplicitProtocol`), so all statements on specified provers are empty for it. Its provers are in "Restricted length variants for long token sequences in bf16" of STATEMENTS.html and, on shared commitments, in "Linked use: batches and same-weights proofs on shared commitments" of STATEMENTS.html. -/
inductive ProtocolName
  | fastest | fastestPacked | fastestQuiet | fastestClassifier
  | fastestTo8K | fastestPackedTo8K | fastestClassifierTo8K | fastestTo256K
  | bf16 | bf16Packed | bf16Classifier
  | bf16To8K | bf16PackedTo8K | bf16ClassifierTo4K
  | bf16To128K | bf16To128KRestricted
  | bf16Alone | bf16AloneTo8K
  | hiddenBf16 | hiddenBf16To8K
  | hidden | hiddenTo8K | hiddenTo128K
structure ProtocolClaim where
  className : ClassName
  lengthsAndBatchSizes : List (ℕ × ℕ)
  bound : ProofBound
def ProtocolName.claim : ProtocolName → ProtocolClaim
  | fastest | fastestPacked => ⟨.fastest, [(1024, 344)], ⟨19342, 18989⟩⟩
  | fastestQuiet => ⟨.fastestQuiet, [(1024, 344)], ⟨19342, 18989⟩⟩
  | fastestClassifier => ⟨.fastestClassifier, [(1024, 168)], ⟨19342, 18989⟩⟩
  | fastestTo8K => ⟨.fastest,
    [(1024, 344), (2048, 152), (4096, 64), (8191, 24)], ⟨19342, 18989⟩⟩
  | fastestPackedTo8K => ⟨.fastest,
    [(1024, 344), (2304, 136), (4096, 64), (8191, 24)], ⟨19342, 18989⟩⟩
  | fastestClassifierTo8K => ⟨.fastestClassifier,
    [(1024, 168), (2048, 80), (4096, 32), (8191, 8)], ⟨19342, 18989⟩⟩
  | fastestTo256K => ⟨.fastest,
    [(16384, 8), (32768, 4), (65536, 2), (131072, 1), (262144, 1)],
    ⟨18990, 18989⟩⟩
  | bf16 | bf16Packed => ⟨.bf16, [(1024, 104)], ⟨20086, 10340⟩⟩
  | bf16Classifier => ⟨.bf16Classifier, [(1024, 48)], ⟨20086, 10340⟩⟩
  | bf16To8K => ⟨.bf16,
    [(1024, 104), (2048, 48), (4096, 16), (8191, 8)], ⟨20086, 10340⟩⟩
  | bf16PackedTo8K => ⟨.bf16,
    [(1024, 104), (2304, 40), (4096, 16), (8191, 8)], ⟨20086, 10340⟩⟩
  | bf16ClassifierTo4K => ⟨.bf16Classifier,
    [(1024, 48), (2048, 24), (4096, 8)], ⟨20086, 10340⟩⟩
  | bf16To128K | bf16To128KRestricted => ⟨.bf16Long,
    [(16384, 8), (32768, 4), (65536, 2), (131072, 1)], ⟨19707, 10340⟩⟩
  | bf16Alone => ⟨.bf16Alone, [(1024, 104)], ⟨20086, 10340⟩⟩
  | bf16AloneTo8K => ⟨.bf16Alone,
    [(1024, 104), (2048, 48), (4096, 16), (8192, 8)], ⟨20086, 10340⟩⟩
  | hiddenBf16 => ⟨.hiddenBf16, [(1024, 104)], ⟨17703, 7972⟩⟩
  | hiddenBf16To8K => ⟨.hiddenBf16,
    [(1024, 104), (2048, 48), (4096, 16), (8192, 8)], ⟨17703, 7972⟩⟩
  | hidden => ⟨.hidden, [(1024, 288)], ⟨19342, 18989⟩⟩
  | hiddenTo8K => ⟨.hiddenTo8K,
    [(1024, 288), (4096, 48), (8191, 16)], ⟨19342, 18989⟩⟩
  | hiddenTo128K => ⟨.hiddenTo128K,
    [(16384, 8), (32768, 4), (65536, 2), (131072, 1)], ⟨19342, 18989⟩⟩
abbrev ProtocolName.Shares (name other : ProtocolName) (role : Role) : Prop :=
  name.claim.className.sharing role = other.claim.className.sharing role
abbrev ProtocolName.IsRestricted (name : ProtocolName) : Prop :=
  name = bf16To128KRestricted

/-! **The type of the published protocols.** For each name $\nu$ (`ProtocolName`), this type has an explicit protocol $P_\nu$ (`ExplicitProtocol`). -/
abbrev PublishedProtocols : Type 1 := ProtocolName → ExplicitProtocol

/-! **Extractors for the published protocols.** _Extractors for the published protocols_ are functions $\mathcal E_\nu, \mathcal E'_\nu$ for each name $\nu$ of a published protocol (`ProtocolName`). For commitments $C, C'$ (`Commitment`) and a trace $\mathsf{tr}$ (`Trace`), $\mathcal E_\nu(C, \mathsf{tr})$ is a model (`KL.Eval.LanguageModel`) or $\bot$, and $\mathcal E'_\nu(C', \mathsf{tr})$ a constraint set (`KL.Eval.ConstraintSet`) or $\bot$. -/
structure PublishedExtractors where
  model : ProtocolName → Commitment → Trace → Option KL.Eval.LanguageModel
  constraints :
    ProtocolName → Commitment → Trace → Option KL.Eval.ConstraintSet

/-! **Submissions, their verifier and their extraction.** Take published protocols (`PublishedProtocols`). A _submission_ consists of a name $\nu$ (`ProtocolName`), a commitment $C'$ to the constraints, a request to prove $r$ (`ProofRequest`), a proof $\pi$ for the IOP of $\nu$ (`HolographicIOP.checkBatch`) and a slot proof $\sigma$ (`HolographicIOP.checkSlot`), written $\mathsf{sub} = (\nu, C', r, \pi, \sigma)$.
For a hash function $H$ and a commitment $C$ (`Commitment`), $\mathsf{Resp}^H(C, \mathsf{sub})$ is $1$ if the full request check of the IOP of $\nu$ (`HolographicIOP.checkAll`) decides yes (`decides`) on $(C, C', r, \pi, \sigma)$, and $0$ otherwise.
Take extractors $\mathcal E_\nu, \mathcal E'_\nu$ (`PublishedExtractors`), $l \in \mathbb N$, commitments $C, C'_1, \dots, C'_l$ and a trace $\mathsf{tr}$ (`Trace`). Let $M = \mathcal E_\nu(C, \mathsf{tr})$ and $B = \mathcal E'_\nu(C', \mathsf{tr})$. Let $s_\nu$ be the model class of the protocol of $\nu$, $\mathsf{enc}_{s_\nu}$ its encoding of requests (`encode`), and $\mathsf{Mod}_{s_\nu}$, $\mathsf{Holds}_{s_\nu}$ the predicates of its relation (`classRelation`). _Extraction succeeds_ for $\mathsf{sub}$ if both of the following hold.

- $M \ne \bot$, $\mathsf{Mod}_{s_\nu}(M)$, and $r$ meets its score for $s_\nu$ and $M$ (`ProofRequest.MeetsScore`).
- If $C' \in \{C'_1, \dots, C'_l\}$, then $B \ne \bot$ and some request $\hat r$ with safeguard bits (`Request`) has $\mathsf{enc}_{s_\nu}(\hat r) = r \wedge \mathsf{Holds}_{s_\nu}(M, B, \hat r)$. -/
structure PublishedProtocols.Submission (S : PublishedProtocols) where
  name : ProtocolName
  safeguardCommitment : Commitment
  request : ProofRequest
  proof : (S name).iop.Proof
  part : SlotProof
def PublishedProtocols.respond
    (S : PublishedProtocols) (C : Commitment)
    (x : S.Submission) : DeterministicAlgorithm Bool :=
  decides ((S x.name).iop.checkAll C x.safeguardCommitment x.request
    x.proof x.part)
def PublishedProtocols.ExtractionSucceeds
    (S : PublishedProtocols) (X : PublishedExtractors) {l : ℕ} (C : Commitment)
    (named : Fin l → Commitment) (tr : Trace) (x : S.Submission) : Prop :=
  let (s, C') := ((S x.name).spec, x.safeguardCommitment)
  ∃ M ∈ X.model x.name C tr, KL.Eval.IsMember s M ∧
    x.request.MeetsScore s M ∧
    (C' ∈ Set.range named → ∃ B ∈ X.constraints x.name C' tr,
      ∃ y, encode s y = x.request ∧ (classRelation s).Holds M B y)

/-! **Knowledge soundness with an unbounded extractor for many proofs, under any keys and link proofs.** Published protocols (`PublishedProtocols`) are _knowledge sound for many proofs_ with extractors (`PublishedExtractors`) and error $\varepsilon \colon \mathbb N^4 \to [0, \infty]$ if the following holds for all $l, t_{\mathcal C}, t_{\mathcal P}, k \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ with state $\mathsf{st}$ (`StatefulAdversary`). The cheating committer is a $t_{\mathcal C}$-query algorithm without input (`Bounded`), and the cheating prover is an adaptive $(t_{\mathcal P}, k)$-algorithm (`BoundedAdaptive`).
The cheating committer returns commitments $C, C'_1, \dots, C'_l$ (`Commitment`) with trace $\mathsf{tr}$. The cheating prover then makes submissions, which their verifier for $C$ answers (`PublishedProtocols.Submission`, `AdaptiveAdversary.submissions`). Let $W$ be the event that some accepted submission has no successful extraction for $C, C'_1, \dots, C'_l$ and $\mathsf{tr}$. For a random oracle (`Pr`),
$$\Pr[W] \le \varepsilon(l, t_{\mathcal C}, t_{\mathcal P}, k).$$ -/
def PublishedProtocols.AreKnowledgeSoundForMany
    (S : PublishedProtocols) (X : PublishedExtractors)
    (ε : (l tC tP k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (l tC tP k : ℕ) (adversary : StatefulAdversary Unit
      (Commitment × (Fin l → Commitment)) tC
      (BoundedAdaptive tP k S.Submission Bool)),
    Pr (do
        let (((C, named), state), tr) ← (adversary.firstStage ()).val.withTrace
        let responses ←
          (adversary.secondStage state).val.submissions (S.respond C)
        pure (∃ submission, (submission, true) ∈ responses ∧
          ¬ S.ExtractionSucceeds X C named tr submission))
      ≤ ε l tC tP k

/-! **A commitment binds the committer to one value.** Let $\mathsf{Com}$ be a deterministic algorithm (`DeterministicAlgorithm`) that, from a secret $x$ and randomness $\theta$ and under a hash function $H$, computes a commitment $\mathsf{Com}^H(x; \theta)$ (`Commitment`). Let $\mathsf{val}$ map secrets to values, and let an extractor $\mathcal E$ map a commitment $C$ and a trace $\mathsf{tr}$ (`Trace`) to a value or $\bot$. The commitment _binds the committer to one value_ with $\mathcal E$ and error $\varepsilon \colon \mathbb N^2 \to [0, \infty]$ if the following holds for all $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`), a $t_{\mathcal C}$-query cheating committer without input and a $t_{\mathcal P}$-query cheating prover (`Bounded`).
All algorithms query $H$.

1. The trace $\mathsf{tr}$ records the queries and answers of this step, in which $\tilde{\mathcal C}$ names a commitment $C$, and hands a state $\mathsf{st}$ on.
2. $\tilde{\mathcal P}$, given $\mathsf{st}$, returns a secret $x$ and randomness $\theta$.

The adversary _wins_ if $\mathsf{Com}^H(x; \theta) = C$ and $\mathcal E(C, \mathsf{tr}) \ne \mathsf{val}(x)$. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P})$ (`Pr`). -/
def BindsToValues {Secret Randomness Value : Type}
    (commit : Secret → Randomness → DeterministicAlgorithm Commitment)
    (value : Secret → Value)
    (extractor : Commitment → Trace → Option Value)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary Unit Commitment tC
        (Bounded tP (Secret × Randomness))),
    Pr (do
        let ((C, state), tr) ← (adversary.firstStage ()).val.withTrace
        let (secret, randomness) ← (adversary.secondStage state).val
        let recomputed ← commit secret randomness
        pure (recomputed = C ∧ extractor C tr ≠ some (value secret)))
      ≤ ε tC tP

end Statements.Surface
