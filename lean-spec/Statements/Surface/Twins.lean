-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Published
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Same-weights protocols.** A _same-weights protocol_ is a tuple $\Xi = (\Pi, \mu, \mu', \mathcal D, \mathsf{Provers})$.

- $\Pi$ is an IOP (`HolographicIOP`), whose safeguards $g$ are called _reference weights_.
- $\mu$ maps weights $w$, and $\mu'$ reference weights, to models (`KL.Eval.LanguageModel`).
- $\mathcal D$, the _domain_, is a set of secrets $(w, g)$.
- $\mathsf{Provers}$ is a set of honest provers for $\Pi$ (`HolographicIOP.Provers`). -/
structure ExplicitSameWeights where
  iop : HolographicIOP
  model : iop.Weights → KL.Eval.LanguageModel
  reference : iop.Safeguard → KL.Eval.LanguageModel
  domain : Set iop.Secrets
  provers : Set iop.Provers

/-! **The relation of equal models.** In the _relation of equal models_ (`Relation`), models $M$ and constraints $M'$ are both language models (`KL.Eval.LanguageModel`), and all are members. A request to prove (`ProofRequest`) is valid for $M$ and $M'$ if and only if $M = M'$. -/
abbrev equalModels : Relation where
  Model := KL.Eval.LanguageModel
  Constraints := KL.Eval.LanguageModel
  Request := ProofRequest
  IsModel _ := True
  AreConstraints _ := True
  IsValid M M' _ := M = M'

/-! **The argument of a same-weights protocol and its provers.** Let $\Xi = (\Pi, \mu, \mu', \mathcal D, \mathsf{Provers})$ be a same-weights protocol (`ExplicitSameWeights`). The _argument_ of $\Xi$ is $\Pi$ compiled (`HolographicIOP.compile`) along $\mu$, $\mu'$ and the identity on requests, for the relation of equal models (`equalModels`), except that each key name supports one batch, which has the empty request alone (`emptyRequest`).

Honest provers $\Phi$ of $\Pi$ give the _argument prover_ of `HolographicIOP.Provers.compile` with the domain $\mathcal D$, which is _specified_ if $\Phi \in \mathsf{Provers}$. It doesn't renew: its renewal algorithm (`BatchArgument.Prover`) returns commitments whose bits are all $0$, and empty strings. -/
def ExplicitSameWeights.argument (T : ExplicitSameWeights) :
    BatchArgument equalModels :=
  { T.iop.compile (R := equalModels) T.model T.reference id with
    Supports _ batch := batch = [some emptyRequest] }
def ExplicitSameWeights.argumentProver (T : ExplicitSameWeights)
    (H : T.iop.Provers) : T.argument.Prover :=
  { H.compile (R := equalModels) (model := T.model)
      (constraints := T.reference) (request := id) with
    InDomain w m := (w, m) ∈ T.domain
    renew state := let empty := ((0, []), []); pure ((empty, empty), state) }

/-! **Accepted same-weights proofs.** Take a same-weights protocol (`ExplicitSameWeights`) with IOP $\Pi$, and a hash function $H$. A _same-weights proof_ is a tuple $\pi = (p, r, \Psi, \sigma)$ of a batch layout, a request to prove (`ProofRequest`), a proof-string tuple (`HolographicIOP.checkBatch`) and a slot proof (`HolographicIOP.checkSlot`). It is _accepted_ under commitments $C$ for the weights and $C_0$ for the reference weights, written $\mathsf{Acc}^H(C, C_0, \pi) = 1$, if the full request check of $\Pi$ (`HolographicIOP.checkAll`) decides yes (`decides`) on $(C, C_0, r, (p, \emptyset, \Psi), \sigma)$, where $\emptyset$ is the empty index key (`IndexKey`). The map $\mathsf{Acc}$ is the _check of same-weights proofs_. -/
structure ExplicitSameWeights.Proof (T : ExplicitSameWeights) where
  layout : T.iop.BatchLayout
  request : ProofRequest
  shared : SharedProof
  part : SlotProof
def ExplicitSameWeights.accepts (T : ExplicitSameWeights)
    (C C₀ : Commitment) (π : T.Proof) : DeterministicAlgorithm Bool :=
  decides (T.iop.checkAll C C₀ π.request ⟨π.layout, {}, π.shared⟩ π.part)

/-! **Knowledge soundness with an unbounded extractor, for same-weights proofs.** Take a same-weights protocol (`ExplicitSameWeights`) and extractors $\mathcal E$, $\mathcal E_0$ that map a commitment and a trace (`Trace`) to a model or $\bot$. Its proofs are _knowledge sound_ with $\mathcal E$, $\mathcal E_0$ and error $\varepsilon : \mathbb N^3 \to [0, \infty]$ if the following holds for all $t_{\mathcal C}, t_{\mathcal P}, k \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) without input, whose cheating committer $\tilde{\mathcal C}$ is a $t_{\mathcal C}$-query algorithm and whose cheating prover $\tilde{\mathcal P}$ is an adaptive $(t_{\mathcal P}, k)$-algorithm (`BoundedAdaptive`).
Let $\mathsf{Acc}$ be the check of same-weights proofs (`ExplicitSameWeights.accepts`). All algorithms query a hash function $H$.

1. The trace $\mathsf{tr}$ records the queries and answers of this step, in which $\tilde{\mathcal C}$ names commitments $C$ to the weights and $C_0$ to the reference weights, and hands a state $\mathsf{st}$ on.
2. $\tilde{\mathcal P}$ runs on $\mathsf{st}$, and the reply to a submitted proof $\pi$ is $\mathsf{Acc}^H(C, C_0, \pi)$. Let $L$ be the list of its submissions with replies (`AdaptiveAdversary.submissions`).

The adversary _wins_ if $(\pi, 1) \in L$ for some $\pi$ and it is not the case that $\mathcal E_0(C_0, \mathsf{tr}) = \mathcal E(C, \mathsf{tr}) \ne \bot$. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P}, k)$. -/
def ExplicitSameWeights.IsKnowledgeSound (T : ExplicitSameWeights)
    (E E₀ : Commitment → Trace → Option KL.Eval.LanguageModel)
    (ε : (tC tP k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
      (Commitment × Commitment) tC (BoundedAdaptive tP k T.Proof Bool)),
    Pr (do
        let (((C, C₀), state), tr) ← (adversary.firstStage ()).val.withTrace
        let responses ←
          (adversary.secondStage state).val.submissions (T.accepts C C₀)
        pure (∃ π, (π, true) ∈ responses ∧ ¬ ∃ M ∈ E₀ C₀ tr, M ∈ E C tr))
      ≤ ε tC tP k

/-! **Knowledge soundness with an unbounded extractor, for requests under a reference commitment.** Take a same-weights protocol $\Xi$ (`ExplicitSameWeights`) with its check $\mathsf{Acc}$ of same-weights proofs (`ExplicitSameWeights.accepts`), an IOP $\Pi'$ (`HolographicIOP`) with a model class $s$ (`ModelClass`), and extractors $\mathcal E_0$ of models and $\mathcal E'$ of constraint sets, which take a commitment and a trace (`Trace`) and may return $\bot$. Requests of $\Pi'$ are _knowledge sound under a reference commitment_ for $\Xi$ with $\mathcal E_0$, $\mathcal E'$ and error $\varepsilon : \mathbb N^4 \to [0, \infty]$ if the following holds for all $j, t_{\mathcal C}, t_{\mathcal P}, k \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) without input, whose cheating committer $\tilde{\mathcal C}$ is a $t_{\mathcal C}$-query algorithm and whose cheating prover $\tilde{\mathcal P}$ is an adaptive $(t_{\mathcal P}, k)$-algorithm (`BoundedAdaptive`).
Let $\mathsf{Check}^H$ be the decision of the full request check of $\Pi'$ with hash function $H$ (`HolographicIOP.checkAll`, `decides`). For commitments $C_1, \dots, C_j$ to weights and $C'$ to the constraints, the reply to a number $i \in \{1, \dots, j\}$, a request to prove $r$ (`ProofRequest`), a proof $\pi$ for $\Pi'$ (`HolographicIOP.checkBatch`) and a slot proof $\sigma$ is
$$\mathsf{Resp}^H(i, r, \pi, \sigma) = \mathsf{Check}^H(C_i, C', r, \pi, \sigma).$$
All algorithms query $H$.

1. The trace $\mathsf{tr}$ records the queries and answers of this step, in which $\tilde{\mathcal C}$ names a commitment $C_0$ to the reference weights, $C_1, \dots, C_j$, same-weights proofs $\pi_1, \dots, \pi_j$ and $C'$, and hands a state $\mathsf{st}$ on.
2. Let $A$ be the set of $i$ with $\mathsf{Acc}^H(C_i, C_0, \pi_i) = 1$.
3. $\tilde{\mathcal P}$ runs on $\mathsf{st}$ against $\mathsf{Resp}^H$. Let $L$ be the list of its submissions with replies (`AdaptiveAdversary.submissions`).

Let $\mathsf{Good}(r)$ say that $M = \mathcal E_0(C_0, \mathsf{tr})$ and $B = \mathcal E'(C', \mathsf{tr})$ aren't $\bot$, and that $r$ is the encoding (`encode`) of a request that is satisfied for $M$ and $B$ in the relation of $s$ (`classRelation`). The adversary _wins_ if $((i, r, \pi, \sigma), 1) \in L$ for some $i \in A$ and $r, \pi, \sigma$ for which $\mathsf{Good}(r)$ is false. For a random oracle $H$ it wins with probability at most $\varepsilon(j, t_{\mathcal C}, t_{\mathcal P}, k)$. -/
def ExplicitSameWeights.IsKnowledgeSoundForRequests (T : ExplicitSameWeights)
    (P : HolographicIOP) (s : KL.Dsl.Spec)
    (E₀ : Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Commitment → Trace → Option KL.Eval.ConstraintSet)
    (ε : (j tC tP k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (j tC tP k : ℕ) (adversary : StatefulAdversary Unit
      (Commitment × (Fin j → Commitment) × (Fin j → T.Proof) × Commitment) tC
      (BoundedAdaptive tP k (Fin j × ProofRequest × P.Proof × SlotProof)
        Bool)),
    let respond (C : Fin j → Commitment) C' :
        Fin j × ProofRequest × P.Proof × SlotProof →
          DeterministicAlgorithm Bool
      | (i, r, proof, part) => decides (P.checkAll (C i) C' r proof part)
    Pr (do
        let (((C₀, C, π₀, C'), state), tr) ←
          (adversary.firstStage ()).val.withTrace
        let accepts i := T.accepts (C i) C₀ (π₀ i)
        let filter := (List.finRange j).filterM accepts
        let accepted ← filter
        let responses ←
          (adversary.secondStage state).val.submissions (respond C C')
        pure (∃ i ∈ accepted, ∃ r rest, ((i, r, rest), true) ∈ responses ∧
          ¬ ∃ M ∈ E₀ C₀ tr, ∃ B ∈ E' C' tr,
            ∃ x, encode s x = r ∧ (classRelation s).Holds M B x))
      ≤ ε j tC tP k

/-! **Knowledge soundness with an unbounded extractor, for commitments that are named with the proofs.** Let $j \in \mathbb N$. For each $i$ from $1$ to $j$, take a same-weights protocol $\Xi_i$ (`ExplicitSameWeights`) with its check $\mathsf{Acc}_i$ of same-weights proofs (`ExplicitSameWeights.accepts`), an IOP $\Pi'_i$ (`HolographicIOP`) with a model class $s_i$ (`ModelClass`), and extractors $\mathcal E^0_i$ of models and $\mathcal E'_i$ of constraint sets, which take a commitment and a trace (`Trace`) and may return $\bot$. A _submission_ has an index $i$, a commitment $C$ to weights and either a same-weights proof $\pi_0$ for $\Xi_i$, or a request to prove $r$ (`ProofRequest`) with a proof $\pi$ for $\Pi'_i$ (`HolographicIOP.checkBatch`) and a slot proof $\sigma$. Fix an error $\varepsilon : \mathbb N^3 \to [0, \infty]$. _Knowledge soundness for late commitments_, with these IOPs, same-weights protocols and extractors, is the bound below, at each choice of $t_{\mathcal C}, t_{\mathcal P}, k \in \mathbb N$ and of an adversary $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) without input, whose cheating committer $\tilde{\mathcal C}$ is a $t_{\mathcal C}$-query algorithm and whose cheating prover $\tilde{\mathcal P}$ is an adaptive $(t_{\mathcal P}, k)$-algorithm (`BoundedAdaptive`).
Let $\mathsf{Check}_i^H$ be the decision of the full request check of $\Pi'_i$ with hash function $H$ (`HolographicIOP.checkAll`, `decides`). For commitments $C_0$ to the reference weights and $C'_1, \dots, C'_j$ to constraints, the replies are
$$\begin{aligned} \mathsf{Resp}^H(i, C, \pi_0) &= \mathsf{Acc}_i^H(C, C_0, \pi_0), \\ \mathsf{Resp}^H(i, C, r, \pi, \sigma) &= \mathsf{Check}_i^H(C, C'_i, r, \pi, \sigma). \end{aligned}$$
All algorithms query $H$.

1. The trace $\mathsf{tr}$ records the queries and answers of this step, in which $\tilde{\mathcal C}$ names $C_0$ and $C'_1, \dots, C'_j$, and hands a state $\mathsf{st}$ on.
2. $\tilde{\mathcal P}$ runs on $\mathsf{st}$ against $\mathsf{Resp}^H$. Let $L$ be the list of its submissions with replies (`AdaptiveAdversary.submissions`).

Let $\mathsf{Good}_i(r)$ say that $M = \mathcal E^0_i(C_0, \mathsf{tr})$ and $B = \mathcal E'_i(C'_i, \mathsf{tr})$ aren't $\bot$, and that $r$ is the encoding (`encode`) of a request that is satisfied for $M$ and $B$ in the relation of $s_i$ (`classRelation`). The adversary _wins_ if, for some $i$ and $C$, the list $L$ has an accepted submission $(i, C, \pi_0)$ and an accepted submission $(i, C, r, \pi, \sigma)$, in any order, for which $\mathsf{Good}_i(r)$ is false. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P}, k)$. -/
def ExplicitSameWeights.IsKnowledgeSoundForLateCommitments {j : ℕ}
    (T : Fin j → ExplicitSameWeights) (P : Fin j → HolographicIOP)
    (s : Fin j → KL.Dsl.Spec)
    (E₀ : Fin j → Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Fin j → Commitment → Trace → Option KL.Eval.ConstraintSet)
    (ε : (tC tP k : ℕ) → ℝ≥0∞) : Prop :=
  let Submission := Σ i,
    Commitment × ((T i).Proof ⊕ ProofRequest × (P i).Proof × SlotProof)
  ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
      (Commitment × (Fin j → Commitment)) tC
      (BoundedAdaptive tP k Submission Bool)),
    let respond C₀ (C' : Fin j → Commitment) :
        Submission → DeterministicAlgorithm Bool
      | ⟨i, C, .inl π₀⟩ => (T i).accepts C C₀ π₀
      | ⟨i, C, .inr (r, proof, part)⟩ =>
        decides ((P i).checkAll C (C' i) r proof part)
    Pr (do
        let (((C₀, C'), state), tr) ← (adversary.firstStage ()).val.withTrace
        let responses ←
          (adversary.secondStage state).val.submissions (respond C₀ C')
        pure (∃ i C π₀ r rest, (⟨i, C, .inl π₀⟩, true) ∈ responses ∧
          (⟨i, C, .inr (r, rest)⟩, true) ∈ responses ∧
          ¬ ∃ M ∈ E₀ i C₀ tr, ∃ B ∈ E' i (C' i) tr,
            ∃ x, encode (s i) x = r ∧ (classRelation (s i)).Holds M B x))
      ≤ ε tC tP k

/-! **The knowledge error under a reference commitment.** Let $\varepsilon$ be the knowledge error for many proofs (`knowledgeErrorForMany`), whose first argument is the number of commitments. For a number $j$ of commitments to weights, query bounds $t_{\mathcal C}$, $t_{\mathcal P}$ of a cheating committer and prover (`StatefulAdversary`) and a number $k$ of proofs, the _knowledge error under a reference commitment_ is
$$\varepsilon_0(j, t_{\mathcal C}, t_{\mathcal P}, k) = \varepsilon(j + 1, t_{\mathcal C}, t_{\mathcal P}, k) + j\,\varepsilon(1, t_{\mathcal C}, t_{\mathcal P}, 1).$$ -/
def knowledgeErrorUnderReference (j tC tP k : ℕ) : ℝ≥0∞ :=
  knowledgeErrorForMany (j + 1) tC tP k + j * knowledgeErrorForMany 1 tC tP 1

end Statements.Surface
