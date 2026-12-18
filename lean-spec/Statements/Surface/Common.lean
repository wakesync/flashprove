-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Batches
import Statements.CommitAndProve
import Statements.CommittedMatrices
import Statements.DecodingRules
import Statements.Equality
import Statements.Fixed
import Statements.JudgePrograms
import Statements.KeyedArgument
import Statements.Notion
import Statements.Operating
import Statements.PartialProving
import Statements.Repeated
import Statements.RequestPieces
import Statements.ScoredRecords
import Statements.Shared
import Statements.ShowingLater
import Statements.Slots
import Statements.SlotsLater
import Statements.Stable
import Statements.Testing

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Stable extractors.** An algorithm _announces_ a commitment $C$ (`Commitment`) by querying the hash function $H$ at $C$, so that the trace shows when $C$ was fixed. A function $\mathcal E$ of a commitment and a trace (`Trace`) is _stable_ with error $\delta \colon \mathbb N \to [0, \infty]$ if the following holds for all $t \in \mathbb N$ and all $t$-query algorithms $\mathcal A$ (`Bounded`) with the empty result.
Let $\mathcal A$ run with $H$, and let $\mathsf{tr}$ be its trace. The adversary $\mathcal A$ _wins_ if there are a commitment $C$ and a prefix $\mathsf{tr}'$ of $\mathsf{tr}$ such that $C$ is a query in $\mathsf{tr}'$ and $\mathcal E(C, \mathsf{tr}') \ne \mathcal E(C, \mathsf{tr})$. For a random oracle $H$ it wins with probability at most $\delta(t)$. -/
def StableExtractor {Extracted : Type}
    (extractor : Commitment → Trace → Extracted) (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (t : ℕ) (adversary : Bounded t Unit),
    Prob (do
        let (_, tr) ← adversary.val.withTrace
        pure (∃ C, ∃ tr' : Trace, tr' <+: tr ∧ List.ofFn C ∈ tr'.queries ∧
          extractor C tr' ≠ extractor C tr))
      {won | won} ≤ δ t

/-! **Extractors on commitments with header.** In a compiled argument (`HolographicIOP.compile`) a commitment $C$ (`Commitment`) comes with a header $\mathsf{hd}$, a byte string. An extractor $\mathcal E$, a function of a commitment and a trace $\mathsf{tr}$ (`Trace`), gives the function $\hat{\mathcal E}$ that _ignores the header_: $\hat{\mathcal E}((C, \mathsf{hd}), \mathsf{tr}) = \mathcal E(C, \mathsf{tr})$. -/
def ignoringHeader {Extracted : Type}
    (extractor : Commitment → Trace → Extracted) :
    Commitment × Bytes → Trace → Extracted
  | (C, _), tr => extractor C tr

/-! **Auxiliary files.** _Auxiliary files_ are strings of bytes by name, which have the circuits of the IOPs and the free bytes of labels. A circuit must be the one that a fixed compiler makes of the verifier's definitions, and pass a check against these. If it doesn't, the verifier computes without circuits, which is too large to run in practice, and for model classes with several model blocks the IOP has further messages ("Architecture hiding" of STATEMENTS.html). The theorems hold for any auxiliary files that are fixed ahead, and not picked by the prover. -/
abbrev AuxiliaryFiles : Type :=
  (fileName : String) → Option ByteArray

/-! **Requests to prove that meet their score.** Let $s$ be a model class in resolved form (`ModelClass`) and $M$ a model (`KL.Eval.LanguageModel`). A request to prove $r$ (`ProofRequest`) _meets its score_ for $s$ and $M$ if it has an underlying request $r_0$ (`ProofRequest.Carries`) such that, for the model behavior of $M$ under $s$ (`KL.Eval.eval`):

- $r_0$ is well formed (`KL.Eval.Request.WellFormed`) for the start token of $s$, if any, and no added tokens;
- each decoding rule (`KL.Eval.Scored`) in a constraint block of $s$ permits $r_0$ and is met by it (`KL.Eval.Scored.Permits`, `KL.Eval.Scored.IsMet`). -/
def ProofRequest.MeetsScore (r : ProofRequest) (s : KL.Dsl.Spec)
    (M : KL.Eval.LanguageModel) : Prop :=
  ∃ x, r.Carries x ∧ x.WellFormed (KL.Eval.eval s M) s.start 0 ∧
    ∀ B ∈ s.blocks, ∀ name (D : KL.Eval.Scored), (name, D.written) ∈ B.items →
      D.Permits x ∧ D.IsMet (KL.Eval.eval s M) x

/-! **Well-formed requests to prove.** Let $s$ be a model class in resolved form (`ModelClass`) with vocabulary size $\text{vocab}_s$ (`KL.Dsl.Spec.vocab`). For a model behavior $R$ (`KL.Eval.Run`), let $\text{vocab}_R$ be its vocabulary size, $\text{context}_R$ its context length, and $\mathsf{WF}_R$ the predicate of well-formed requests (`KL.Eval.Request.WellFormed`) for $R$, the start token of $s$, if any, and no added tokens. A request to prove $r$ (`ProofRequest`) is _well formed_ up to a length $\ell \in \mathbb{N}$ if $r$, with score $0$, has an underlying request $r_0$ (`ProofRequest.Carries`) of temperature at most $320$ such that, for all model behaviors $R$,
$$\text{vocab}_R = \text{vocab}_s \ \wedge\ \text{context}_R = \ell \implies \mathsf{WF}_R(r_0).$$ -/
def ProofRequest.WellFormed (r : ProofRequest) (s : KL.Dsl.Spec)
    (length : ℕ) : Prop :=
  ∃ x, { r with score := 0 }.Carries x ∧ x.temperature ≤ 320 ∧
    ∀ R : KL.Eval.Run, R.vocab = s.vocab → R.context = length →
      x.WellFormed R s.start 0

/-! **The knowledge error for one proof.** Let $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ be query bounds of a cheating committer and a cheating prover (`StatefulAdversary`), $t = t_{\mathcal C} + t_{\mathcal P}$ and $m = t + 2^{55}$. The _knowledge error for one proof_ is
$$\varepsilon(t_{\mathcal C}, t_{\mathcal P}) = \frac{t}{2^{128}} + \frac{47}{2^{125}} + \frac{24 (m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}} + \frac{3}{5 \cdot 2^{125}}.$$ -/
def knowledgeError (tC tP : ℕ) : ℝ≥0∞ :=
  let t : ℕ := tC + tP
  let m : ℝ≥0∞ := (t + 2 ^ 55 : ℕ)
  t / 2 ^ 128 + 47 / 2 ^ 125 +
    24 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125

/-! **The knowledge error for many proofs.** Let $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ be query bounds of a cheating committer and a cheating prover (`StatefulAdversary`). The _knowledge error for many proofs_ at $l \in \mathbb N$ commitments and $k \in \mathbb N$ proofs is, with $t = t_{\mathcal C} + t_{\mathcal P}$, $m = t + 2^{49} k$ and $j = \lfloor \max(l - 1, 0) / 7 \rfloor$,
$$\begin{aligned} &\varepsilon(l, t_{\mathcal C}, t_{\mathcal P}, k) = \frac{t}{2^{128}} + \frac{k}{2^{119}} \\ &\qquad {}+ \frac{(32 + 8 j)(m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}} + \frac{3}{5 \cdot 2^{125}}. \end{aligned}$$ -/
def knowledgeErrorForMany (l tC tP k : ℕ) : ℝ≥0∞ :=
  let t : ℕ := tC + tP
  let m : ℝ≥0∞ := (t + 2 ^ 49 * k : ℕ)
  let j : ℕ := (l - 1) / 7
  t / 2 ^ 128 + k / 2 ^ 119 + (32 + 8 * j) * (m + 1) * (m + 2) / 2 ^ 256 +
    1 / 2 ^ 250 + 3 / 5 / 2 ^ 125

/-! **The knowledge error for one protocol and many proofs.** Let $t_{\mathcal C}, t_{\mathcal P} \in \mathbb{N}$ be the query bounds of a cheating committer and a cheating prover (`StatefulAdversary`), and let $k \in \mathbb{N}$. The _knowledge error for one protocol and $k$ proofs_ is, with $t = t_{\mathcal C} + t_{\mathcal P}$ and $m = t + 2^{49} k$,
$$\begin{aligned} &\varepsilon(t_{\mathcal C}, t_{\mathcal P}, k) = \frac{t}{2^{128}} + \frac{47 k}{2^{125}} + \frac{16 (m + 1)(m + 2)}{2^{256}} \\ &\qquad\qquad {}+ \frac{1}{2^{250}} + \frac{3}{5 \cdot 2^{125}}. \end{aligned}$$
Informally, the sum is about $t / 2^{128} + k / 2^{119}$ for $t \le 2^{120}$ and $k \le 2^{28}$. -/
def knowledgeErrorForOneProtocol (tC tP k : ℕ) : ℝ≥0∞ :=
  let t : ℕ := tC + tP
  let m : ℝ≥0∞ := t + 2 ^ 49 * k
  t / 2 ^ 128 + 47 * k / 2 ^ 125 +
    16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125

/-! **The binding error.** Let $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ be query bounds of a cheating committer and a cheating prover (`StatefulAdversary`) and $m = t_{\mathcal C} + t_{\mathcal P} + 2^{49}$. The _binding error_, used for commitments that bind the committer to one value (`BindsToValues`), is
$$\delta(t_{\mathcal C}, t_{\mathcal P}) = \frac{8 (m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}}.$$
The _stability error_, for stable extractors (`StableExtractor`), at a query bound $t \in \mathbb N$ is $\delta(t, 0)$. -/
def bindingError (tC tP : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (tC + tP + 2 ^ 49 : ℕ)
  8 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250
def stabilityError (t : ℕ) : ℝ≥0∞ :=
  bindingError t 0

/-! **The zero-knowledge error.** Let $\ell, t, t', k \in \mathbb N$, and put

- $a_1 = t + t' + 2^{55} + (\ell + 1)(2^{49} + 2^{26} + 11)$ ${}+ k (2^{51} + 5 \cdot 2^{47} + 2^{27} + 9)$,
- $a_2 = (k + 8 \ell + 5)(2^{27} + 4) + 30 \ell + 12$, and
- $a_3 = 3 (2^{24} + 1)(2^{51} + 2^{48} + 2^{27})$.

The _zero-knowledge error_ for at most $\ell$ renewal steps, at query bounds $t, t'$ and $k$ proving steps (`StatefulProver.IsZeroKnowledge`), is
$$\begin{aligned} \zeta_\ell(t, t', k) &= \frac{k + \ell + 1}{2^{179}} + \frac{a_1 a_2}{2^{255}} \\ &\quad + \frac{(k + 4 \ell + 4)\, a_3 (a_1 + a_3)}{2^{379}} \\ &\quad + \frac{(k + 2 \ell + 2)(2^{26} + 2)}{2^{368}} + \frac{1}{2^{250}} \\ &\quad + \frac{k\, (3 (t + t') + (5 \cdot 2^{48} + 2^{26}) k + 2^{56})}{2^{231}}. \end{aligned}$$ -/
def zeroKnowledgeError (l t t' k : ℕ) : ℝ≥0∞ :=
  let a₁ : ℝ≥0∞ :=
    t + t' + 2 ^ 55 + (l + 1) * (2 ^ 49 + 2 ^ 26 + 11) +
      k * (2 ^ 51 + 5 * 2 ^ 47 + 2 ^ 27 + 9)
  let a₂ : ℝ≥0∞ := (k + 8 * l + 5) * (2 ^ 27 + 4) + 30 * l + 12
  let a₃ : ℝ≥0∞ := 3 * (2 ^ 24 + 1) * (2 ^ 51 + 2 ^ 48 + 2 ^ 27)
  (k + l + 1) / 2 ^ 179 + a₁ * a₂ / 2 ^ 255 +
    (k + 4 * l + 4) * a₃ * (a₁ + a₃) / 2 ^ 379 +
    (k + 2 * l + 2) * (2 ^ 26 + 2) / 2 ^ 368 + 1 / 2 ^ 250 +
    k * (3 * (t + t') + (5 * 2 ^ 48 + 2 ^ 26) * k + 2 ^ 56) / 2 ^ 231

/-! **The zero-knowledge error for single requests.** The _zero-knowledge error for single requests_, for a bound $N \in \mathbb N$ on the number of proofs, at the query bound $t \in \mathbb N$ and $k \in \mathbb N$ proofs, is
$$\zeta_N(t, k) = \begin{cases} (k + 6)\,(9 t + 3 \cdot 2^{53} (k + 16)) / 2^{231} & k \le N, \\ 1 & k > N. \end{cases}$$ -/
def singleRequestError (N t k : ℕ) : ℝ≥0∞ :=
  if k ≤ N then (k + 6) * (9 * t + 3 * 2 ^ 53 * (k + 16)) / 2 ^ 231 else 1

/-! **The entries of the first kind.** Take a list of pairs $(y, a)$ whose first components $y$ are of two kinds, with any second components $a$. Its _entries of the first kind_ are the pairs with $y$ of the first kind, in order. -/
def leftEntries {First Second Response : Type} :
    List ((First ⊕ Second) × Response) → List (First × Response)
  | [] => []
  | (.inl y, response) :: rest => (y, response) :: leftEntries rest
  | (.inr _, _) :: rest => leftEntries rest

/-! **Matrix sizes.** Here a _matrix_ is a family $X = (X_{ab})_{a, b \in \mathbb N}$ of scalars (`Scalar`). A _matrix size_ $(m, c, c_0)$ consists of numbers $m$ of rows, $c$ of columns and $c_0$ of skipped columns. -/
structure MatrixSize where
  (rows columns skipped : ℕ)

/-! **Verifier tools.** _Verifier tools_ consist of two functions, which check no proof.

- The first cuts a request segment (`requestPieces`) out of a prompt and an output, or returns nothing.
- The _aggregate score test_ passes or fails a record group (`KL.Final.Record`). -/
structure VerifierTools where
  cutRequest : (first length k : ℕ) → (prompt reply : List ℕ) →
    Option (List ℕ × List ℕ × ℕ × ℕ)
  aggregateScoreTest : KL.Final.Record → Bool

end Statements
