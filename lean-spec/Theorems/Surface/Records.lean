-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Common
import Statements.Code.SlotsBoxes
import Proofs.Bridge.Records

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
open KL
open KL.Eval (Scored)

/-! **Score and safeguard bits take few values.** Let $s$ be a parsed class definition (`KL.Dsl.Spec`), $D$ a decoding rule (`KL.Eval.Scored`) that lists $a$ sum levels and $b$ outlier levels, and $r$ a request (`KL.Eval.Request`). Fix a list of $k$ names. Let $\mathsf{sc}$ range over scores (`KL.Eval.Score`), $\beta$ over safeguard bits with these names, $M$ over models (`KL.Eval.LanguageModel`) and $B$ over constraint sets (`KL.Eval.ConstraintSet`). Write $r[\mathsf{sc}]$ for $r$ with the score $\mathsf{sc}$. Then (`KL.Eval.IsValid`)
$$\#\left\{ (\mathsf{sc}, \beta) : \begin{array}{l} \exists M\ \exists B : B \text{ includes } D, \text{ and} \\ r[\mathsf{sc}] \text{ is valid for } s, M, B \text{ with } \beta \end{array} \right\} \le 2 a b\, 2^k.$$ -/
theorem revealedValuesAreBounded (spec : Dsl.Spec) (D : Scored)
    (names : List String) (r : Eval.Request) :
    {(score, bits) : Eval.Score × List (String × Bool) |
      bits.map Prod.fst = names ∧
      ∃ M, ∃ B : Eval.ConstraintSet,
        (∃ label, (label, .scored D) ∈ B.items) ∧
        Eval.IsValid spec M B { r with score } bits}.encard ≤
      2 * D.sum_levels.length * D.outlier_levels.length *
        2 ^ names.length := by
  with_reducible_and_instances exact @_root_.Bridge.revealedValuesAreBounded spec D names r

/-! **A record group that passes the aggregate score test has bounded logit gaps.** Let a record group (`sampleOf`) with bound $\lambda$ on lengths pass the aggregate score test ("Verifier tools (Lean)" of STATEMENTS.html). Fix a standard decoding rule (`IsStandard`) and a model behavior (`KL.Eval.Run`), under which met scores, logit gaps and capped-gap losses are taken. Let each client record that has its three numbers, meant as score parameters, witness some met score (`ShowsMetScore`). Let $A$ be the list of the client records that aren't trial records. For a list $Y$ of client records, $L(Y)$ is its capped-gap loss (`lossOf`) and $M(Y)$ its number of output tokens (`outputTokens`). For a client record $r$, $L(r)$ and $M(r)$ are those of the list $(r)$, $x_r$ is its prompt and $\tau_r$ its temperature. Sets of client records below are sublists, and $|\cdot|$ is the length of a list. Then the following holds.
- Every client record $r$ has these three numbers, and $L(r) = 0$ if $r$ is marked as too long or $|x_r| + M(r) > \lambda + 1$.
- Every $r \in A$ has $M(r) > 0$ and a nonempty termination note.
- The $r \in A$ with $\tau_r \ne 0$ have seeds with pairwise different little-endian values (`number`).
$$L(A) \le 1024\, (M(A) / 5 + 8\, |A|).$$
Let $F = \{r \in A : \text{the termination note is } \mathtt{finished}\}$ and $F' = \{r \in F : r \text{ isn't marked as cut short},\ \tau_r \in \{0, 256\}\}$. Let $g_r$ be the last logit gap of $r \in F'$ (`gapsOf`). Then
$$\forall r \in F :\quad M(r) = 1 \implies L(r) < 512,$$
$$|\{r \in F' : g_r \ge 512\}| \le 3 + 24\, |F'| / 1000.$$
Let $G_r$ be the first of the three numbers of a client record $r$, and $X$ the set of client records $r$ with $G_r > 64\, (M(r) + 128)$. Then
$$|A \cap X| \le 3 + 64\, |A| / 1000, \qquad M(A \cap X) \le M(A) / 20.$$
At least one record sample $S$ (`sampleOf`) at a temperature in $\{0, 256\}$ has $|S| \ge 30$. The rest holds for each such $S$.
$$64\, |S| \le M(S) \le 1024\, |S|, \qquad L(S) \le 228\, M(S),$$
$$|\{r \in S : \text{all logit gaps of } r \text{ are} \le 2816\}| \ge |S| / 5.$$
$$|S \cap X| \le 1 + |S| / 100,$$
$$M(S \cap X) \le \min(M(S) / 20,\; 1024 + M(S) / 250),$$
$$L(S \setminus X) + 128\, M(S \cap X) \le 31\, (M(S) + 128\, |S|).$$
$$\sum_{r \in S} \min\left(\frac{L(r)}{M(r) + \min(M(r), 128)},\; 128\right) \le 31\, |S|.$$ -/
theorem passingRecordGroupsBoundGaps (group : KL.Final.Record)
    (passes : verifierTools.aggregateScoreTest group)
    (D : Scored) (standard : IsStandard D) (run : Eval.Run)
    (valid : ∀ r ∈ group.lines, r.score.isSome →
      ∃ score, ShowsMetScore D run r score) :
    let judged (r : KL.Final.Line) : Bool := !r.probe
    let R := group.lines.filter judged
    let L := lossOf run
    let M := outputTokens
    (∀ r ∈ group.lines, r.score.isSome ∧ (r.beyond.isSome ∨
      group.edge + 1 < r.prompt.length + M [r] → L [r] = 0)) ∧
    (∀ r ∈ R, r.reply ≠ [] ∧ r.ending ≠ "") ∧
    (let sampled (r : KL.Final.Line) : Bool := r.temperature ≠ 0
    let seed (r : KL.Final.Line) : ℕ :=
      Nat.ofDigits 256 (r.seed.toList.map UInt8.toNat)
    ((R.filter sampled).map seed).Nodup) ∧
    5 * L R ≤ 1024 * (M R + 40 * R.length) ∧
    let finished (r : KL.Final.Line) : Bool := r.ending = "finished"
    let whole (r : KL.Final.Line) : Bool := !r.cut ∧ r.temperature ∈ [0, 256]
    let large (gap : ℤ) : Bool := 512 ≤ gap
    let endsLarge (r : KL.Final.Line) := (gapsOf run r).getLast?.any large
    let F := R.filter finished
    let F' := F.filter whole
    (∀ r ∈ F, M [r] = 1 → L [r] < 512) ∧
    F'.countP endsLarge ≤ 3 + 24 * F'.length / 1000 ∧
    let X (r : KL.Final.Line) : Bool :=
      let (G, _) := r.score.getD 0
      64 * (M [r] + 128) < G
    R.countP X ≤ 3 + 64 * R.length / 1000 ∧
    M (R.filter X) ≤ M R / 20 ∧
    let enough (S : List KL.Final.Line) : Bool := 30 ≤ S.length
    let clipped (gap : ℤ) : Bool := gap ≤ 2816
    let allClipped (r : KL.Final.Line) := (gapsOf run r).all clipped
    let samples := ([0, 256].map (sampleOf group)).filter enough
    samples ≠ [] ∧ ∀ S ∈ samples,
      64 * S.length ≤ M S ∧ M S ≤ 1024 * S.length ∧
      L S ≤ 228 * M S ∧
      S.length ≤ 5 * S.countP allClipped ∧
      let outside (r : KL.Final.Line) := !X r
      S.countP X ≤ 1 + S.length / 100 ∧
      M (S.filter X) ≤ min (M S / 20) (1024 + M S / 250) ∧
      L (S.filter outside) + 128 * M (S.filter X) ≤
        31 * (M S + 128 * S.length) ∧
      let share (r : KL.Final.Line) : ℚ :=
        min ((L [r] : ℚ) / (M [r] + min (M [r]) 128 : ℕ)) 128
      (S.map share).sum ≤ 31 * S.length := by
  with_reducible_and_instances exact @_root_.Bridge.passingRecordGroupsBoundGaps group passes D standard run valid

/-! **Non-vacuity: some record group passes the aggregate score test.** There are a record group of $30$ client records that passes the aggregate score test ("Verifier tools (Lean)" of STATEMENTS.html), a standard decoding rule (`IsStandard`) and a model behavior whose logits are all $0$, with the following property. Each client record has temperature $0$ and $64$ output tokens, and witnesses the met score with sum level $8$, outlier level $0$ and end bit $1$ (`ShowsMetScore`). -/
theorem someRecordGroupPasses :
    ∃ (group : KL.Final.Record) (D : Scored) (R : Eval.Run),
      verifierTools.aggregateScoreTest group ∧
      group.lines.length = 30 ∧
      IsStandard D ∧ (∀ text u, R.logits text u = 0) ∧
      ∀ r ∈ group.lines, r.temperature = 0 ∧ r.reply.length = 64 ∧
        ShowsMetScore D R r ⟨some 8, some 0, true⟩ := by
  with_reducible_and_instances exact @_root_.Bridge.someRecordGroupPasses

/-! **Request segments cover the prompt and the output.** Take a token $u_0$, a segment width $W \ge 2$ and a request $r$ (`KL.Eval.Request`). Let $m$ be the number of request segments for these and $r_0, \dots, r_{m-1}$ the segments (`requestPieces`). Write $\operatorname{prompt}$ and $\operatorname{output}$ for the prompt and the output of a request. For lists $z$, $z'$ of tokens, write $z \sqsubseteq z'$ if $z$ is a run of consecutive tokens of $z'$. For all $z$ with $|z| \le \lceil W / 4 \rceil$,
$$\begin{array}{l} z \sqsubseteq \operatorname{prompt}(r) \implies \exists j < m :\ z \sqsubseteq \operatorname{prompt}(r_j), \\ z \sqsubseteq \operatorname{output}(r) \implies \exists j < m :\ z \sqsubseteq \operatorname{output}(r_j). \end{array}$$
Take a number $e$ of added tokens, and a model behavior (`KL.Eval.Run`) with context length at least $W + 1 + e$. Let $u_0$ and all tokens of $r$ be below its vocabulary size. Then each $r_j$, $j < m$, is well formed for the start token $u_0$ and $e$ (`KL.Eval.Request.WellFormed`).
On $u_0$, $W + 1$, $j \in \mathbb{N}$, $\operatorname{prompt}(r)$ and $\operatorname{output}(r)$, the client tool that cuts out a request segment ("Verifier tools (Lean)" of STATEMENTS.html) returns prompt, output, seed and temperature of $r_j$ if $j < m$, and $\bot$ otherwise. -/
theorem requestSegmentsCover (first w : ℕ) (wide : 2 ≤ w)
    (r : Eval.Request) :
    let pieces := requestPieces first w r
    (∀ l : List ℕ, l.length ≤ w ⌈/⌉ 4 →
      (l <:+: r.prompt → ∃ x ∈ pieces, l <:+: x.prompt) ∧
      (l <:+: r.reply → ∃ x ∈ pieces, l <:+: x.reply)) ∧
    (∀ (R : Eval.Run) added, w + 1 + added ≤ R.context →
      (∀ u ∈ first :: r.text, u < R.vocab) →
      ∀ x ∈ pieces, x.WellFormed R (some first) added) ∧
    let parts (x : Eval.Request) := (x.prompt, x.reply, x.seed, x.temperature)
    ∀ k, verifierTools.cutRequest first (w + 1) k r.prompt r.reply =
      pieces[k]?.map parts := by
  with_reducible_and_instances exact @_root_.Bridge.requestSegmentsCover first w wide r

end Statements.Surface
