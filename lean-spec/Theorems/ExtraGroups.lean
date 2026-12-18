-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.ScoredRecords
import Proofs.Groups.Near
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL
open KL.Eval (Scored)

/-! **A record group that passes the aggregate score test has bounded logit gaps.** Let a record group (`sampleOf`) pass the aggregate score test (`aggregateScoreTest`). Fix a standard decoding rule (`IsStandard`) and a model behavior (`KL.Eval.Run`), under which met scores, logit gaps and capped-gap losses are taken. Let each client record that has its three numbers, meant as score parameters, witness some met score (`ShowsMetScore`). Let $R$ be the list of the client records that aren't trial records. For a list $S$ of client records, $L(S)$ is its capped-gap loss (`lossOf`) and $M(S)$ its number of output tokens (`outputTokens`). Then the following holds.
- Every client record has these three numbers.
- A client record has capped-gap loss $0$ if it is marked as too long, or if its prompt and output together exceed the record group's bound on lengths by more than one token.
- No client record in $R$ has an empty output or an empty termination note.
- The client records in $R$ of positive temperature have pairwise different seeds, read in full as numbers in base $256$.
$$L(R) \le 1024\, (M(R) / 5 + 8\, |R|).$$
Let $F$ consist of the client records in $R$ whose termination note is `finished`, and $F'$ of those in $F$ that aren't marked as cut short and have temperature $0$ or $256$. A client record in $F$ with a single output token has capped-gap loss less than $512$. At most $3 + 24\, |F'| / 1000$ client records in $F'$ have a last logit gap (`gapsOf`) of $512$ or more.
Let $X$ be the set of the client records in which the first number $G$ of these three exceeds $64 (m + 128)$, where $m$ is the number of tokens of the output. Write $S \cap X$ and $S \setminus X$ for the sublists of a list $S$. Then
$$|R \cap X| \le 3 + 64\, |R| / 1000, \qquad M(R \cap X) \le M(R) / 20.$$
At least one of the record samples at the temperatures $0$ and $256$ has $30$ or more client records. The rest holds for each such record sample $S$. At least a fifth of its client records have no logit gap above $2816$, and
$$64\, |S| \le M(S) \le 1024\, |S|, \qquad L(S) \le 228\, M(S).$$
$$|S \cap X| \le 1 + |S| / 100,$$
$$M(S \cap X) \le \min(M(S) / 20,\; 1024 + M(S) / 250),$$
$$L(S \setminus X) + 128\, M(S \cap X) \le 31\, (M(S) + 128\, |S|).$$
With $L(r)$ and $M(r)$ for the list that has only the client record $r$,
$$\sum_{r \in S} \min\left(\frac{L(r)}{M(r) + \min(M(r), 128)},\; 128\right) \le 31\, |S|.$$ -/
theorem passingGroupsHaveSmallGaps (group : KL.Final.Record)
    (passes : descriptionVerifier.aggregateScoreTest (K := validityChecker) group)
    (D : Scored) (standard : IsStandard D) (run : Eval.Run)
    (valid : ∀ r ∈ group.lines, r.score.isSome →
      ∃ score, ShowsMetScore D run r score) :
    let R := group.lines.filter (!·.probe)
    let L := lossOf run
    let M := outputTokens
    (∀ r ∈ group.lines, r.score.isSome ∧ (r.beyond.isSome ∨
      group.edge + 1 < r.prompt.length + M [r] → L [r] = 0)) ∧
    (∀ r ∈ R, r.reply ≠ [] ∧ r.ending ≠ "") ∧
    ((R.filter (·.temperature ≠ 0)).map
      fun r => Nat.ofDigits 256 (r.seed.toList.map (·.toNat))).Nodup ∧
    5 * L R ≤ 1024 * (M R + 40 * R.length) ∧
    let F := R.filter (·.ending = "finished")
    let F' := F.filter fun r => !r.cut ∧ r.temperature ∈ [0, 256]
    (∀ r ∈ F, M [r] = 1 → L [r] < 512) ∧
    (F'.countP fun r => (gapsOf run r).getLast?.any (512 ≤ ·)) ≤
      3 + 24 * F'.length / 1000 ∧
    let X (r : KL.Final.Line) : Bool :=
      let (G, _) := r.score.getD 0
      64 * (M [r] + 128) < G
    R.countP X ≤ 3 + 64 * R.length / 1000 ∧
    M (R.filter X) ≤ M R / 20 ∧
    let samples := ([0, 256].map (sampleOf group)).filter
      (30 ≤ ·.length)
    samples ≠ [] ∧ ∀ S ∈ samples,
      64 * S.length ≤ M S ∧ M S ≤ 1024 * S.length ∧
      L S ≤ 228 * M S ∧
      S.length ≤
        5 * (S.countP fun r => (gapsOf run r).all (· ≤ 2816)) ∧
      S.countP X ≤ 1 + S.length / 100 ∧
      M (S.filter X) ≤ min (M S / 20) (1024 + M S / 250) ∧
      L (S.filter (!X ·)) + 128 * M (S.filter X) ≤
        31 * (M S + 128 * S.length) ∧
      (S.map fun r =>
        min ((L [r] : ℚ) / (M [r] + min (M [r]) 128 : ℕ)) 128).sum ≤
        31 * S.length := by
  with_reducible_and_instances exact @Proved.passingGroupsHaveSmallGaps group passes D standard run valid

/-! **Non-vacuity: some record group passes the aggregate score test.** There are a record group of $30$ client records that passes the aggregate score test (`aggregateScoreTest`), a standard decoding rule (`IsStandard`) and a model behavior whose logits are all $0$, with the following property. Each client record has temperature $0$ and $64$ output tokens, and witnesses the met score with sum level $8$, outlier level $0$ and end bit $1$ (`ShowsMetScore`). -/
theorem someGroupPassesTheTest :
    ∃ (group : KL.Final.Record) (D : Scored) (R : Eval.Run),
      descriptionVerifier.aggregateScoreTest (K := validityChecker) group ∧
      group.lines.length = 30 ∧
      IsStandard D ∧ (∀ text u, R.logits text u = 0) ∧
      ∀ r ∈ group.lines, r.temperature = 0 ∧ r.reply.length = 64 ∧
        ShowsMetScore D R r ⟨some 8, some 0, true⟩ := by
  with_reducible_and_instances exact @Proved.someGroupPassesTheTest

end Statements
