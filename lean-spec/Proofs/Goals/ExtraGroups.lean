-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveGroupRule
import Statements.Code.Requests
import Statements.ScoredRecords
import Proofs.Earlier.Digests
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL
open KL.Eval (Scored)

def Goal.passingGroupsHaveSmallGaps : Prop :=
  ∀ (group : KL.Final.Record)
    (passes : aggregateScoreTest  group)
    (D : Scored) (standard : IsStandard D) (run : Eval.Run)
    (valid : ∀ r ∈ group.lines, r.score.isSome →
      ∃ score, ShowsMetScore D run r score),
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
        31 * S.length

def Goal.someGroupPassesTheTest : Prop :=
    ∃ (group : KL.Final.Record) (D : Scored) (R : Eval.Run),
      aggregateScoreTest  group ∧
      group.lines.length = 30 ∧
      IsStandard D ∧ (∀ text u, R.logits text u = 0) ∧
      ∀ r ∈ group.lines, r.temperature = 0 ∧ r.reply.length = 64 ∧
        ShowsMetScore D R r ⟨some 8, some 0, true⟩

end Statements
