-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Records.lean. -/
import Statements.Surface.Common
import Statements.Code.SlotsBoxes

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
open KL
open KL.Eval (Scored)

def New.revealedValuesAreBounded : Prop :=
  ∀ (spec : Dsl.Spec) (D : Scored)
    (names : List String) (r : Eval.Request),
    {(score, bits) : Eval.Score × List (String × Bool) |
      bits.map Prod.fst = names ∧
      ∃ M, ∃ B : Eval.ConstraintSet,
        (∃ label, (label, .scored D) ∈ B.items) ∧
        Eval.IsValid spec M B { r with score } bits}.encard ≤
      2 * D.sum_levels.length * D.outlier_levels.length *
        2 ^ names.length

def New.passingRecordGroupsBoundGaps : Prop :=
  ∀ (group : KL.Final.Record)
    (passes : verifierTools.aggregateScoreTest group)
    (D : Scored) (standard : IsStandard D) (run : Eval.Run)
    (valid : ∀ r ∈ group.lines, r.score.isSome →
      ∃ score, ShowsMetScore D run r score),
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
      (S.map share).sum ≤ 31 * S.length

def New.someRecordGroupPasses : Prop :=
    ∃ (group : KL.Final.Record) (D : Scored) (R : Eval.Run),
      verifierTools.aggregateScoreTest group ∧
      group.lines.length = 30 ∧
      IsStandard D ∧ (∀ text u, R.logits text u = 0) ∧
      ∀ r ∈ group.lines, r.temperature = 0 ∧ r.reply.length = 64 ∧
        ShowsMetScore D R r ⟨some 8, some 0, true⟩

def New.requestSegmentsCover : Prop :=
  ∀ (first w : ℕ) (wide : 2 ≤ w)
    (r : Eval.Request),
    let pieces := requestPieces first w r
    (∀ l : List ℕ, l.length ≤ w ⌈/⌉ 4 →
      (l <:+: r.prompt → ∃ x ∈ pieces, l <:+: x.prompt) ∧
      (l <:+: r.reply → ∃ x ∈ pieces, l <:+: x.reply)) ∧
    (∀ (R : Eval.Run) added, w + 1 + added ≤ R.context →
      (∀ u ∈ first :: r.text, u < R.vocab) →
      ∀ x ∈ pieces, x.WellFormed R (some first) added) ∧
    let parts (x : Eval.Request) := (x.prompt, x.reply, x.seed, x.temperature)
    ∀ k, verifierTools.cutRequest first (w + 1) k r.prompt r.reply =
      pieces[k]?.map parts

end Statements.Surface
