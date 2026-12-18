-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The family wide: windows, joined heads, further norms, constant channels and ranked experts (KL.Broad). -/
import Protocol.Hiding.Blocks
namespace Readable.Menu.Broad
open List Model
open KL.Ints (exp sigmoid coarse fine)
variable [M : Outline] [Reach]

def axles : P Axles := return ⟨"wide", "wide/", axis "one_query" 1, [← bounded "wide_head0" 32, axis "head1" 2, axis "head2" 2],
  [← bounded "wide_expert" (256 / M.cards)]⟩
def dense (layer : String) : P Axes := return (← inParts "wide_dense" (2 ^ 15) 128 s!"{layer}/wide/dense") ++ inGroup
def routed : P Axes := return (← bounded "wide_group" 64) :: inGroup
def chosen (layer : String) : P Axis := bounded "wide_rank" 8 s!"{layer}/wide/chosen"
def angles := axis "angles" 2
def rank := axis "wide_rank" 8
def declared (i : ℕ) : P (List Shape) := do
  let A ← axles; let layer := s!"layer{i}"; let N ← dense layer; discard (chosen layer)
  A.declared layer N (← routed)
    [(← view layer "wide" "o", "second_o", A.queries, 2), (← view layer "wide" "down", "second_down", N, 1)]

/-! ## Further norms -/
/-- The kind of a further norm is off with its block. -/
def further (x : Site) (name : String) : P Site := do
  let y ← x.kind name; pure { y with m.slot.masks := y.m.slot.masks ++ x.m.slot.masks }
/-- a times ⌊target / (⌊√(squares + eps)⌋ + 1)⌋ if the kind is on, plus a times a plain word. -/
def normed (y : Site) (name : String) (squares : Tensor) (on : Axes) (a : Tensor) : Roots Tensor := do
  let roots ← y.words s!"{name}/roots" on [("root", 51), ("left", 52), ("spare", 52)]
  let t ← y.words s!"{name}/factors" on [("m", 20), ("rest", 51), ("room", 51)]
  rule (roots "left" + roots "spare" - 2 * roots "root")
  Site.quotient t (← y.word s!"{name}_target") (roots "root" + 1)
  let eps ← y.word s!"{name}_eps"
  modify (· ++ [roots "root" * roots "root" + roots "left" - squares - eps])
  pure (t "m" * a + (← y.word s!"plain_{name}") * a)
/-- Of q or k, by weighed squares over the heads that share a norm. -/
def headNorm (x : Site) (name : String) (sums : Atom) : Roots Tensor := do
  let y ← further x name; let own : Tensor ← y.m.own sums
  let others := x.heads.map fun a => { a with name := "other_" ++ a.name }
  let each := ((← y.word s!"{name}_weights" x.keys) * own * own).summed (x.query :: pair :: coordinate)
  normed y name (((← y.word s!"{name}_together" (x.heads ++ others)) * each.rename x.heads others).summed others) x.heads sums
/-- Of an output a, by the length of the sums of a second matrix, which are returned too. -/
def outputNorm (x : Site) (name : String) (input : View → P Tensor) (on : Axes) (a : Tensor) : Roots (Tensor × Tensor) := do
  let y ← further x name
  let sums : Tensor ← y.store s!"second_{name}/sums" (((← input y.m) * (← x.weight s!"second_{name}")).summed on) M.channels
  pure (← normed y name ((sums * sums).summed M.channels) [] a, sums)

/-! ## Ranked experts -/
/-- The best logit, and each expert's gap under it, with ties broken by the experts' numbers. -/
def gaps (x : Site) (sums best : Tensor) : R (Tensor × Tensor) := do
  let E := share :: x.experts
  let logits : Tensor ← stored "logits" (sums + ((← x.word "bias" E) - 2 ^ 41)) (x.m.tokens.take 3 ++ E ++ [pos])
  let choice ← x.words "choice" [] [("expert", 8)]
  pure (best, 256 * (best - logits) + (← counting E) - choice "expert")
/-- Lays sigmoid and exp at every expert, puts the best eight in order and gives them their shares.
Returns the one-hots of the experts by rank, and the shares. -/
def ranked (x : Site) (best gap : Tensor) : R (Tensor × Tensor) := do
  let E := share :: x.experts; let later := axis "other_rank" 8; let leader := axis "leader" 2; let eight := axis "eight" 8
  let picks ← table s!"{x.layer}/picks" [] [x.m.slot, span] [rank] (bare E) pos [("on", 1)] (hashed := true)
  rule ((picks "on").summed E - 1)
  rule ((← narrowed (picks "on") E[1]!).summed E - 1)
  let picked ← narrowed (picks "on") E[1]!
  let t ← table s!"{x.layer}/lines" [] [x.m.slot, span] E [] pos
    (curveFields (sigmoid.finer 8) 12 12 "sigmoid_" ++ curveFields (exp.finer 18) 11 0 "exp_" ++ [("margin", 66)])
  let (logit, form) ← curveRules t (sigmoid.finer 8) "sigmoid_"; let (argument, factor) ← curveRules t (exp.finer 18) "exp_"
  let height := form (KL.Ints.share.finer 8)
  let level := (t "sigmoid_low").from 24 - 2 ^ 15 + 2 ^ 30 +
    2 ^ 16 * (t "sigmoid_above" + t "sigmoid_over" - t "sigmoid_below" - t "sigmoid_under")
  let r ← x.words "ranks" [rank] [("step", 66), ("sigmoid", 12), ("level", 31), ("power", 23), ("score", 24)]
  let s ← x.words "shares" [rank] [("m", 16), ("rest", 56), ("room", 56)]
  t.rule (gap - argument)
  t.zeroProduct (t "exp_below") (2 ^ 40 - 1 - t "exp_low")
  rule ((t "exp_below").summed E - 1)
  t.rule (256 * (best - (← x.word "lift")) - (argument + logit))
  -- Each rank's key is a step, plus one, over the next. The last step is from -2 ^ 51.
  t.rule (((← x.word "by_sigmoid") * height + (← x.word "bonus" E)) * 2 ^ 51 - (r "step").fix [rank] 7 -
    (argument + t "margin" - 2 ^ 51 - 2 ^ 65))
  let below : Tensor ← marking [rank, later] fun i => i / 8 ≤ i % 8 ∧ i % 8 < 7
  rule (picked.summed [rank] - (t "margin").plane 65)
  rule ((picked * (t "margin" + 2 ^ 69 * (height + 2 ^ 12 * level))).summed E -
    ((below * (r "step" + 1).rename [rank] [later]).summed [later] + 2 ^ 65) - 2 ^ 69 * (r "sigmoid" + 2 ^ 12 * r "level"))
  let power : Tensor ← stored "powers" (factor (coarse.finer 18) * factor (fine.finer 18))
  rule ((picked * power).summed E - r "power")
  -- A later rank is near one of the first two if their logits differ by at most a fiftieth of the larger size.
  let near ← x.words "near" [leader, later] [("upper", 40), ("lower", 40), ("on", 1)]
  let leads : Tensor ← mapOf [leader] [rank] [0, 1]; let signed := r "level" - 2 ^ 30
  let upper := (leads * signed).summed [rank]; let lower := signed.rename [rank] [later]
  rule (2 ^ 39 + 50 * lower - 49 * upper - near "upper")
  rule (2 ^ 39 + 49 * lower - 50 * upper - near "lower")
  near.bit (2 * near "on" - (near "upper").plane 39 - (near "lower").plane 39)
  -- Words say how a score is mixed, and what divides it.
  let w := (← x.word "rule" [eight, rank]).fix [eight]; let total := s "rest" + s "room" + 1
  rule (w 0 + w 1 * r "sigmoid" + w 2 * r "power" - r "score")
  let nearer := leads * (← marking [leader, later] fun i => i / 8 ≤ i % 8) * near "on" * (r "power").rename [rank] [later]
  rule (w 3 + w 4 * power.summed E + w 5 * (r "score").summed [rank] - total + w 6 * nearer.summed [leader, later])
  rule (s "m" * total + (s "rest" - 2 ^ 32 * r "score"))
  let live ← chosen x.layer
  let shares ← x.store "wide/shares" (← narrowed (s "m") live) [live]
  pure ((← narrowed picked live).rename [share] [owner], shares)

/-- A layer picks one of two tables of angles or none, may join neighbouring heads, and takes a word by distance off scores. -/
def block (x : Site) (distance : Tensor) (before : Stream) : Roots Atom := do
  let D := M.channels; let N ← dense x.layer; let N' := (← chosen x.layer) :: (← routed); let partner := axis "partner" 2
  let pick ← x.word "pick" [angles]; let turn (a : Tensor) : P Tensor := return (pick * (← inSlot a)).summed [angles]
  let qkv ← x.project (← x.m.own before.features) ((← turn x.cos) + (← x.word "still")) (← turn x.sin) 31 (headNorm x)
  let apart := distance.axes.removeAll [row, fold, pos, key]
  let o ← x.attend qkv (curveFields exp 14 0) (2 ^ 22) (fun t => do
      let (gap, form) ← curveRules t exp
      t.zeroProduct (t "below") (2 ^ 22 - 1 - t "low")
      pure ⟨gap, form coarse, form fine, ← stored "at_top" (t "below"), (t "over").plane 13⟩) fun products =>
    return ((← x.word "join" (x.heads ++ [partner])) * products.rename [x.heads[2]!] [partner]).summed [partner] -
      (distance * (← x.word "far" apart)).summed apart
  let (update, aside) ← outputNorm x "o" (pure <| ·.here o) x.queries ((o * (← x.weight "o")).summed x.queries)
  let V ← x.store "middle" ((← x.m.own before.wide) * (← x.m.own before.x) + update) D
  let (plain, scaled, best, gap) ← x.innerNorm V (KL.Broad.Aim.inner .whole) 10 gaps
  let (picked, shares) ← ranked (← x.kind "experts") best gap
  let (h, h') := x.halves plain scaled picked N N' [N'[1]!]; let h ← h
  let counted := ((← x.word "loudness" (N.take 2)) * h * (← x.weight "down")).summed N
  let (update, _) ← outputNorm x "down" (fun m => return ← m.own h) N counted
  let routed := shares * picked * ((← x.word "routed_loudness" [N'[1]!]) * (← h')) * (← x.weight "routed_down")
  x.store "end" ((← x.word "keep") * V + (← x.word "aside") * aside + update + routed.summed (owner :: x.experts ++ N')) D
def leave (x : Site) (V : Tensor) (norm : ℕ) (into : Stream) (roots : List Tensor := []) : R Stream := do
  let (into, wide, rest) ← x.outerNorm V (KL.Broad.Aim.outer .whole norm) into
  for a in roots do rule a (latest := [rest])
  pure { into with wide }
def family (C : Common) : P Family := do
  let A ← axles; let inner := M.channels.tail.dropLast
  let last := (← told "model/wide/last" (M.channels.take 1)) * ((← marking inner (· + 1 = volume inner)) : Tensor)
  let x ← A.site C (angles :: allSpans :: pos :: A.heads[2]! :: coordinate) last
  let spans : Tensor ← mapOf [row, fold] [axis "spans_apart" allSpans.size] (folded.map fun (a, b) => a - b)
  let distance := spans * (← numbers [row, fold] (folded.map fun (a, b) => if a < b then 0 else 1)) *
    (← mapOf [pos, key] [axis "keys_apart" 64] ((range 1024).map fun i => 32 + i / 32 - i % 32))
  pure ⟨x.m, x.forms, x.headForm, fun given into => do leave x (← x.m.own given) 0 into,
    fun i before into => do
      let y ← x.kind "block" s!"layer{i}"; let (V, roots) ← (block y distance before).run []; leave y V 1 into roots⟩
end Readable.Menu.Broad
