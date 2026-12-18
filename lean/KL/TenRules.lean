-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenRules.lean: the rules of functions/ints under public settings (rules.py). -/
import KL.TenDeviceRules
import KL.Math
namespace KL.Ten
open Finset Spec Ints Nemotron
open Llama (pA cA member atStart pastStart shares)

@[simps] def Coding.axis (K : Coding) : Var := ⟨K.features - 1, 7⟩
@[simps] def Coding.column [Dims] (K : Coding) : Var := ⟨K.columns - 1, 6⟩
@[simps] def Coding.part (K : Coding) : Var := ⟨K.parts.length - 1, 20⟩
@[simps] def Half.axis (H : Half) : Var := ⟨H.groups.size - 1, 16⟩
def given (i : ℕ) (key : String) (ixs : List Ix) : Ex := .leaf ⟨.data, i, key⟩ ixs
section
variable [Dims] (B : Batch) (i : ℕ)
def choice : Cell := cell i "choice" (tok B [expert])
def featured (K : Coding) (key : String) : Ex := held i key (B.token ++ [.on [K.axis, K.column]])
def features (K : Coding) (key table : String) (first : ℕ) : Ex := featured B i K key -
  .sum K.part (.upTo K.parts.length fun n => is K.part n * Code.rule (K.parts.getD n []) K.axis (cell i table (B.token ++ [.on [K.part, K.column]])) first)
def onFeatures (K : Coding) (x : Ex) (key : String) (on : List Var) : Ex := (x * weight i key (each (on ++ [K.axis, K.column]))).sums [K.axis, K.column]
end

namespace Half
variable (H : Half) (sum : ℕ) (B : Batch) (i : ℕ) (name : String)
def steps : List ℕ := H.stages.flatMap fun q => (List.range q.1).map fun k => 2 ^ (q.2 + k)
/-- What a, b and v give to plane k of the size (Steps.coefs). Planes that no gate reaches count nothing. -/
def row (g f k : ℕ) : ℤ :=
  let G := H.group g; let part (c : List ℤ) := if k < H.left then 0 else c.getD (k - H.left) 0
  let whole : ℕ := (if k < H.left then if 2 ^ k ≤ H.limit sum "gate" * G.gate then 2 ^ k else 0 else (0 :: H.steps).getD (k - H.left) 0) / 2 ^ G.cut
  if f = 0 then whole - part G.lag else if f = 1 then part G.slope else G.half * whole + part G.lift
def further (g f k : ℕ) : ℤ := let G := H.group g; if f = 1 ∧ k = H.left then -G.long.headD 0 else if f = 2 ∧ k < G.cut then G.long.getD (G.cut - k) 0 else 0
def coef (g f : ℕ) : ℕ → ℤ
  | 0 => H.row sum g f H.left + if f = 2 then (H.group g).base else 0
  | k + 1 => (if k = H.left then -H.row sum g f k - ∑ j ∈ range H.planes, H.row sum g f j else H.row sum g f k) + H.further g f k
def data : Data := [(⟨.data, i, name ++ "silu"⟩, [H.axis.top, 2, H.planes], fun l => H.coef sum (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)),
  (⟨.data, i, name ++ "times"⟩, [H.axis.top], fun l => (96 / (H.group (l.headD 0)).gate : ℕ) - 1), (⟨.data, i, name ++ "counts"⟩, [H.axis.top], fun l => H.count (l.headD 0))]
def on (key : String) : Ex := held i (name ++ key) (tok B [H.axis, member])
def table (gate : Ex) : Tab := neurons B i name (.on [H.axis]) (.on [member]) gate H.toSteps (fun f k => given i (name ++ "silu") [.on [H.axis], .num f, .num k]) (given i (name ++ "times") (each [H.axis]))
def down [Dims] (under : List Var) : Ex :=
  (given i (name ++ "counts") (each [H.axis]) * H.on B i name "h" * Ints.weight i (name ++ "down") (each (under ++ [channel, H.axis, member]))).sums [H.axis, member]
end Half

/-! ## A layer -/
section
variable (S : Settings) (L : Block) (R : Router) (B : Batch) (i : ℕ)
def sumsOf (key : String) (on : List Var) : Ex := onFeatures i S.code (featured B (i - 1) S.code "stream/features") key on
def openedOf (key : String) : Ex := pastStart B * sumsOf S B i key [hA, pA, cA] + atStart B * weight i ("first_" ++ key) (each [hA, pA, cA])
def valueOf : Ex := if L.v.finer = 0 then openedOf S B i "v" else pastStart B * .sum channel (held (i - 1) "stream/x" (tok B [channel]) * weight i "v" (each [hA, pA, cA, channel])) +
  atStart B * (pow2 L.v.finer * weight i "first_v" (each [hA, pA, cA]))
def angle (key : String) : Ex := byPosition B B.own fun v => given 0 key [.on [v, pos], .on [cA]]
def turned (key : String) (H : List Var) (sum : Ex) : Ex :=
  let y p := held i (key ++ "/sum") (tok B H ++ [p, .on [cA]])
  given i key (each (H ++ [cA])) * if L.rotary then angle B "cos" * y (.on [pA]) + angle B "sin" * (is pA 1 * y (.num 0) - is pA 0 * y (.num 1)) else sum
def queryTable : Tab := queries B i [gA, hA, pA, cA] L.q.shift (turned L B i "q" [gA, hA] (sumsOf S B i "q" [gA, hA, pA, cA]))
def keyTable : Tab := keys B i [hA, pA, cA] L.k.shift L.v (turned L B i "k" [hA] (openedOf S B i "k")) (valueOf S L B i)
def project : Rules := .all [(queryTable S L B i).own, (keyTable S L B i).own, {zero :=
  (held i "v" (tok B [hA, pA, cA]) - ((keyTable S L B i).cell.number (L.k.shift + L.v.shift) L.v.bits - pow2 (L.v.bits - 1))) :: if L.rotary then
    [held i "q/sum" (tok B [gA, hA, pA, cA]) - sumsOf S B i "q" [gA, hA, pA, cA], held i "k/sum" (tok B [hA, pA, cA]) - openedOf S B i "k"] else []}]
def scoreOf [Dims] [Reach] : Ex := .num L.boost * (triangle B * held i "q" (tok B [gA, hA, pA, cA]) * held i "k" (earlier B [hA, pA, cA])).sums [B.span, Axis.keyspan B, pA, cA]
def output [Dims] : Ex := held i "middle" (tok B [channel]) - (held (i - 1) "carry" (tok B []) * held (i - 1) "stream/x" (tok B [channel]) + .num L.weight *
  ((held i "o/value" (tok B [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA])

def Router.placed : Placed := ⟨R.sigmoid, 0, R.far, R.under⟩
def innerTable [Dims] : Tab := L.inner.inner B i (L.code.bits + 3) (L.router.map fun R => (R.placed.form (shares B i) R.share, R.cut L.code, (R.code L.code).bits))
def Router.picked [Dims] (x : Ex) : Ex := .sum expert ((choice B i).plane R.gap * x)
def Router.rules [Dims] : Rules :=
  let hot := (choice B i).plane R.gap; let gap := (choice B i).number 0 R.gap; let number := datum "number" [expert]
  let logits := Ex.sum channel (held i "inner/x" (tok B [channel]) * weight i "router" (each [expert, channel]))
  { bits := [(shares B i, R.placed.last), (choice B i, R.gap + 1)]
    zero := hot * gap :: (.sum expert hot - 1) :: (.num Dims.experts * (R.placed.argument (shares B i) - logits) + number - .sum expert (number * hot) - gap) :: R.placed.rules (shares B i) }
def plainSum [Dims] (key : String) : Ex := onFeatures i L.code (featured B i L.code "inner/features") key [L.plain.axis, member]
def routedSum [Dims] (key : String) : Ex := let K := R.code L.code; let x := featured B i K "routed/features"; let on := [expert, R.half.axis, member]
  R.picked B i (if R.half.narrow then (x * (is K.axis 0 + 128 * is K.axis 1) * weight i key (each (on ++ [K.column]))).sums [K.axis, K.column] else onFeatures i K x key on)
def plainTable [Dims] : Tab := L.plain.table B i "" (plainSum L B i "gate")
def routedTable : Tab := R.half.table B i "routed_" (R.half.on B i "routed_" "gate_sums")
def routed [Dims] : Rules := .all [R.rules B i, (routedTable R B i).own, {zero := [
  features B i (R.code L.code) "routed/features" "inner" (L.inner.shift + (L.code.bits + 3 - L.inner.less) + L.inner.excess + 1 + R.cut L.code),
  R.half.on B i "routed_" "gate_sums" - routedSum L R B i "routed_gate", R.half.on B i "routed_" "u" - routedSum L R B i "routed_up"]}]
def block [Dims] : Rules := .all [L.inner.words B i "inner" "middle" 0, (innerTable L B i).own, (plainTable L B i).own, L.router.elim {} (routed L · B i), {zero := [
  features B i L.code "inner/features" "inner" (L.inner.shift + (3 - L.inner.less)), L.plain.on B i "" "u" - plainSum L B i "up",
  held i "end" (tok B [channel]) - (.num L.keep * held i "middle" (tok B [channel]) + L.plain.down B i "" [] +
    L.router.elim 0 fun R => R.picked B i (R.half.down B i "routed_" [expert]))]}]
def source : String := if i = 0 then "embedded" else "end"
def layer [Reach] : Rules := let L := S.block i
  .all ((S.outer i).outer B i (S.code.bits + 3) (source i) :: {zero := [features B i S.code "stream/features" "stream" (3 - (S.outer i).less)]} :: if i = 0 then [] else
    [project S L B i, L.soft.attention B i [gA, hA] [pA, cA] [hA, pA, cA] (scoreOf L B i) (given i "o" (each [gA, hA])), {zero := [output L B i]}, block L B i])
def tables [Reach] : List Tab := let L := S.block i
  (S.outer i).rest B i (S.code.bits + 3) (source i) :: if i = 0 then [] else [queryTable S L B i, keyTable S L B i, L.soft.scores B i [gA, hA] (scoreOf L B i), L.soft.output B i [gA, hA] [pA, cA],
    innerTable L B i, plainTable L B i] ++ L.router.toList.map (routedTable · B i)
def listed (key : String) (shape : List ℕ) (a : Array ℤ) : Nm × List ℕ × (List ℕ → ℤ) := (⟨.data, i, key⟩, shape, fun l => a.getD (KL.flat shape l) 0)
def data : Data := let L := S.block i
  if i = 0 then [listed 0 "cos" [32 * B.longest - 1, 63] S.cos, listed 0 "sin" [32 * B.longest - 1, 63] S.sin] else
    [listed i "q" [gA.top, hA.top, 63] L.q.scale, listed i "k" [hA.top, 63] L.k.scale, listed i "o" [gA.top, hA.top] L.scale] ++ L.plain.data (S.bound L.plain) i "" ++ L.router.elim [] fun R => R.half.data (S.bound R.half) i "routed_"
end
end KL.Ten
