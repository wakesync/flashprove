-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LlamaRules.lean: the rules of the frame llama-5120, its one-time program and its format. -/
import KL.Llama
import KL.IntsBounds
import KL.SoftRules
namespace KL.Llama
open Finset Spec Ints Nemotron

@[simps] def channel : Var := ⟨5119, 6⟩
@[simps] def gA : Var := ⟨4, 11⟩
@[simps] def hA : Var := ⟨7, 12⟩
@[simps] def pA : Var := ⟨1, 13⟩
@[simps] def cA : Var := ⟨63, 14⟩
@[simps] def expert : Var := ⟨127, 15⟩
@[simps] def group (i : ℕ) : Var := ⟨if routes i then 63 else 127, 16⟩
@[simps] def member : Var := ⟨127, 17⟩
variable [Reach]
open Reach (more)
@[simps] def position : Var := ⟨32 * Reach.spans - 1, 18⟩
def naming (B : Batch) : Naming where
  name n := if n.kind = .data ∨ n = embedded then none else some ((if n.layer = 0 then "start/" else s!"layer{n.layer - 1}/") ++ n.key, 0)
  axes := [(channel, "part d?"), (three, "three"), (two, "two"), (eight, "eight"), (planeAxis, "plane42"), (gA, "query"), (hA, "head*"), (pA, "pair"), (cA, "c?"),
    (expert, "share expert*"), (expert, "owner expert*"), (group 1, "dense0 dense1"), (group 2, "neurons0 neurons1"), (member, "dense2 dense3"), (member, "neurons2 neurons3"),
    (gaugeAxis 2, "gauge2"), (gaugeAxis 3, "gauge3"), (position, "span pos"), (sideAxis, "side"), (cellAxis, "cell"), (endAxis, "end"), (pB, "column_pair"), (cB, "column_c?"), (anyCard, "card"), (B.listed, "listed_span*"), (B.own, "listed_span*"), (Axis.keyspan B, "keyspan"), (Axis.key, "key"), (Axis.tile B, "tile")] ++ [3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16].map fun n => (Axis.limb n, s!"limb{n}")

variable [Dial] (B : Batch) (i : ℕ)
def streamFeatures : Ex := held i "stream/features" (tok B [three, channel]) - codeFinest.rule three ((outer i).stream B i) 3
def sumsOf (key : String) (on : List Var) : Ex := (held (i - 1) "stream/features" (tok B [three, channel]) * weight i key (each (on ++ [three, channel]))).sums [three, channel]
def atStart : Ex := byPosition B B.listed fun v => .tie (radix [v, pos]) (num 0)
def pastStart : Ex := byPosition B B.listed fun v => 1 - .tie (radix [v, pos]) (num 0)
def angle (key : String) (on : List Var) : Ex := byPosition B B.own fun v => weight i key (.on [v, pos] :: each on)
def openedOf (key : String) : Ex := pastStart B * sumsOf B i key [hA, pA, cA] + atStart B * weight i ("first_" ++ key) (each [hA, pA, cA])
def turned (key : String) (H : List Var) : Ex :=
  let y p := held i (key ++ "/sum") (tok B H ++ [p, .on [cA]])
  weight i ("words/" ++ key) (each (H ++ [cA])) * (angle B i "words/cos" [cA] * y (.on [pA]) + angle B i "words/sin" [cA] * (is pA 1 * y (.num 0) - is pA 0 * y (.num 1)))
def queryTable : Tab := queries B i [gA, hA, pA, cA] turnBits (turned B i "q" [gA, hA])
def keyTable : Tab := keys B i [hA, pA, cA] turnBits (turned B i "k" [hA]) (openedOf B i "v")
def project : Rules := .all [(queryTable B i).own, (keyTable B i).own, {zero := [
  held i "q/sum" (tok B [gA, hA, pA, cA]) - sumsOf B i "q" [gA, hA, pA, cA], held i "k/sum" (tok B [hA, pA, cA]) - openedOf B i "k",
  held i "v" (tok B [hA, pA, cA]) - ((keyTable B i).cell.number (turnBits + 8) 15 - pow2 14)]}]
def scoreOf : Ex := wordOf i "words/boost" *
  (triangle B * held i "q" (tok B [gA, hA, pA, cA]) * held i "k" (earlier B [hA, pA, cA])).sums [B.span, Axis.keyspan B, pA, cA]
def scores : Tab := Dial.cells.elim (scoreTable B i [gA, hA] (scoreOf B i)) fun c => (soft c (topBits i)).scores B i [gA, hA] (scoreOf B i)
def attends : Rules := Dial.cells.elim (attention B i [gA, hA] [pA, cA] [hA, pA, cA] (scoreOf B i)) fun c =>
  (soft c (topBits i)).attention B i [gA, hA] [pA, cA] [hA, pA, cA] (scoreOf B i) (weight i "words/o" (each [gA, hA]))
def spare : ℤ := match Dial.cells with | none => slack | some c => 16 * Reach.spans * c.most
def output : Ex := held i "middle" (tok B [channel]) - (held (i - 1) "carry" (tok B []) * held (i - 1) "stream/x" (tok B [channel]) + wordOf i "words/weight" *
  ((held i "o/value" (tok B [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA])

def sigmoidAt : Placed := ⟨sigmoid, 0, 8, 8⟩
def shares : Cell := cell i "share" (tok B [])
def choice : Cell := cell i "choice" (tok B [expert])
def innerTable : Tab := inner.inner B i (if routes i then some (sigmoidAt.form (shares B i) share) else none)
def router : Rules :=
  let hot := (choice B i).plane 48; let gap := (choice B i).number 0 48; let number := datum "number" [expert]
  let logits := Ex.sum channel (inner.innerX B i * weight i "router" (each [expert, channel]))
  { bits := [(shares B i, 98), (choice B i, 49)]
    zero := hot * gap :: (.sum expert hot - 1) :: (128 * (sigmoidAt.argument (shares B i) - logits) + number - .sum expert (number * hot) - gap) ::
      (held i "routed/features" (tok B [two, channel]) - codeFine.rule two (inner.table B i) 67) :: sigmoidAt.rules (shares B i) }
def plainSum (key : String) : Ex := (held i "inner/features" (tok B [two, channel]) * weight i key (each [group i, member, two, channel])).sums [two, channel]
def routedSum (key : String) : Ex :=
  ((choice B i).plane 48 * (held i "routed/features" (tok B [two, channel]) * weight i key (each [expert, group i, member, two, channel])).sums [two, channel]).sums [expert]
def onNeurons (key : String) : Ex := held i key (tok B [group i, member])
def down (name : String) (under : List Var) : Ex :=
  (weight i ("words/" ++ name ++ "counts") (each [group i]) * onNeurons B i (name ++ "h") * weight i (name ++ "down") (each (under ++ [channel, group i, member]))).sums [group i, member]
def plainTable : Tab := neurons B i "" (.on [group i]) (.on [member]) (plainSum B i "gate")
def routedTable : Tab := neurons B i "routed_" (.on [group i]) (.on [member]) (onNeurons B i "routed_gate_sums")
def routed : Rules := .all [router B i, (routedTable B i).own,
  {zero := [onNeurons B i "routed_gate_sums" - routedSum B i "routed_gate", onNeurons B i "routed_u" - routedSum B i "routed_up"]}]
def block : Rules := .all [inner.words B i "middle" 0, (innerTable B i).own, (plainTable B i).own, if routes i then routed B i else {}, {zero := [
  held i "inner/features" (tok B [two, channel]) - codeFine.rule two (inner.table B i) 32, onNeurons B i "u" - plainSum B i "up",
  held i "end" (tok B [channel]) - (wordOf i "words/keep" * held i "middle" (tok B [channel]) + down B i "" [] +
    if routes i then .sum expert ((choice B i).plane 48 * down B i "routed_" [expert]) else 0)]}]
/-- Layer i also has the features of the stream before it. -/
def layer : Rules := if i = 0 then (outer 0).outer B 0 "embedded" else .all [{zero := [streamFeatures B (i - 1), output B i]}, project B i,
  attends B i, block B i, (outer i).outer B i "end"]
def tables : List Tab := if i = 0 then [(outer 0).rest B 0 "embedded"] else [queryTable B i, keyTable B i, scores B i,
  outputRest B i [gA, hA] [pA, cA], innerTable B i, plainTable B i, (outer i).rest B i "end"] ++ if routes i then [routedTable B i] else []
def headInput : Ex := let t := (outer 48).stream B 48; held 48 "head/input" (tok B [channel]) - (t.number 2 12 + t.plane 1 - 2049)

def single (key : String) (bits : ℕ) : Range := ⟨"words/" ++ key, [eight], 0, 2 ^ bits - 1, (bits + 6) / 7⟩
def halfRanges (name : String) (under : List Var) : List Range := [
  ⟨name ++ "gate", under ++ [group i, member, two, channel], -128, 127, 0⟩, ⟨name ++ "up", under ++ [group i, member, two, channel], -128, 127, 0⟩,
  ⟨name ++ "down", under ++ [channel, group i, member], -512, 511, 0⟩, ⟨"words/" ++ name ++ "silu", [group i, three, planeAxis], -2 ^ 24, 2 ^ 24 - 1, 4⟩,
  ⟨"words/" ++ name ++ "times", [group i], 5, 95, 0⟩, ⟨"words/" ++ name ++ "counts", [group i], 0, 2 ^ 22 - 1, 4⟩, ⟨"words/" ++ name ++ "silu_room", [group i, three], 0, 2 ^ 53 - 1, 8⟩] ++ curveRanges name (group i)
def ranges : List Range := single "outer_eps" 90 :: single "gain" 44 :: single "longest" 56 :: if i = 0 then [] else [
  ⟨"q", [gA, hA, pA, cA, three, channel], -128, 127, 0⟩, ⟨"k", [hA, pA, cA, three, channel], -128, 127, 0⟩, ⟨"v", [hA, pA, cA, three, channel], -128, 127, 0⟩,
  ⟨"first_k", [hA, pA, cA], -2 ^ 22, 2 ^ 22 - 1, 4⟩, ⟨"first_v", [hA, pA, cA], -2 ^ 22, 2 ^ 22 - 1, 4⟩, ⟨"o", [channel, gA, hA, pA, cA], -512, 511, 0⟩,
  ⟨"words/cos", [position, cA], -8192, 8191, 0⟩, ⟨"words/sin", [position, cA], -8192, 8191, 0⟩, ⟨"words/q", [gA, hA, cA], 0, 65535, 0⟩, ⟨"words/k", [hA, cA], 0, 65535, 0⟩,
  ⟨"words/o", [gA, hA], 0, 2 ^ 44 - 1, 7⟩, single "boost" 22, single "weight" 22, single "keep" 22, single "inner_eps" 90, single "peak_room" 90,
  ⟨"words/root", [eight], 0, 2 ^ 14 - 1, 0⟩, single "peak" 22, single "middle" 56, single "end" 56, ⟨"words/q_reach", [gA, hA], 0, 2 ^ 40 - 1, 6⟩, ⟨"words/k_reach", [hA], 0, 2 ^ 40 - 1, 6⟩,
  ⟨"words/q_length", [gA, hA], 0, 2 ^ 22 - 1, 4⟩, ⟨"words/k_length", [hA], 0, 2 ^ 22 - 1, 4⟩] ++ halfRanges i "" [] ++
  if routes i then ⟨"router", [expert, channel], -32768, 32767, 0⟩ :: halfRanges i "routed_" [expert] else []
def halves : List String := if i = 0 then [] else if routes i then ["", "routed_"] else [""]
def caps : List Cap := if i = 0 then [] else ([("q", [gA, hA, pA, cA]), ("k", [hA, pA, cA]), ("v", [hA, pA, cA])].map fun q => ⟨q.1, q.2, gaugeFinest, channel, 270252750611⟩) ++
  (halves i).flatMap fun name => ["gate", "up"].map fun key => ⟨name ++ key, (if name = "" then [] else [expert]) ++ [group i, member], gaugeFine, channel, 274711340660⟩
def peakRoom : Ex := let keep := wordOf i "words/keep"; let times := wordOf i "words/weight"
  182292895897297371 * pow2 22 - ((pow2 39 * (keep + 1) + 5120 * pow2 24 * (keep * times + times)) * pow2 22 + .total ((halves i).map fun name =>
    .num (2 ^ 16 * ((2 ^ 29 + 2 ^ 26) * 7900000 + 2 ^ 22)) * .sum (group i) (weight i ("words/" ++ name ++ "counts") (each [group i])))) - wordOf i "words/peak_room"
def rooms : List Ex := (halves i).map (siluRoom i · (group i)) ++ ((halves i).map (timesSet i · (group i)) ++ ((if i = 0 then [] else [peakRoom i]) ++ (halves i).flatMap (curveZeros i · (group i))))
def heads : List Heads := if i = 0 then [] else [⟨"q", [gA, hA], pA, cA, channel, false, 231, 1⟩, ⟨"k", [hA], pA, cA, channel, true, 231, 1⟩]
/-- Rooms under the words that bound what any text can reach. -/
def bounds : List Room := if i = 0 then (outer 0).rooms 0 (.num (72 * 2 ^ 22)) else
  let w key := wordOf i ("words/" ++ key); let on key us := weight i ("words/" ++ key) (each us); let turn key := on key [position, cA] * on key [position, cA]
  atMost "turn" [position, cA] (turn "cos" + turn "sin") (w "root" * w "root") 28 :: (heads i).flatMap (fun Q => [
    atMost (Q.key ++ "/scale") (Q.hs ++ [cA]) (on Q.key (Q.hs ++ [cA]) * (w "root" * 11172288 + 1) + 1) (.num (32638 * 2 ^ turnBits)) (15 + turnBits),
    atMost (Q.key ++ "/length") Q.hs (Q.reach i * w "root" + 1) ((on (Q.key ++ "_length") Q.hs - 11 + 1) * pow2 turnBits) (22 + turnBits)] ++ Q.rooms i) ++ [
  atMost "score" [gA, hA] (w "boost" * on "q_length" [gA, hA] * on "k_length" [hA]) (.num (2 ^ (topBits i - 1) - 256)) (topBits i - 1), atMost "output" [gA, hA] (on "o" [gA, hA] + .num spare + 1) (w "peak" * pow2 (26 + more)) (41 + more),
  atMost "peak" [] (w "peak") 32767 15, atMost "middle" [] (.num (2 ^ 24 * 221328) + .num (72 * 5120 * 512) * w "weight" * w "peak") (w "middle") 56,
  atMost "end" [] (w "keep" * w "middle" * pow2 22 + .num (72 * 128 * 512) * .total ((halves i).map fun name => .sum (group i) (onGroup i name (group i) "counts" * (onGroup i name (group i) "curve" * 7900000 + pow2 22))))
    (w "end" * pow2 22) 78] ++ inner.rooms i (w "middle") ++ (outer i).rooms i (w "end") ++ (halves i).flatMap (curveRooms i · (group i))
def once : Rules := .all ((List.range 49).map fun i => .all ({zero := rooms i, within := (heads i).map (·.limbs i)} :: ((ranges i).map (·.rules i) ++ (caps i).map (·.rules i) ++ (bounds i).map (·.rules i))))
/-- The coefficients of each of SiLU's forms are short. -/
def Short (w : Layer) (name : String) (groups : ℕ) : Prop :=
  ∀ g ≤ groups, ∀ f < 3, 43 * ∑ k ∈ range 43, w ("words/" ++ name ++ "silu") [g, f, k] ^ 2 ≤ ([2 ^ 19, 2 ^ 10, 2 ^ 26].getD f 0) ^ 2
/-- What soundness needs of the weights. -/
def Format (w : Tensors) : Prop := ∀ i < 49, (∀ r ∈ ranges i, r.Holds (w i)) ∧ ∀ name ∈ halves i, Short (w i) name (group i).top

def body : Body where
  channel := channel
  probes := 49
  most := 2 ^ 22
  Format := once.Passes boundData
  out w u t c := (sixteenths ((stream w u 48 t).code c) + 3) / 8
  probed w u i t c := sixteenths ((stream w u i t).code c)
  capped w u i t := if i = 0 then 0 else (stream w u (i - 1) t).capped
  outName := ⟨.cell, 48, "head/input"⟩
  probedName i := ⟨.cell, i, "stream/x"⟩
  cappedEx B i := if i = 0 then 0 else (outer (i - 1)).capped B (i - 1)
  data B := (⟨.data, 0, "number"⟩, tops [expert], fun l => l.getD 0 0) :: tileData B
  tabs B := (List.range 49).flatMap (tables B)
  rules B := .all ({zero := [headInput B]} :: (List.range 49).map (layer B))
  onceData := boundData
  once := once
end KL.Llama
