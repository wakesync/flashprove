-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Rules.lean: the exact function's rules between its two ends (functions/exact/rules.py, sites.py). -/
import KL.Bf16Entry
import KL.SpecTiles
namespace KL.Bf16
open Spec Nemotron Dy
open Nemotron.Axis (keyspan tile)

namespace Frame
variable (Z : Frame) (B : Batch)
@[simps] def d : Var := ⟨Z.width - 1, 6⟩
@[simps] def head : Var := ⟨Z.heads - 1, 7⟩
@[simps] def source : Var := ⟨Z.sources - 1, 13⟩
@[simps] def neuron : Var := ⟨Z.neurons - 1, 14⟩
@[simps] def wide (i : ℕ) : Var := ⟨Z.hidden i - 1, 14⟩
@[simps] def expert : Var := ⟨Z.experts - 1, 16⟩
@[simps] def seat : Var := ⟨(Z.experts + 127) / 128 * 128 - 1, 17⟩
@[simps] def turn : Var := ⟨Z.turns - 1, 22⟩
def ok : Prop := 0 < Z.width ∧ Z.width < 2 ^ 14 ∧ 0 < Z.heads ∧ Z.heads < 256 ∧ 0 < Z.sources ∧ 0 < Z.neurons ∧ Z.neurons < 2 ^ 14 ∧ 0 < Z.experts ∧ Z.experts ≤ 256 ∧ 32 * B.longest ≤ Z.turns
end Frame
@[simps] def pair : Var := ⟨63, 8⟩
@[simps] def side : Var := ⟨1, 9⟩
@[simps] def other : Var := ⟨1, 10⟩
@[simps] def trig : Var := ⟨1, 11⟩
@[simps] def half : Var := ⟨1, 12⟩
@[simps] def number : Var := ⟨1, 15⟩
@[simps] def piece : Var := ⟨3, 18⟩
@[simps] def word (n : ℕ) : Var := ⟨n - 1, 20⟩
@[simps] def lane : Var := ⟨31, 21⟩
@[simps] def warmth : Var := ⟨255, 82⟩
@[simps] def portion : Var := ⟨1, 92⟩
def long (i : ℕ) (key : String) (ixs : List Ix) (point : ℕ := 0) : Dy := .leaf ⟨.long, i, key⟩ ixs point
def exactly (l : List Dy) : Both := { exact := { zero := l } }

/-- A hashed table whose lanes are the bits of a word; its fields with their first words and counts. -/
structure Words where
  (layer : ℕ) (key : String) (ixs : List Ix) (n : ℕ) (fields : List (String × ℕ × ℕ))
def wordData (n first count : ℕ) : Nm × List ℕ × (List ℕ → ℤ) :=
  (⟨.long, 10000 * n + 100 * first + count, "words"⟩, [n - 1], fun l => let k := l.headD 0; if first ≤ k ∧ k < first + count then 2 ^ (32 * (k - first)) else 0)
def powers (n : ℕ) : Nm × List ℕ × (List ℕ → ℤ) := (⟨.long, n, "powers"⟩, [n], fun l => 2 ^ l.headD 0)
def power (v : Var) : Dy := long v.top "powers" (each [v])
namespace Words
variable (t : Words)
def cell : Cell := ⟨⟨.cell, t.layer, t.key⟩, t.ixs ++ each [word t.n, lane]⟩
def spell (first count : ℕ) : Dy := Dy.sums [word t.n, lane] (t.cell.plane 0 * (Dy.leaf (wordData t.n first count).1 (each [word t.n]) 0 * power lane))
def field (name : String) : Dy := long t.layer (t.key ++ "/" ++ name) t.ixs
def rules : Both := ⟨{ bits := [(t.cell, 1)] }, { zero := t.fields.map fun f => t.field f.1 - t.spell f.2.1 f.2.2 }⟩
def data : Data := t.fields.map fun f => wordData t.n f.2.1 f.2.2
/-- The sum of public values at the ones. -/
def pick (key : String) : Dy := Dy.sums [word t.n, lane] (t.cell.plane 0 * long 0 key [.on [word t.n, lane]])
end Words

variable (Z : Frame) (B : Batch) (i : ℕ)
def weights (key : String) (ixs : List Ix) : Dy := long i key ixs 133
def site (E : Entry) (table kind : String) (ixs : List Ix) (first : ℕ := 0) (width : ℕ := first + E.width) : Site := ⟨E, ⟨⟨.cell, i, table⟩, ixs⟩, kind, first, width⟩
/-- A site's values at other indices. -/
def Site.read (s : Site) (ixs : List Ix) : Dy := .leaf (s.name "value") ixs s.entry.cell.valuePoint

/-! ## Norms -/
def normWords (key : String) : Words := ⟨i, key, tok B [], 108, [("mantissa", 0, 1), ("spare", 1, 1), ("step", 2, 7), ("costep", 9, 7), ("factor", 16, 8), ("low", 24, 15), ("high", 39, 15),
  ("total", 54, 18), ("under", 72, 18), ("over", 90, 18)]⟩
def normRules (key numbers : String) (x : Dy) : Both := let t := normWords B i key; let f := t.field
  let given k := sum piece (weights i numbers [.num k, .on [piece]]); let width := given 0 * two 562
  .all [t.rules, exactly [f "total" * two (-266) - sum Z.d (x * x) - given 1, f "step" * f "costep" - two 223, f "mantissa" + f "spare" + 1 - 8192, f "factor" - (f "mantissa" + 8192) * f "step",
    f "low" - f "factor" * f "factor", f "high" - f "low" - (2 * f "factor" + f "step") * f "step", width - f "low" * f "total" - f "under", f "high" * f "total" - width - f "over" - 1]]
def normedEx (key gain : String) (x : Dy) : Dy := x * (normWords B i key).field "factor" * weights i gain (each [Z.d]) * two (-148)
def times (n : Dy) (key : String) (lines : List Ix) : Dy := sum Z.d (n * weights i key (lines ++ each [Z.d]))

/-! ## Attention -/
def channel (v : Var) (last : Var := side) : List Ix := [.on [v], .on [pair, last]]
def queries : Site := site i turnedEntry "q" "turned" (tok B [] ++ channel Z.head)
def keys : Site := site i turnedEntry "kv" "turned" (tok B [] ++ channel Z.source) 0 180
def values : Site := site i valueEntry "kv" "value" (tok B [] ++ channel Z.source) 92
def scores [Reach] : Site := site i scoreEntry "scores" "score" (tiled B [Z.head])
def mixes : Site := site i mixedEntry "o" "mixed" (tok B [] ++ channel Z.head)
def middles : Site := site i streamEntry "middle" "stream" (tok B [Z.d])
def queryWords : Words := ⟨i, "query", tok B [Z.head], 24, [("factor", 0, 2), ("under", 2, 6), ("over", 8, 6), ("reference", 14, 9), ("others", 23, 1)]⟩
def rotation : Data := [(⟨.data, 0, "rotation"⟩, [1, 1, 1], fun l => [1, 0, 0, 1, 0, -1, 1, 0].getD (4 * l.getD 0 0 + 2 * l.getD 1 0 + l.getD 2 0) 0)]
def plainSums (key : String) (v : Var) (last : Var := side) : Dy := long i key (tok B [] ++ channel v last) 547
def turnedSum (turn sums : String) (v : Var) : Dy :=
  sum other (⟨byPosition B B.own fun u => Ex.sums [trig, half] (.leaf ⟨.long, i, turn⟩ (.on [u, pos] :: each [pair, trig, half]) * datum "rotation" [trig, side, other]), 133⟩ * plainSums B i sums v other)
def picks : Dy := long i "sources/bit" (each [Z.head, Z.source])
def atKeys (s : Site) : Dy := sum Z.source (picks Z i * s.read (earlier B [] ++ channel Z.source))
def scoreSum [Reach] : Dy := sum B.span (inRow B * ((queryWords Z B i).field "reference" - two 260)) * 8 * (1 - later B) -
  Dy.sums [B.span, keyspan B, pair, side] (triangle B * (queries Z B i).value * atKeys Z B i (keys Z B i)) * two (-3)
def shares [Reach] : Dy := triangle B * (scores Z B i).value * (queryWords Z B i).field "factor" * two (-38)
def first (x : Dy) : Dy := normedEx Z B i "norm1" "gain1" x
def attentionPlates [Reach] (x : Dy) : List Plate :=
  [single (queries Z B i) (turnedSum B i "turn_q" "q_sums/distance" Z.head),
   double (keys Z B i) (values Z B i) (turnedSum B i "turn_k" "k_sums/distance" Z.source) (times Z i (first Z B i x) "v" (channel Z.source)),
   single (scores Z B i) (scoreSum Z B i) [(scores Z B i).part "masked" - later B],
   single (middles Z B i) (x + Dy.sums [Z.head, pair, side] ((mixes Z B i).value * weights i "o" (.on [Z.d] :: channel Z.head)))]
def attentionRules [Reach] (x : Dy) : List Both := let f := (queryWords Z B i).field; let all := [tile B, keyspan B, Axis.key]
  [normRules Z B i "norm1" "numbers1" x, (queryWords Z B i).rules, (mixes Z B i).rules (Dy.sums all (shares Z B i * atKeys Z B i (values Z B i))),
   exactly [plainSums B i "q_sums/distance" Z.head - times Z i (first Z B i x) "q" (channel Z.head), plainSums B i "k_sums/distance" Z.source - times Z i (first Z B i x) "k" (channel Z.source),
     picks Z i - weights i "sources" (each [Z.head, Z.source]), Dy.sums [tile B, Axis.key] (inRow B * (scores Z B i).part "highest") - 1 - f "others",
     Dy.sums all (shares Z B i) * two 193 + f "under" - two 193, f "factor" * (f "under" + f "over" + 1) + f "under" - two 193]]

/-! ## Experts -/
def routeWords : Words := ⟨i, "route", tok B [], 152, [("best", 0, 26), ("under", 26, 26), ("over", 52, 26), ("share", 78, 14), ("sigmoid", 128, 8), ("first", 136, 8), ("ties", 144, 8)]⟩
/-- In units of 2 ^ -133. The first step has no end below. -/
def stepStarts : List ℤ := -2 ^ 404 :: sigmoidSteps.map (·.1 * 2 ^ 113)
def onSteps (key : String) (l : Array ℤ) : Nm × List ℕ × (List ℕ → ℤ) := (⟨.long, 0, key⟩, [4863], fun k => if 2944 ≤ k.headD 0 then l.getD (k.headD 0 - 2944) 0 else 0)
def stepData : Data := [onSteps "route/ones" (.replicate 1069 1), onSteps "route/starts" stepStarts.toArray, onSteps "route/ends" (stepStarts.tail ++ [2 ^ 405]).toArray,
  onSteps "route/shares" (0 :: sigmoidSteps.map (coded ·.2)).toArray]
def gaps : Site := site i marginEntry "gaps" "margin" (tok B [Z.seat])
def choice : Cell := ⟨⟨.cell, i, "chosen"⟩, tok B [Z.expert]⟩
def normedMiddle : Dy := normedEx Z B i "norm2" "gain2" (middles Z B i).value
def best : Dy := (routeWords B i).field "best" * two (-547) - two 271
def gateSite (routed : Bool) : Site := if routed then site i (gateEntry true) "routed_neurons" "routed_gate" (tok B [Z.neuron]) 0 252 else site i (gateEntry false) "neurons" "gate" (tok B [Z.neuron]) 0 244
def neuronSite (routed : Bool) : Site := if routed then site i (neuronEntry true) "routed_neurons" "routed_neuron" (tok B [Z.neuron]) 150 else site i (neuronEntry false) "neurons" "neuron" (tok B [Z.neuron]) 146
def ups (routed : Bool) : Dy := if routed then long i "routed_ups/distance" (tok B [Z.neuron]) 680 else long i "ups/distance" (tok B [Z.neuron]) 547
def routedEx (key : String) : Dy := Dy.sums [Z.d, Z.expert] ((middles Z B i).value * (routeWords B i).field "share" * weights i "gain2" (each [Z.d]) * two (-281) * (choice Z B i).plane 0 *
  weights i key (each [Z.expert, Z.d, Z.neuron]))
def outputs : Site := site i streamEntry "x" "stream" (tok B [Z.d])
def expertPlates : List Plate :=
  [double (gateSite Z B i false) (neuronSite Z B i false) (times Z i (normedMiddle Z B i) "gate" (each [Z.neuron])) ((gateSite Z B i false).value * ups Z B i false),
   double (gateSite Z B i true) (neuronSite Z B i true) ((gateSite Z B i true).part "sum" 680) ((gateSite Z B i true).value * ups Z B i true)]
def expertRules : List Both := let t := routeWords B i; let f := t.field; let hot : Dy := (choice Z B i).plane 0
  let lifted := best B i + weights i "dense" [.num 0, .num 0] * two 271
  [normRules Z B i "norm2" "numbers2" (middles Z B i).value, t.rules, { plain := { bits := [(choice Z B i, 1)] } },
   (gaps Z B i).rules (sum Z.expert (Ex.tie (var Z.expert) (var Z.seat) * (best B i - times Z i (normedMiddle Z B i) "router" (each [Z.expert])))),
   (outputs Z B i).rules ((middles Z B i).value + (sum Z.neuron ((neuronSite Z B i false).value * weights i "down" (each [Z.d, Z.neuron])) +
     Dy.sums [Z.expert, Z.neuron] ((neuronSite Z B i true).value * hot * weights i "routed_down" (each [Z.expert, Z.neuron, Z.d])))),
   exactly [sum Z.seat ((gaps Z B i).form marginEntry.zero * power Z.seat) - f "first" * (1 + 2 * f "ties"), sum Z.expert (hot * power Z.expert) - f "first", sum Z.expert hot - 1,
     t.pick "route/ones" - 1, lifted - t.pick "route/starts" * two (-133) - f "under" * two (-547), t.pick "route/ends" * two (-133) - lifted - (f "over" + 1) * two (-547),
     f "sigmoid" - t.pick "route/shares", f "share" - f "sigmoid" * (normWords B i "norm2").field "factor",
     ups Z B i false - times Z i (normedMiddle Z B i) "up" (each [Z.neuron]), (gateSite Z B i true).part "sum" 680 - routedEx Z B i "routed_gate", ups Z B i true - routedEx Z B i "routed_up"]]

/-! ## Gated neurons alone -/
def loneGate : Site := site i (gateEntry false) "neurons" "gate" (tok B [Z.wide i]) 0 244
def loneNeuron : Site := site i (neuronEntry false) "neurons" "neuron" (tok B [Z.wide i]) 146
def loneUps : Dy := long i "ups/distance" (tok B [Z.wide i]) 547
def lonePlate : Plate := double (loneGate Z B i) (loneNeuron Z B i) (times Z i (normedMiddle Z B i) "gate" (each [Z.wide i])) ((loneGate Z B i).value * loneUps Z B i)
def loneSum : Dy := sum (Z.wide i) ((loneNeuron Z B i).value * weights i "down" (each [Z.d, Z.wide i]))
def loneRules : List Both := [normRules Z B i "norm2" "numbers2" (middles Z B i).value, exactly [loneUps Z B i - times Z i (normedMiddle Z B i) "up" (each [Z.wide i])], (lonePlate Z B i).loose,
  (outputs Z B i).rules ((middles Z B i).value + loneSum Z B i)]
/-- The second block's rules. -/
def secondRules : List Both := if Z.hidden i = 0 then expertRules Z B i ++ (expertPlates Z B i).map (·.loose) else loneRules Z B i

/-! ## All layers -/
def firstShapes : List (String × List Ix) := let c := channel Z.head; let g := channel Z.source; let d := each [Z.d]
  [("gain1", d), ("gain2", d), ("q", c ++ d), ("k", g ++ d), ("v", g ++ d), ("o", d ++ c), ("numbers1", each [number, piece]), ("numbers2", each [number, piece]),
   ("turn_q", each [Z.turn, pair, trig, half]), ("turn_k", each [Z.turn, pair, trig, half]), ("sources", each [Z.head, Z.source])]
def expertShapes : List (String × List Ix) := [("router", each [Z.expert, Z.d]), ("gate", each [Z.neuron, Z.d]), ("up", each [Z.neuron, Z.d]), ("down", each [Z.d, Z.neuron]),
  ("routed_gate", each [Z.expert, Z.d, Z.neuron]), ("routed_up", each [Z.expert, Z.d, Z.neuron]), ("routed_down", each [Z.expert, Z.neuron, Z.d]), ("dense", each [number, piece])]
def loneShapes : List (String × List Ix) := [("gate", each [Z.wide i, Z.d]), ("up", each [Z.wide i, Z.d]), ("down", each [Z.d, Z.wide i])]
attribute [simp] firstShapes expertShapes loneShapes
/-- A layer's weights with their axes. -/
def shapes : List (String × List Ix) := firstShapes Z ++ if Z.hidden i = 0 then expertShapes Z else loneShapes Z i
/-- The further words of a bound frame, which only the far function reads. -/
def farShapes : List (String × List Ix) := [("heat", each [warmth, portion]), ("far", each [number, piece]), ("heard", each [Z.head, Z.source])]
/-- All that is committed for a layer. -/
def words : List (String × List Ix) := shapes Z i ++ if Z.bound then farShapes Z else []
def lastShapes : List (String × List Ix) := [("last/numbers", each [number, piece]), ("last/gain", each [Z.d])]
def spelledOut (l : List (String × List Ix)) : Both := { exact := { limbs := l.map (i, ·) } }
/-- The stream before layer i. -/
def streamEx : ℕ → Dy | 0 => long 0 "embedded" (tok B [Z.d]) 133 | i + 1 => (outputs Z B i).value
def layerRules [Reach] : Both := .all (spelledOut i (shapes Z i) :: (attentionRules Z B i (streamEx Z B i) ++ (attentionPlates Z B i (streamEx Z B i)).map (·.loose)) ++ secondRules Z B i)
/-- What the probe of layer i reads; after the last layer also the head. -/
def probedEx : Dy := if i < Z.layers then first Z B i (streamEx Z B i) else normedEx Z B 0 "last/norm" "last/gain" (streamEx Z B i)
def bodyRules [Reach] : Both := .all (spelledOut 0 (lastShapes Z) :: normRules Z B 0 "last/norm" "last/numbers" (streamEx Z B Z.layers) :: (List.range Z.layers).map (layerRules Z B ·))
/-- Tables as the engine lays them, on place, card of a side, slot and lane. Any sizes fit. -/
def asLaid : List Ix := each [⟨2 ^ 40, 30⟩, ⟨7, 31⟩, ⟨255, 32⟩, lane]
def Site.relaid (s : Site) : Site := { s with table := ⟨⟨.cell, 0, s.table.table.key ++ "/laid"⟩, asLaid⟩ }
def Site.given (s : Site) (point : ℕ := s.entry.point) : Dy := long 0 (s.kind ++ "/given") asLaid point
/-- One for each kind of table. Sums, and the mask, are given tensors. -/
def plates : List Plate := let Z : Frame := ⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩; let B : Batch := ⟨0, 0, 0, false⟩
  let k := (keys Z B 0).relaid; let v := (values Z B 0).relaid; let s := (scores Z B 0).relaid
  [double k v k.given v.given, single s s.given [s.part "masked" - long 0 "mask/given" asLaid]] ++
  ([queries Z B 0, middles Z B 0, site 0 marginEntry "margins" "margin" []].map fun s => single s.relaid s.given) ++
  [false, true].map fun r => let g := (gateSite Z B 0 r).relaid; let n := (neuronSite Z B 0 r).relaid; double g n g.given (g.value * n.given g.entry.point)
def codedTabs : List Tab := let Z : Frame := ⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩; let B : Batch := ⟨0, 0, 0, false⟩
  [mixes Z B 0, gaps Z B 0, outputs Z B 0].map (·.relaid.coded)
def bodyData [Reach] : Data := tileData B ++ rotation
def longData : Data := [powers 31, powers Z.seat.top, powers Z.expert.top] ++ (normWords B 0 "").data ++ (queryWords Z B 0).data ++ (routeWords B 0).data ++ stepData
/-- **What the body owes for soundness**, under any layout: a row's values are those of its own request. No format is needed. -/
def Forces [Reach] : Prop := ∀ S W L (u : ℕ → ℕ → ℚ) e n, B.admits S → Ok e → Based (bodyData B ++ B.layout S) W → Beside (longData Z B) W L → (bodyRules Z B).Hold L → n ≤ 32 * B.spans →
  (∀ t < n, ∀ c < Z.width, L ⟨.long, 0, "embedded"⟩ [e B.card, e B.slot, t, c] / 2 ^ 133 = u t c) →
  let o := B.start S (e B.card) (e B.slot) (row B e); row B e < n → ∀ i ≤ Z.layers, (probedEx Z B i).val L e = probed Z (numbers W.weights) (fun r => u (o + r)) i (row B e - o) (e Z.d)
end KL.Bf16
