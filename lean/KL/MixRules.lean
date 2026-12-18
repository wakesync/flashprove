-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixRules.lean: the frame with all kinds in every layer: function, format and rules. -/
import KL.MixPart
import KL.SpecParts
import KL.MixFill
import KL.Bf16Naming
namespace KL.Bf16.Mix
open Finset Spec Ends Nemotron Dy
open Nemotron.Axis (keyspan tile)

/-! ## The function -/
section
variable (Z : Frame) (w : Layer)
/-- An idle head gives 0. -/
def attended (x : ℕ → ℕ → ℚ) (t d : ℕ) : ℚ := ∑ h ∈ range Z.heads, line 128 (if w "awake" [h] = 1 then mixed Z w x t h else 0) (w "o") [d, h]
def gatedSum (x : ℕ → ℚ) (d : ℕ) : ℚ := line Z.neurons (neuron Z w x) (w "down") [d] + ∑ n ∈ range Z.neurons, routed Z w x n * w "routed_down" [chosen Z w x, n, d]
def further (ps : List Part) (x : ℕ → ℕ → ℚ) (t d : ℕ) : ℚ := (ps.map (·.update w x t d)).sum
end
/-- The frame, and the kinds beside attention and beside gated neurons. -/
structure Plan where
  Z : Frame
  (mixers seconds : List Part)
namespace Plan
variable (K : Plan)
def middle (w : Layer) (x : ℕ → ℕ → ℚ) (t d : ℕ) : ℚ := nearest (x t d + (attended K.Z w x t d + further w K.mixers x t d))
def added (w : Layer) (x : ℕ → ℕ → ℚ) (t d : ℕ) : ℚ := nearest (x t d + (gatedSum K.Z w (x t) d + further w K.seconds x t d))
/-- The stream before layer i, by position. -/
def stream (T : ℕ → Layer) (u : ℕ → ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0 => u
  | i + 1 => K.added (T i) (K.middle (T i) (stream T u i))
def probed (T : ℕ → Layer) (u : ℕ → ℕ → ℚ) (i t : ℕ) : ℕ → ℚ :=
  if i < K.Z.layers then input K.Z (T i) (K.stream T u i) t else normed K.Z (T 0 "last/numbers") (T 0 "last/gain") (K.stream T u i t)
end Plan

/-! ## The rules -/
section
variable (Z : Frame) (B : Batch) (i : ℕ) (x : Dy)
def awake : Dy := long i "awake/bit" (each [Z.head])
def scoreSum [Reach] : Dy := sum B.span (inRow B * ((queryWords Z B i).field "reference" - awake Z i * two 260)) * 8 * (1 - later B) -
  Dy.sums [B.span, keyspan B, pair, side] (triangle B * (queries Z B i).value * atKeys Z B i (keys Z B i)) * two (-3)
def headPlates [Reach] : List Plate := (attentionPlates Z B i x).take 2 ++ [single (scores Z B i) (scoreSum Z B i) [(scores Z B i).part "masked" - 1 + awake Z i * (1 - later B)]]
def headRules [Reach] : List Both := let f := (queryWords Z B i).field; let all := [tile B, keyspan B, Axis.key]; let a := awake Z i
  (attentionRules Z B i x).take 3 ++ exactly [plainSums B i "q_sums/distance" Z.head - times Z i (first Z B i x) "q" (channel Z.head), plainSums B i "k_sums/distance" Z.source - times Z i (first Z B i x) "k" (channel Z.source),
     picks Z i - weights i "sources" (each [Z.head, Z.source]), Dy.sums [tile B, Axis.key] (inRow B * (scores Z B i).part "highest") - a - f "others",
     Dy.sums all (shares Z B i) * two 193 + f "under" - a * two 193, f "factor" * (f "under" + f "over" + 1) + f "under" - a * two 193, a - weights i "awake" (each [Z.head])] :: (headPlates Z B i x).map (·.loose)
/-- The heads' bits, in the long world. -/
def Woken (L : World) (w : Layer) : Prop := ∀ e, Ok e → (weights i "awake" (each [Z.head])).val L e = w "awake" [e Z.head] ∧ (w "awake" [e Z.head] = 0 ∨ w "awake" [e Z.head] = 1)
def headMore [Reach] : List Both := (headPlates Z B i x).map (·.more) ++ (mixes Z B i).hashed :: [queries Z B i, keys Z B i, values Z B i, scores Z B i].map (·.tights) ++
  let r := (queryWords Z B i).field "reference"; [exactly [r - awake Z i * r]]
def attendedEx : Dy := Dy.sums [Z.head, pair, side] ((mixes Z B i).value * weights i "o" (.on [Z.d] :: channel Z.head))
def gatedRules : List Both := (expertRules Z B i).eraseIdx 4 ++ (expertPlates Z B i).map (·.loose)
def gatedMore : List Both := (expertMore Z B i).eraseIdx 3
def gatedEx : Dy := sum Z.neuron ((neuronSite Z B i false).value * weights i "down" (each [Z.d, Z.neuron])) +
  Dy.sums [Z.expert, Z.neuron] ((neuronSite Z B i true).value * (choice Z B i).plane 0 * weights i "routed_down" (each [Z.expert, Z.neuron, Z.d]))
def inner : Site := site i valueEntry "middle" "stream" (tok B [Z.d])
def outer : Site := site i wideEntry "x" "stream" (tok B [Z.d])
def furtherEx (ps : List Part) : Dy := (ps.map (·.updateEx B i x)).foldr (· + ·) 0
end
namespace Plan
variable (K : Plan) (B : Batch) (i : ℕ)
abbrev parts : List Part := K.mixers ++ K.seconds
def shapes : List (String × List Ix) := Bf16.shapes K.Z i ++ ("awake", each [K.Z.head]) :: K.parts.flatMap (·.shapes)
def middleSum : Dy := let x := streamEx K.Z B i; x + (attendedEx K.Z B i + furtherEx B i x K.mixers)
def addedSum : Dy := let y := (middles K.Z B i).value; y + (gatedEx K.Z B i + furtherEx B i y K.seconds)
def layerRules [Reach] : Both := let x := streamEx K.Z B i; let y := (middles K.Z B i).value
  .all [spelledOut i (K.shapes i), .all (headRules K.Z B i x), .all (K.mixers.map (·.rules B i x)), (inner K.Z B i).rules (K.middleSum B i),
    .all (gatedRules K.Z B i), .all (K.seconds.map (·.rules B i y)), (outer K.Z B i).rules (K.addedSum B i)]
def layerMore [Reach] : Both := let x := streamEx K.Z B i; let m := inner K.Z B i
  .all [.all (headMore K.Z B i x), .all (K.mixers.map (·.more B i x)), m.strict 0 valueEntry.second.width, m.tights, .all (gatedMore K.Z B i), .all (K.seconds.map (·.more B i m.value)), (outer K.Z B i).hashed,
    { exact := { sized := [(picks K.Z i, 1), (awake K.Z i, 1)] } }]
def bits : Among := ⟨i, "awake", each [K.Z.head], 0, 1, 0⟩
def headTags : Tags := [(.long, "awake/bit")] ++ attentionTags.take (attentionTags.length - (plateTags "middle" ++ siteTags streamEntry "middle" "stream").length)
def gatedTags : Tags := expertTags.filter (· ∉ codedTags streamEntry "x" "stream")
def layerTags : Tags := weightTags (K.shapes 0) ++ (headTags ++ (K.mixers.flatMap (·.tags) ++ ((plateTags "middle" ++ siteTags streamEntry "middle" "stream") ++ (gatedTags ++ (K.seconds.flatMap (·.tags) ++ codedTags streamEntry "x" "stream")))))
def lastTags : Tags := weightTags (lastShapes K.Z) ++ normTags "last/norm"
/-- In a narrow frame all kinds leave the stream at 0 from the model's width on. -/
def narrowed : List Ex := if K.Z.narrow then (K.parts.flatMap (·.adding)).map fun q => (1 - K.Z.live) * Bf16.Whole.counted i q.1 q.2 133 else []
def plainer (i : ℕ) : Blank := (⟨.weight, i, "awake"⟩, [K.Z.head, Axis.limb 4], 0) :: K.parts.flatMap (·.blank i)
def core : Core where
  probed w := K.probed (numbers w)
  probedEx := probedEx K.Z
  sets := (List.range K.Z.layers).flatMap fun i => K.bits i :: K.parts.flatMap (·.sets i)
  once := .all ((List.range K.Z.layers).flatMap fun i => { zero := K.narrowed i } :: K.parts.map (·.once i))
  onceKeys := K.parts.flatMap (·.onceKeys)
  data B := @bodyData B B.reach ++ K.parts.flatMap (·.data B)
  long B := longData K.Z B ++ K.parts.flatMap (·.long B)
  tabs := (site 0 wideEntry "x" "stream" []).relaid.coded :: codedTabs.take 2 ++ K.parts.flatMap (·.tabs)
  plates := (let s := site 0 valueEntry "middle" "normed_stream" []; single s.relaid s.given) :: (plates.take 3 ++ plates.drop 5) ++ K.parts.flatMap (·.plates)
  rules B := .all (spelledOut 0 (lastShapes K.Z) :: normRules K.Z B 0 "last/norm" "last/numbers" (streamEx K.Z B K.Z.layers) :: (List.range K.Z.layers).map (@layerRules K B · B.reach))
  more B := .all ({ exact := { sized := [(streamEx K.Z B 0, 2 ^ 128)] } } :: (List.range K.Z.layers).map (@layerMore K B · B.reach))
  tags := K.lastTags ++ K.layerTags
  longKeys := ["powers", "words", "route/ones", "route/starts", "route/ends", "route/shares"] ++ K.parts.flatMap (·.longKeys)
  blank := (List.range K.Z.layers).flatMap K.plainer
  naming B := let N := naming K.Z B; ⟨fun n => K.parts.findSome? (·.naming B |>.name n) <|> N.name n, N.axes ++ K.parts.flatMap (·.naming B |>.axes)⟩
def still : Bool := ∀ i < K.Z.layers, ∀ q ∈ K.parts.flatMap (·.adding), ∃ x ∈ K.plainer i, x.1 = ⟨.weight, i, q.1⟩ ∧ x.2.2 = 0 ∧ x.2.1.Nodup
/-- Names come once, and the one-time rules read weights and their own advice. -/
def tidy : Bool := (K.core.tags.Nodup ∧ K.core.apart) ∧ (K.core.onceKeys.Nodup ∧ K.core.once.reads (frameKeys ++ K.core.onceKeys) [] ∧ ∀ k ∈ frameKeys, k ∉ K.core.onceKeys) ∧ K.mixers.length ≤ 4 ∧ K.seconds.length ≤ 4 ∧ K.Z.sources < 2 ^ 100 ∧
  K.core.blank.all (fun q => q.1.key ∉ movedKeys ∧ q.2.2.names = []) ∧ K.still
def Forced : Prop := K.Z.ok B ∧ (∀ P ∈ K.mixers, P.Forced K.Z B "norm1" "numbers1") ∧ ∀ P ∈ K.seconds, P.Forced K.Z B "norm2" "numbers2"
def Total : Prop := K.tidy ∧ (∀ P ∈ K.mixers, P.Total K.Z B "norm1" "numbers1" 547) ∧ ∀ P ∈ K.seconds, P.Total K.Z B "norm2" "numbers2" 266
end Plan
end KL.Bf16.Mix
