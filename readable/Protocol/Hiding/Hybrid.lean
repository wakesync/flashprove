-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention and experts on a latent row (KL.Super.Attention, Experts), and the hybrid family's layers. -/
import Protocol.Hiding.StateSpace
namespace Readable.Menu.Hybrid
open List Model
open KL.Super
variable [M : Outline] [B : Bounds] (C : Common) (m : View) (w : String → Tensor)

open KL.Super.Attention in
/-- A key's weight from its gap under the row's top, as the product of two forms. The coarse one goes by the step. The fine one
reads seven bits within the step, and gates. Returns the gap, whether it is 0, and the weight. -/
def falling (t : Part) : R (Tensor × Tensor × Atom) := do
  let (gap, markers) ← pieces t steps; let planes := ((t "offset").slice 10 17).bits ++ (t "gates").bits
  Model.gates t.grid (Attention.gates.map fun (one, coefs) => one + pick planes coefs)
  pure (gap, markers.head!, ← t.store "weights"
    ((← t.store "coarse" (pick markers coarse)) * (← t.store "fine" (-122 + pick planes fine + pick markers lifts))))
def projected (old : Stream) : R (Atom × Atom × Atom) := do
  let t ← byToken m "queries" (queries ++ entries) (clampFields 23 9 11)
  let q ← t.store "q" (← clamp t 9 (times old.features (w "q")))
  let t ← byToken m "keys" (B.keyHead :: entries) (inField "k" (clampFields 39 18 12) ++ inField "v" (clampFields 39 18 14))
  let [k, v] ← ["k", "v"].mapM fun name => do t.store name (← clamp (t.part name) 18 (times old.x (w name))) | throw "keys"
  pure (q, k, v)
def scoreTable (name : String) (fold : Axis) : R Grid := table s!"{m.name}/{name}" [] [m.slot, row, pos]
  [fold, B.keyHead, B.query] [queries[1]!] key (pieceFields Attention.steps ++ [("gates", 17)])
/-- The sums have further bits. -/
def averaged (sums : Tensor) (further : ℕ) (old into : Stream) : R Stream := do
  let rounded ← byToken m "average" (queries ++ entries) [("value", 56 + further)]
  ended m w "o" afterNarrow old (times (← rounded.store "o" (← round rounded (55 + further) (41 + further) sums)) (w "o")) into
def attention (old into : Stream) : R Stream := do
  let (q, k, v) ← projected m w old; let scores ← scoreTable m "scores" fold
  let (gap, atTop, weights) ← falling { grid := scores }
  let t ← words m "words" queries [("top", 31), ("ties", positionBits), ("factor", 20), ("rest", 22 + positionBits),
    ("room", 22 + positionBits)]
  -- Scores count from their lower bound. Later keys lie under a ceiling that none comes near.
  let ceiling : Tensor := 2 ^ 31 + 15 * 2 ^ 17; let top := (C.rows * (t "top" - ceiling)).summed [span]
  scores.rule (ceiling + 1 - 2 ^ 30 + top - C.later * top -
    (C.tiles * (q * earlier k).summed entries).summed [span, keySpan] - gap)
  let mixed (values : Tensor) := (C.tiles * weights * values).summed (row :: fold :: keys); let total := t "rest" + t "room" + 1
  t.rule ((C.rows * atTop).summed [row, fold, key] - 1 - t "ties")
  t.rule (mixed 1 - total); t.rule (t "factor" * total + t "rest" - 2 ^ 41)
  averaged m w (t "factor" * (← stored "sums" (mixed (earlier v)) q.sized)) 0 old into

/-- For each pick a one-hot of this digit of an expert's number. Its one lies among the live entries. -/
def oneHot (digit : Axis) : R Tensor := do
  let t ← table s!"{m.name}/{digit.name}" [] [m.slot, span] [B.pick] (bare [digit]) pos [("on", 1)] (hashed := true)
  rule ((t "on").summed (bare [digit]) - 1)
  unless digit.masks.isEmpty do rule ((← narrowed (t "on") digit).summed [digit] - 1)
  narrowed (t "on") digit
/-- The experts whose rank passes an edge are the picks. Returns these as one-hots, and their shares. -/
def route (x step : Tensor) : R (Tensor × Tensor) := do
  let E := expertAxes; let t ← words m "route" E (pieceFields sigmoid.knots ++ [("margin", 42)]) (hashed := false)
  let score : Tensor ← t.store "score" (← curve t sigmoid (w "router_scale" * times x (w "router")))
  let edge ← words m "edge" [] [("edge", 42)]
  let margin ← t.hold "margin" (512 * (score + 2 ^ 8 * w "bonus") - (← counting E) - (edge "edge" - 2 ^ 42))
  let hot := (← oneHot m home) * (← oneHot m B.expert)
  rule (hot.summed [B.pick] - margin.top)
  let s ← words m "shares" [B.pick] [("score", 31), ("scale", 11), ("value", 63)]
  let own ← s.hold "score" ((hot * score).summed E)
  let scale := (← s.hold "scale" ((hot * w "expert_scale").summed E + 2 ^ 10)) - 2 ^ 10
  let ratio ← divide (← words m "ratio" [] (divideFields 40 35)) (2 ^ 24 * (step * step)) (own.summed [B.pick])
  pure (hot.rename [home] [owner], ← round s 62 43 (own * scale * ratio))
open KL.Super.Experts in
def experts (layer : String) (old into : Stream) : R Stream := do
  let L := quarters ++ inQuarter; let byte ← byte layer
  let (root, code) ← cut { m with name := m.name ++ "/latent" } latentCut latentBox L (times old.x (w "latent")) 1024 0 do
    let v ← byToken m "latent" L [("code", 11)] (hashed := true); pure (v "code", ← v.store "out" (v "code" - 1024))
  let features ← [("two_bytes", false), ("three_bytes", true)].mapM fun (kind, finer) =>
    return (← view layer "super" kind).on * (← coded (latentCode finer) code byte)
  let features ← stored "features" (added features) (m.tokens ++ byte :: L)
  let (hot, shares) ← route m w old.x (root "step")
  let h ← mirror (← byToken m "routed" (B.pick :: routedNeurons) mirrorFields) (times (hot * features) (w "up"))
  let total := (shares * times (hot * h * w "grade") (w "down")).summed [B.pick]
  -- Five lines of bytes stand for four finer ones.
  let braided : Tensor ← numbers (quarters ++ [strand]) ((range 20).map fun i => braid (i / 5) (i % 5))
  let t ← byToken m "total" L (clampFields 62 25 22)
  let gathered ← t.store "gathered" (← clamp t 25 ((braided * total).summed [strand]))
  let h ← rectifier (← byToken m "shared" sharedNeurons rectifierFields) (times old.features (w "shared_up"))
  ended m w "shared_down" afterExperts old
    (times gathered (w "routed_out") + w "shared_down_scale" * times h (w "shared_down")) into

abbrev Block := View → (String → Tensor) → (old into : Stream) → R Stream
variable (mix : List (View × Bool) → Block) (attend : Block)
/-- A layer is a state space block or none, and then attention or experts. Without a first block the middle
stream is the old one. -/
def block (i : ℕ) (old into : Stream) : R Stream := do
  let layer := s!"layer{i}"; let kind := view layer "super"; let all ← (← declared i).mapM (weight ·.name)
  let w (key : String) : Tensor := (all.find? (·.name = s!"{layer}/super/{key}")).get!
  let whole ← kind "layer"; let mixer ← kind "state_space"; let through ← kind "through"
  let table ← streamTable s!"{layer}/middle" mixer.tokens; let (x, features) ← forms (table "code")
  let middle ← mix [(← kind "narrow", false), (← kind "wide", true)] mixer w (← entered mixer old)
    { table, x := ← stored "middle/x" (x + (← through.own old.x)) (whole.tokens ++ D),
      features := ← stored "middle/features" (features + (← through.own old.features)) (whole.tokens ++ featureAxes) }
  let middle := { middle with step := middle.step + through.here old.step }
  let into ← attend (← kind "attention") w (← entered (← kind "attention") middle)
    { into with caps := into.caps + middle.caps }
  experts (← kind "experts") w layer (← entered (← kind "experts") middle) into
def family : P Family := do
  let owner ← view "start" "super" "family"
  pure { owner, forms, headForm := coded streamCode, block := block mix attend,
         start := fun embedded into => do
           newStream owner afterNarrow (2 ^ 12 * embedded) (← wordsOf "model/super/start_epsilon" [] 69) into }
end Readable.Menu.Hybrid
