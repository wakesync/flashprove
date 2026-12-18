-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A state space block (KL.Super.Mamba). It is narrow or wide: these differ in two curves and in the last norm. -/
import Protocol.Hiding.Scan
namespace Readable.Menu.Hybrid
open List Model
open KL.Super
variable [M : Outline] [B : Bounds] (back : Behind) (m : View) (w : String → Tensor)

/-- What a block takes from the stream, where a kind is live: sums under the taps of x and of B and C, and the sums of z and of
the step. leave brings the output to the last matrix. -/
structure Sums where
  (x z : View → P Tensor) (bc step : Tensor) (leave : View → Atom → P Atom := fun _ => pure)
def sums (features : Atom) : Sums :=
  let tapped (features : Tensor) (key : String) :=
    (back.recent * w (key ++ "_taps") * times (earlier features) (w key)).summed (tap :: keys)
  { x k := return tapped (← k.own features) "x", z k := return times (← k.own features) (w "z")
    bc := tapped features "bc", step := times features (w "step") }
variable (S : Sums)
/-- For each head, its gain over the length of its group. -/
def multiplier (wide : Bool) (t : Part) (squares gain : Tensor) : R Tensor := do
  let lengths ← words m "lengths" mixerHeads (rootFields 52 6) (hashed := false)
  let length := (← (← words m "length" mixerHeads [("length", 94)]).hold "length"
    ((← root lengths 6 squares) * gain + 2 ^ 34)).from 35
  let group ← words m "group" [B.group] (rootFields 63 0); let quotient ← words m "inverse" [B.group] (divideFields 53 63)
  let factor ← divide quotient (Gate.unit wide)
    (← root group 0 ((length * length).summed mixerHeads.tail + (← wordsOf "model/super/group_epsilon" [] 33)))
  let value ← t.hold "value" (factor * gain)
  pure (if wide then value.from 45 else value.from 47 + 1)
/-- The scan's value is rounded, gated by silu(z) and brought to a fixed length in each group. -/
def gated (wide : Bool) (scanned gain : Tensor) (old into : Stream) : R Stream := do
  let factors ← words m "multipliers" mixerHeads [("value", 95)] (hashed := false)
  let t ← byToken m "gate" (mixerHeads ++ headChannels) (("rest", 30 + finer) :: inField "silu" (siluFields (zSilu wide)) ++
    [("shifted_rest", Gate.cut wide)])
  let y ← shift t "y" scanned (if wide then 36 else 35)
  let sums : Tensor ← t.store "sums" (y * (← silu (t.part "silu") (zSilu wide) (w "z_scale" * (← S.z m))))
  let squares ← stored "squares" ((sums * sums).summed headChannels) (m.tokens ++ mixerHeads)
  let normed ← shift (t.part "shifted") "normed" (sums * (← multiplier m wide factors squares gain)) (if wide then 23 else 15)
  let last := Mamba.last wide
  ended m w last (if wide then afterWide else afterNarrow) old (times (← S.leave m normed) (w last)) into
/-- Each of the two kinds has its own x and scan. B and C are brought under a length, by factors that the gain makes up for. -/
def stateSpace (kinds : List (View × Bool)) (old into : Stream) : R Stream := do
  let xs ← kinds.mapM fun (k, wide) => do
    silu (← byToken k "x" (mixerHeads ++ headChannels) (siluFields (xSilu wide))) (xSilu wide)
      ((← S.x k) + 2 ^ 12 * w "x_bias")
  let t ← byToken m "bc" (B.group :: side :: states) (inField "silu" (siluFields bcSilu) ++ [("rest", 15)])
  let full : Tensor ← silu (t.part "silu") bcSilu (S.bc + 2 ^ 12 * w "bc_bias")
  let (factor, exponent) ← shorter (← words m "bc/words" [B.group, side] shorterFields)
    ((← numbers [side] [16, 1]) * (full * full).summed states)
  let bc ← shift t "shifted" (full * factor) 13
  let s ← words m "state" mixerHeads stateFields
  let (skip, high) ← gain m w s ((exponent - 22 * 2 ^ 22).fix [side] 1)
  let (near, far, edges) ← recurrence m w s back (w "step_scale" * S.step + w "step_bias")
    ((exponent + 44 * 2 ^ 22).fix [side] 0) high
  let weights ← stored "weights" ((← mapOf [] [window] [0]) * near + (← mapOf [] [window] [1]) * far)
    (wordAxes m (mixerHeads ++ [window]))
  let hots ← marks m edges
  (kinds.zip xs).foldlM (init := into) fun into ((k, wide), x) => do
    gated k w S wide (← scan x (← k.own bc) (← k.own weights) (k.here (2 ^ finer * skip)) hots) (s "gain") (← entered k old) into
end Readable.Menu.Hybrid
