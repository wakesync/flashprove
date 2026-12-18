-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The hybrid family's attention and state space blocks on requests of several chunks (KL.Super.Hybrid.Far, KL.Super.Low). -/
import Protocol.Hiding.Far.Deal
import Protocol.Hiding.Hybrid
import KL.ReachSuperRules
namespace Readable.Menu.Far
open List Model Hybrid
open KL.Reach (Deal)
open KL.Super.Hybrid.Far (dropping)
variable [M : Outline] [B : Bounds] [Deal]

/-- A piece with its table of scores, their gaps under a top, and the sums over keys of marks, and of weights times values. -/
structure Scored extends Piece where
  (scores : R Grid) (gaps marks : Tensor → Tensor) (mixed : Tensor → Tensor → Tensor) (values : Tensor)
/-- A row's own chunk is one segment. In the first chunk the factor has larger steps. -/
def attention (C : Common) (pieces : List Piece) : P Block := do
  let coarser : Tensor ← numbers seat ((range (volume seat)).map fun i => if chunk i = 0 then 32 else 1)
  return fun m w old into => do
    let (q, k, v) ← projected m w old; let K := B.keyHead :: entries; let bound : Tensor := 2 ^ 30 - 1
    let near : Scored :=
      { name := "near", asked := id, back := id, scores := scoreTable m "scores" fold, values := earlier v
        gaps top := let top := (C.rows * top).summed [span]; top - C.later * top + (2 ^ 31 + 15 * 2 ^ 17 - bound) * C.later -
          (C.tiles * (q * earlier k).summed entries).summed [span, keySpan]
        marks a := (C.rows * a).summed [row, fold, key], mixed a b := (C.tiles * a * b).summed (row :: fold :: keys) }
    let all := near :: (← pieces.mapM fun p => do
      let k ← p.gathered m k K
      pure { p with scores := scoreTable m s!"{p.name}/scores" farFold, values := ← p.gathered m v K, marks := up
                    gaps top := down top - (down (p.asked q) * k).summed entries, mixed a b := up (a * b) })
    let t ← words m "words" queries
      [("top", 31), ("ties", (Deal.n * positions - 1).size), ("factor", 25), ("rest", 62), ("room", 62)]
    let store (name : String) (a : Tensor) (more : Axes := []) := stored name a (m.tokens ++ queries ++ more)
    let top ← store "row_top" (t "top" - bound)
    let tops ← all.mapM fun p => do
      let own := (← words m s!"{p.name}/tops" (queries.rotate 2) (segmentFields dropping 14)).grid
      let (steps, weight) ← lowered dropping own
      pure (p, own, weight, ← store "top" (p.asked top - 2 ^ 17 * steps))
    discard (t.hold "ties" (added (tops.map fun (p, own, _) => p.back (own "tops")) - 1))
    let (totals, mixes) := unzip (← tops.mapM fun (p, own, weight, top) => do
      let scores ← p.scores; let (gap, atTop, weights) ← falling { grid := scores }
      scores.rule (p.gaps top - gap)
      marked own (p.marks (2 ^ 14 * atTop + atTop + (scores "marker").plane 0))
      pure (p.back (weight * (← store "total" (p.mixed weights 1))),
        p.back (weight * (← store "mix" (p.mixed weights p.values) entries))))
    let total := t "rest" + t "room" + 1
    t.rule (coarser * added totals - total); t.rule (t "factor" * total + t "rest" - 2 ^ 68)
    averaged m w (coarser * t "factor" * (← stored "mix" (added mixes) q.sized)) 27 old into

/-! ## State space blocks go by groups: a card has one group's heads at all tokens of the batch. -/
def upper := axis "upper" M.cards
/-- The axis upper takes the place of the groups, and names the card from which tokens come. All slots count as one text. -/
@[reducible] def byGroups : Bounds :=
  { B with group := { upper with masks := B.group.masks }, chunks := Deal.n, order := counted }
/-- A key is in the same span or in the one before, which may end the chunk before. The walk starts afresh with each request. -/
def behind : P Behind := do
  let own := [upper, slot]; let keys := keyChunks (B := byGroups); let n := volume own
  let here := (← equal upper keys[0]!) * (← equal slot keys[1]!); let same := here * (← identity span keySpan)
  let before := here * (← mapOf [span] [keySpan] ((range M.spans).map (· - 1))) * (← marking [span] (· > 0)) +
    (← marking (own ++ keys) fun i => counted[i / n]! = counted[i % n]! + 1 ∧ chunk (i / n) > 0) *
      (← marking [span] (· = 0)) * (← marking [keySpan] (· + 1 = M.spans))
  let lookingBack (more : Axes) (back : ℕ → ℕ) : P Tensor := do
    let apart (n : ℕ) := marking (more ++ [pos, key]) fun i => i / 32 % 32 + n = i % 32 + back (i / 1024)
    pure (same * (← apart 0) + before * (← apart 32))
  pure ⟨← lookingBack [tap] (3 - ·), ← lookingBack [] 1, (← marking own (chunk · = 0)) * (← marking position (· = 0)),
    pure ((← numbers own (counted.map (· * positions))) + (← counting position))⟩
/-- The sums cross to the card of their group as stored copies, and so does the output on its way back. -/
def mixer : P (List (View × Bool) → Block) := do
  let back ← behind; let group := (bare [B.group]).head!; let other := axis "other_card" M.cards; let home := mixerHeads
  let ownGroup ← identity card group; let itsCard ← identity group other; let theirCard ← identity upper other
  let ownTokens ← equal card upper; let _ := byGroups
  return fun kinds m w old into => do
    let own (key : String) : Tensor := if ["x_taps", "x_bias", "bc_taps", "bc_bias", "z_scale", "step_scale", "step_bias", "rate",
      "skip", "floor"].contains key then ((ownGroup * w key).summed [group]).named "own" else w key
    let across (key : String) (lines : Axes) := stored s!"{key}_across"
      ((ownGroup * theirCard * (times old.features (w key)).rename [card] [other]).summed [group, other]) (m.tokens ++ lines)
    let tapped (key : String) (a : Atom) := (own (key ++ "_taps") * (back.recent * earlier a).summed keys).summed [tap]
    let x ← across "x" (mixerHeads ++ headChannels); let z ← across "z" (mixerHeads ++ headChannels)
    let bc ← across "bc" (byGroups.group :: side :: states)
    stateSpace back m own (kinds := kinds) (old := old) (into := into)
      { x k := return tapped "x" (← k.own x), z k := return ← k.own z, bc := tapped "bc" (← m.own bc)
        step := ← across "step" mixerHeads, leave k o := stored "back"
          ((itsCard * ownTokens * Tensor.rename o [card] [other]).summed [other, upper]) (k.tokens ++ home ++ headChannels) }
end Readable.Menu.Far
