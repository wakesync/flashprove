-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the commit proof of a class states more for requests of several chunks (KL.Reach.Int.once). -/
import Protocol.Hiding.IntegerFormat
import KL.ReachInts
namespace Readable.Menu.Scope
open List Model Format
variable [M : Outline] (m : Scope)

def warmest : ℕ := 2764
/-- Queries past the first chunk are scaled by one public rule, or not at all. -/
def warmth : G Unit := do
  let heat := axis "heat" 32; let warm ← fitted "model/ints/warm" [heat]; let heats ← fitted "model/ints/heats" []
  m.atMost heats 1 1
  m.holds (warm - 2 ^ 11 - heats * ↑(← numbers [heat] (KL.Reach.Int.warmth.map (· - 2 ^ 11))))
  m.holds (warm.fix [heat] 0 - 2 ^ 11); m.atMost (2 ^ 11) warm 11; m.atMost warm warmest 11
/-- The bounds on q once more, for the warmest queries of a layer that doesn't turn. A far layer is one. -/
def heat : G Unit := do
  let turns ← m.word "turns"; let heat := warmest * (1 - turns)
  m.atMost ((← m.word "q") * heat * (sums + 1) + 1) ((2 ^ 15 - 130) * 2 ^ 35) 50
  m.atMost ((← m.word "q_reach") * heat + 1) (((← m.word "q_length") - 10) * 2 ^ 35) 57
  Menu.holds ((← isOn s!"{m.place}/ints/far") * turns)
/-- A family that isn't served is off. -/
def off (kinds : List String) : G Unit := kinds.forM fun kind => do Menu.holds (← isOn s!"{m.place}/{m.family}/{kind}")
/-- Layers go in fours. If the last of four is a live layer of ints, at least one of them is far. -/
def farLayers : G Unit := (range' 0 (layers / 4) 4).forM fun first => do
  notNegative (added (← (range' first 4).mapM (isOn s!"layer{·}/ints/far")) - (← isOn s!"layer{first + 3}/ints/block")) 4
end Readable.Menu.Scope
