-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The hybrid family, named "super" in keys: its axes, weights, tables and cuts (functions/super/FUNCTION.md). -/
import Protocol.Hiding.Kinds
import Protocol.Hiding.Gadgets
import KL.Menu
namespace Readable.Menu.Hybrid
open List Model
open KL.Super (Cut Box Code streamBox streamCode)

/-- The bounded axes. Experts have neurons in groups of 'grain'. -/
@[nospecialize] class Bounds where
  (group member keyHead query pick expert neuron : Axis) (shared : Axes) (grain : ℕ)
  /-- For state space blocks on requests of several chunks (Protocol/Hiding/Far): how many, and their order on (group, slot). -/
  (chunks : ℕ := 1) (order : List ℕ := [])
def bounds [M : Outline] [KL.Menu.Depth] : P Bounds := let grain := KL.Menu.Depth.grain
  return ⟨← bounded "group" 8, ← bounded "member0" 8, ← bounded "key_head" 32, ← bounded "query0" 4,
    ← bounded "pick" KL.Menu.Depth.picks.2, ← bounded "expert" (512 / M.cards), ← bounded "m0" (8192 / grain),
    ← inParts "s0" 8192 256, grain, 1, []⟩
variable [M : Outline] [B : Bounds]
def plain (name : String) (sizes : List ℕ) (first := 0) : Axes := sizes.mapIdx fun i => axis s!"{name}{first + i}"
def D := M.channels
def featureAxes := three :: D
def far : Bool := 1 < B.chunks
/-- The axes along a text, and the same for keys. -/
def chunkAxes : Axes := if far then bare [B.group, slot] else []
def keyChunks : Axes := chunkAxes.map fun a => axis ("key" ++ a.name) a.size
def text : Axes := chunkAxes ++ position
def keys : Axes := keyChunks ++ [keySpan, key]
def tap := axis "tap" 4
def side := axis "side" 2
def mixerHeads : Axes := [B.group, B.member, axis "member1" 2]
def headChannels := plain "channel" [2, 32]
def states := plain "state" [2, 2, 32]
def queries : Axes := [B.query, axis "query1" 4, B.keyHead]
def entries := plain "entry" [4, 32]
def home := axis "home" M.cards
def expertAxes : Axes := [home, B.expert]
def strand := axis "strand" 5
def quarters := plain "quarter" [2, 2]
def inQuarter := plain "latent" [2, 2, 2] 1 ++ [axis "latent" 32]
def routedNeurons := B.neuron :: plain "m" [B.grain / 128, 4, 32] 1
def sharedNeurons := B.shared ++ plain "s" [8, 32] 1
/-- The latent row has two or three features. -/
def byte (layer : String) : P Axis := bounded "byte" 3 s!"{layer}/bytes"
/-- A layer's weights by kind: key, rows, columns and bytes. A block's last matrix has two words for its cut. -/
def declared (i : ℕ) : R (List Shape) := do
  let X := mixerHeads ++ headChannels; let BC := B.group :: side :: states; let H := mixerHeads; let W := featureAxes
  let Q := queries ++ entries; let K := B.keyHead :: entries; let L := quarters ++ inQuarter; let E := expertAxes
  let own := [owner, B.expert]; let N := routedNeurons; let S := sharedNeurons
  let cut (key : String) := [(key ++ "_keep", [], [axis "eighth" 8], 2), (key ++ "_least", [], [axis "eighth" 8], 3)]
  let kinds := [("state_space", [("x", X, W, 1), ("x_taps", [], X ++ [tap], 2), ("x_bias", [], X, 3), ("bc", BC, W, 1),
      ("bc_taps", [], BC ++ [tap], 2), ("bc_bias", [], BC, 3), ("z", X, W, 1), ("z_scale", [], X, 1), ("step", H, W, 1),
      ("step_scale", [], H, 1), ("step_bias", [], H, 3), ("rate", [], H, 3), ("skip", [], H, 3), ("floor", [], H, 1)]),
    ("attention", [("q", Q, W, 1), ("k", K, D, 2), ("v", K, D, 2), ("o", D, Q, 2)] ++ cut "o"),
    ("experts", [("router", E, D, 2), ("router_scale", [], E, 1), ("bonus", [], E, 3), ("expert_scale", [], E, 2),
      ("latent", L, D, 2), ("grade", own, N, 1), ("down", own ++ strand :: inQuarter, N, 1), ("routed_out", D, L, 2),
      ("shared_up", S, W, 1), ("shared_down", D, S, 2), ("shared_down_scale", [], D, 2)] ++ cut "shared_down" ++
      [("up", own ++ N ++ [← byte s!"layer{i}"], L, 1)]),
    ("narrow", ("out", D, X, 2) :: cut "out"), ("wide", ("wide_out", D, X, 3) :: cut "wide_out")]
  kinds.flatMapM fun (kind, shapes) => do
    let m ← view s!"layer{i}" "super" kind
    shapes.mapM fun (key, rows, columns, bytes) => m.shape s!"layer{i}/super/{key}" rows columns bytes

/-- Bytes that are forms of a code's bits. -/
def coded (K : KL.Super.Code) (code : Tensor) (byte : Axis) : R Tensor := return added (← K.forms.mapIdxM fun i (one, coefs) => do
  let this ← if byte.masks.isEmpty then mapOf [] [byte] [i] else marking [byte] (· = i)
  pure (this * (one + pick (code.from K.first).bits coefs)))
def forms (code : Tensor) : R (Tensor × Tensor) := return (code - streamBox.middle, ← coded streamCode code three)
def earlier (a : Tensor) : Tensor := a.rename text keys
def times (x : Tensor) (w : Tensor) : Tensor := (x * w).summed (w.axes.filter (· ∈ x.axes))
def positionBits : ℕ := (max (B.chunks * positions) 1024 - 1).size
/-- Further bits of a scan's weights. -/
def finer : ℕ := if far then 4 else 0

variable (m : View)
/-- The first axes are chunks and the last slots. An entry's planes are filled up until a place has a multiple of four. -/
def laid (name : String) (tokens axes : Axes) (lane : Axis) (fields : Fields) (hashed : Bool) : R Part := do
  let width := (fields.map (·.2)).sum; let ways := [firstSlot axes (roundUp width 4), firstSlot axes width]
  let (chunk, slots) := axes.splitAt ((ways.find? fun i => volume (axes.drop i) * width % 4 = 0).getD ways.head!)
  let spare := roundUp width (4 / (volume slots).gcd 4) - width
  let t ← table s!"{m.name}/{name}" [] tokens chunk slots lane (fields ++ [("spare", spare)]) hashed
  if spare > 0 then t.zeroProduct (t "spare") 1
  pure { grid := t }
/-- A place belongs to one token, or has words of 32 tokens. -/
def byToken (name : String) (axes : Axes) (fields : Fields) (hashed := false) :=
  laid m name m.tokens.tail axes.dropLast axes.getLast! fields hashed
def words (name : String) (axes : Axes) (fields : Fields) (hashed := true) := laid m name [m.slot, span] axes pos fields hashed
def wordAxes (axes : Axes) : Axes := m.tokens.dropLast ++ axes ++ [pos]
/-- **A cut** brings a row of n sums to a fixed length: x is sums x ⌊2 ^ top / step⌋ / 2 ^ shift, boxed into a hashed code.
Returns the table of the step. -/
def cut (C : Cut) (X : Box) (axes : Axes) (sums n ε : Tensor) (result : R (Tensor × Atom)) : R (Part × Tensor) := do
  let t ← byToken m "rest" axes (("rest", C.shift) :: boxFields X)
  let sums : Tensor := { ← t.store "sums" sums with brief := true : Atom }
  let root := { ← words m "root" [] (stepFields C) with latest := t.grid }
  let uncapped ← step root C n ((sums * sums).summed axes + ε)
  let scaled := sums * (← divide (← words m "factor" [] (divideFields (C.top + 1) C.top)) (2 ^ C.top) uncapped) +
    2 ^ (C.shift - 1)
  let (code, x) ← result; let excess ← box t X
  require (t.grid.table.id ∉ sums.reads ++ x.reads) "a cut reads its rest"
  t.rule (t "top" - code.from X.low); t.rule (2 ^ C.shift * x + (t "rest" + 2 ^ C.shift * excess) - scaled)
  pure (root, code)
/-- Blocks of several kinds write one stream, each with a cut of its own. -/
def newStream (C : Cut) (sums ε : Tensor) (into : Stream) : R Stream := do
  let (root, _) ← cut m C streamBox D sums (← wordsOf "model/super/start_count" [] 14) ε do
    pure (into.table "code", ← m.own into.x)
  pure { into with step := into.step + root "step", caps := into.caps + (root "step").top, tables := into.tables ++ [root.grid] }
def entered (s : Stream) : R Stream := return { s with x := ← m.own s.x, features := ← m.own s.features, step := m.here s.step }
/-- The residual sum. The word keep leads from the old stream's unit to the block's, and the words least add up to ε. -/
def ended (w : String → Tensor) (key : String) (C : Cut) (old : Stream) (update : Tensor) (into : Stream) : R Stream :=
  let keep := w (key ++ "_keep"); let least := w (key ++ "_least")
  newStream m C (keep.fix keep.sized 0 * (old.step * old.x) + update) (2 ^ C.point * least.summed least.axes) into
end Readable.Menu.Hybrid
