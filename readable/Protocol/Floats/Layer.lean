-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tables and constraints of a layer in bf16 (functions/exact/FUNCTION.md, sections 1 and 3). -/
import Protocol.Floats.Site
import Protocol.Attention
import KL.Bf16Rules
namespace Readable.Bfloat
open List hiding span
open KL.Bf16 (turnedEntry valueEntry scoreEntry mixedEntry streamEntry gateEntry neuronEntry marginEntry)
open KL.Bf16 (stepStarts sigmoidSteps coded)
open Model hiding heads neurons expert piece words attention share
variable [M : Bfloat] [Q : Seating] (name : String)

/-- The bf16 numbers nearest to S. -/
def Site.nearest (x : Site) (S : Tensor) : X Tensor := do
  x.equals S; let a : Atom := { ← stored x.table.table.name x.value x.table.axes with carried := true }
  modify fun s => { s with named := a :: s.named }; pure a
def read (key : String) : X Tensor := return ← weight s!"{name}/{key}"
/-- A norm's output x factor gain, which is never rounded or stored. -/
structure Normed where
  (x factor gain : Tensor) (words : Grid)
def Normed.tensor (n : Normed) : Tensor := n.x * n.factor * n.gain * two (-148)
/-- The factor is the largest number of 14 bits whose square, times the total of squares and epsilon, is at most the width. -/
def norm (which : String) (x : Tensor) (along := channels) (group : Axes := [])
    (numbers := s!"numbers{which}") (gain := s!"gain{which}") : X Normed := do
  let (t, [mantissa, spare, step, costep, factor, low, high, total, below, above]) ←
    words s!"{name}/norm{which}" [1, 1, 7, 7, 8, 15, 15, 18, 18, 18] group | throw "norm"
  let numbers ← read name numbers; let given (i : ℕ) := (numbers.fix [quantity] i).summed [piece]
  let width := given 0 * two 562
  [total * two (-266) - (x * x).summed along - given 1, step * costep - two 223, mantissa + spare + 1 - two 13,
    factor - (mantissa + two 13) * step, low - factor * factor, high - low - (2 * factor + step) * step,
    width - low * total - below, high * total - width - above - 1].forM exact
  pure ⟨x, factor, ← read name gain, t⟩

/-! ## Attention -/
def tile := axis "tile" (triangle M.spans).length
def keySpan := axis "keyspan" M.spans
/-- Public arrays: a tile's spans and that of its queries, the keys that a query doesn't see, and the signs of a turn. -/
structure Tiles where
  (spans row unseen rotation : Tensor)
def tiles : R Tiles := do
  let spans : Tensor ← mapOf [tile] [span, keySpan] ((triangle M.spans).map fun (row, column) => row * M.spans + column)
  pure ⟨spans, ← mapOf [tile] [span] ((triangle M.spans).map (·.1)),
    (← laterKeys tile M.spans) + (← Q.foreign spans [tile] keySpan), ← numbers [trig, side, other] [1, 0, 0, 1, 0, -1, 1, 0]⟩
variable (C : Tiles)
/-- q or k: the sums are turned by committed cosines and sines, and rounded. -/
def turned (key : String) (x : Site) (n : Normed) (scale : Tensor := 1) : X Tensor := do
  let mut turn := ((← read name s!"turn_{key}") * C.rotation).summed [trig, half]
  if angles.head! ≠ span then
    let any := axis "any" angles.head!.size
    turn := (turn.rename (angles.take 1) [any] * (← mapOf [span] [any] (range span.size))).summed [any]
  let plain ← sums s!"{name}/{key}_sums" ((n.tensor * (← read name key)).summed channels) x.table.axes
  x.nearest ((byPosition turn * scale * plain.rename [side] [other]).summed [other])
/-- A weight is 2 ^ -(reference - q.k / 8), and some weight has the highest octaves. The factor is 1 / (their sum), rounded down.
A head that isn't awake sees no key (Protocol/Mixed). -/
def attention (n : Normed) (awake : Tensor := 1) : X Tensor := do
  let [q] ← siteTable s!"{name}/q" [turnedEntry] (heads ++ coordinates) | throw "q"
  let [k, v] ← siteTable s!"{name}/kv" [turnedEntry, valueEntry] (source :: coordinates) | throw "kv"
  let (t, [factor, below, above, reference, others]) ← words s!"{name}/query" [2, 6, 6, 9, 1] heads | throw "query"
  let [score] ← siteTable s!"{name}/scores" [scoreEntry] (heads ++ [key]) (j1 := [slot]) (rows := [tile, pos]) (fill := 256)
    | throw "scores"
  let [o] ← siteTable s!"{name}/o" [mixedEntry] (heads ++ coordinates) (hashed := true) | throw "o"
  closeAfter 0 { tables := [score.table] }; closeAfter 1 { tables := [q.table, k.table, t] }; closeAfter 2 { tables := [o.table] }
  let sources ← read name "sources"; let heard (a : Tensor) := ((sources * a).summed [source]).rename position [keySpan, key]
  let values := heard (← v.nearest ((n.tensor * (← read name "v")).summed channels))
  let products := C.spans * (← turned name C "q" q n) * heard (← turned name C "k" k n)
  score.equals ((C.row * (reference - awake * two 260)).summed [span] * 8 * (1 - C.unseen) -
    products.summed (span :: keySpan :: coordinates) * two (-3))
    (some (if awake.reads = [] then C.unseen else 1 - awake * (1 - C.unseen)))
  exact ((C.row * score.highest).summed [tile, key] - awake - others)
  let weights := C.spans * score.value * factor * two (-38); let one := two (38 + 155)
  exact (weights.summed [tile, keySpan, key] * one + below - awake * one)
  exact (factor * (below + above + 1) + below - awake * one)
  o.nearest ((weights * values).summed [tile, keySpan, key])

/-! ## Experts and neurons -/
/-- No logit passes the best, and the first expert whose gap is 0 is chosen. A one-hot names the step of the sigmoid in which the
best logit lies; a dense layer lifts it to the last. Returns the routed input and the chosen expert's one-hot. -/
def route (n : Normed) : X (Tensor × Tensor) := do
  let seats := splitAxis "seat" (roundUp (volume experts) 128) [4, 32]
  let (t, [best, below, above, share, _, sigmoid, first, ties]) ←
    words s!"{name}/route" [26, 26, 26, 14, 36, 8, 8, 8] | throw "route"
  let [gap] ← siteTable s!"{name}/gaps" [marginEntry] seats (hashed := true) | throw "gaps"
  let chosen ← table s!"{name}/chosen" [] [slot, span] [] experts pos [("on", 1)] (hashed := true)
  closeAfter 0 { tables := [gap.table] }; closeAfter 1 { tables := [t, chosen] }
  let best := best * two (-547) - two 271; let logits := (n.tensor * (← read name "router")).summed channels
  gap.equals (((← mapOf experts seats (range (volume experts))) * (best - logits)).summed experts)
  let lifted := best + (← read name "dense").fix [quantity, piece] 0 * two 271
  let step (values : List ℤ) : X Tensor :=
    return (t "on" * (← placed (t.slots ++ t.lanes) (32 * 92) (values.map (↑)))).summed (t.slots ++ t.lanes)
  [(← spelled (gap.form marginEntry.zero) seats) - first * (1 + 2 * ties), (← spelled (chosen "on") experts) - first,
    (chosen "on").summed experts - 1, (← step (stepStarts.map 1)) - 1,
    lifted - (← step stepStarts) * two (-133) - below * two (-547),
    (← step (stepStarts.tail ++ [2 ^ 405])) * two (-133) - lifted - (above + 1) * two (-547),
    sigmoid - (← step (0 :: sigmoidSteps.map (coded ·.2))), share - sigmoid * n.factor].forM exact
  pure (n.x * share * n.gain * two (-281), (chosen "on").rename (experts.take 1) [owner])
/-- What h = curve(gate sum) x up sum, rounded, adds to the stream. Routed sums are kept, so copies needn't read each expert. -/
def gated (routed : Bool) (input hot : Tensor) : X Tensor := do
  let part := if routed then "routed_" else ""; let held := if routed then [owner, expert] else []
  let [gate, neuron] ← siteTable s!"{name}/{part}neurons" [gateEntry routed, neuronEntry routed] neurons | throw "neurons"
  closeAfter 0 { tables := [gate.table] }
  let through (key : String) (x : Tensor) (inner : Axes) : X Tensor :=
    return (x * hot * (← read name (part ++ key))).summed (inner ++ held)
  let G ← through "gate" input channels
  gate.equals (← if routed then do pure ↑(← stored "sum" G gate.table.axes) else pure G)
  let ups ← sums s!"{name}/{part}ups" (← through "up" input channels) gate.table.axes routed
  through "down" (← neuron.nearest (gate.value * ups)) neurons

/-- **A layer**, from its input's norm and attention's output. before has what made the input.
Returns the next input and its table. A prescribed table closes ahead of all that its sums read. -/
def layer (n : Normed) (o : Tensor) (before : Closing) : X (Tensor × Grid) := do
  let [x] ← siteTable s!"{name}/middle" [streamEntry] channels | throw "middle"
  let middle ← x.nearest (n.x + (o * (← read name "o")).summed (heads ++ coordinates))
  let inner ← norm name "2" middle
  closeAfter 1 { tables := [x.table, inner.words] }; closeAfter 2 before
  for (w, wait) in matrices do closeAfter wait { weights := [← weight s!"{name}/{w.name}"] }
  let (share, hot) ← route name inner
  let update := (← gated name false inner.tensor 1) + (← gated name true share hot)
  let [y] ← siteTable s!"{name}/x" [streamEntry] channels (hashed := true) | throw "x"
  pure (← y.nearest (middle + update), y.table)
abbrev Layering := String → Normed → Closing → X (Tensor × Grid)
def plainLayer : X Layering := do let C ← tiles; return fun name n before => do layer name n (← attention name C n) before
end Readable.Bfloat
