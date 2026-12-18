-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention over long requests: held tables, and constraints on implicit sums (functions/far/FUNCTION.md, sections 3 to 5). -/
import Protocol.Chain.Carry
import Protocol.Floats.Layer
namespace Readable.Chain
open List hiding span
open Model hiding heads piece words attention
open Bfloat hiding attention
open KL.Bf16 (turnedEntry valueEntry farEntry)
open KL.Far (First.lacking First.exponent First.scale First.top Total.level)
variable [M : Far] (name : String)

/-- Public arrays: the signs of a turn; 1 at the heat that a query takes, by the chunks up to the next token;
and for each slot the first slot of its request. -/
structure Common where
  (rotation warming toFirst : Tensor)
def home : Axes := [cardAxis "home", axis "home_slot" M.slots]
def common : R Common := do
  let last := axis "is_last" 2; let n := heat.size
  let heated ← marking [card, slot, last, heat] fun i => i % n = seated[i / n / 2]! % parts + i / n % 2
  let isLast ← marking (position ++ [last]) fun i => (i / 2 + 1) / positions = i % 2
  pure ⟨← numbers [trig, side, other] [1, 0, 0, 1, 0, -1, 1, 0], (heated * isLast : Tensor).summed [last],
    ← mapOf [card, slot] home (seated.map fun a => seated.idxOf (a / parts * parts))⟩
variable (C : Common)

/-- A hashed table that stays open until the chain has run. -/
def held (key : String) (along j2 slots lanes : Axes) (fields : List (String × ℕ)) : X Grid :=
  table s!"{name}/{key}" [] along j2 slots default fields (hashed := true) (fill := 256) (lanes := lanes)
/-- One-hot codes of the numbers of q or k, which are tied to their cells. Returns them, and for the first program each
number's exponent beyond its rank and a bound on the square of each head's length. -/
def codes (key : String) (x : Site) (heads : Axes) (least floor : ℕ) : X (Grid × Tensor × Tensor) := do
  let K := M.setting.code
  let t ← held name s!"{key}_codes" tokens.tail (heads ++ coordinates.take 2) [] (coordinates.drop 2) [("planes", K.width)]
  let form := Bfloat.formAt t 0
  let part (role : String) (f : KL.Spec.Lin) : X Tensor := return ← stored s!"{t.table.name}/{role}" (form f)
  t.change ({ · with table.coded := K.hashed.map fun f => (form f).form?.get!.2 })
  let number := (← part "mantissa" K.mantissa) * (← part "power" K.raised)
  let size : Tensor := (x.form x.entry.cell.size).named "cell"; let level : Tensor := (x.form KL.Bf16.Store.level).named "cell"
  if isTotal then rule (number - 64 * size); rule (form Total.level - level); return (t, 0, 0)
  rule (number - form First.lacking - size)
  pure (t, 4 * level + form First.exponent - 127 + least,
    ((← part "scale" (First.scale floor)) * (← part "top" First.top)).summed coordinates)
/-- All tables that fix the labels. A row has its reference; in the first program its keys are lifted to common ranks, and
|reference| + (a bound on its scores) is at most 126. Each card has a copy of the words heard and far.
The constraints that read held tables alone bound the labels. -/
def reach (q k : Site) (number : ℕ) : X (Region × List Grid) := do
  let spare := axis "spare" 32
  let rows ← held name "rows" [slot, span] heads [] [pos] <|
    if isTotal then [("top", 258)] else [("plus", 7), ("minus", 7), ("left", 7), ("square", 45), ("room", 62)]
  let keys ← if isTotal then pure none else
    some <$> held name "keys" [slot, span] [source] [] [pos] [("lift", 8), ("longest", 34), ("room", 34)]
  let copies ← held name "copies" heads [] [source] [spare] [("on", 1), ("far", 1)]
  exact (copies "on" - (← read name "heard")); exact (copies "far" - (← read name "far").fix [quantity, piece] 0)
  let (queries, exponent, square) ← codes name "q" q heads 14 12
  let (others, exponent', square') ← codes name "k" k [source] 28 18
  let picked := (copies "on").fix [spare] 0; let live := picked.summed [source]
  let reaching ← keys.elim (pure []) fun keys => do
    let lift := keys "lift" - 99
    rule (exponent + (picked * lift).summed [source]); rule (exponent' - lift)
    -- A map of its own keeps the two claims' row values apart, as the planner does.
    let same (a : Tensor) : X Tensor := do
      let first := ((← mapOf [] [span] [0]) * a).summed [span]
      pure (a - (C.toFirst * (first.fix [pos] 0).rename [card, slot] home).summed home)
    pure [square - rows "square", square' + keys "room" - keys "longest",
      (picked * keys "longest").summed [source] * rows "square" + rows "room" - rows "left" * rows "left" * 2 ^ 48,
      ← same (keys "lift"), ← same (keys "longest")]
  let bounds := live * (live - 1) :: reaching ++ [copies "on", copies "far"].map fun a => a - a.fix [card] 0
  let far := (copies "far").fix (heads ++ [source, spare]) 0
  pure ({ number, q := queries, k := others, rows, picked, live, far, bounds }, rows :: keys.toList ++ [copies, queries, others])
/-- These constraints join when the held tables close. -/
def Region.bound (x : Region) : R Unit := do
  for t in [x.q, x.k] do M.setting.code.rules.forM fun r => let f := Bfloat.formAt t 0; t.zeroProducts (r.map (.map f f))
  let all := x.rows "plus" + x.rows "minus" + x.rows "left" - 126
  if !isTotal then x.rows.zeroProduct (x.rows "plus") (x.rows "minus"); x.rows.zeroProduct all all
  x.bounds.forM (rule ·)

/-- The weights of a row's pairs add up to total, and weigh the values to mix. The factor is 1 / total, rounded down, and is at
least 1. In the first program it has one word, and in the other a reference that is one less would make total pass 1.
Returns the output, the values, the pairs and the held tables. -/
def attention (n : Normed) (number : ℕ) : X (Tensor × Tensor × Region × List Grid) := do
  let _ : Seating := alone; let turns : Tiles := ⟨0, 0, 0, C.rotation⟩
  let [q] ← siteTable s!"{name}/q" [turnedEntry] (heads ++ coordinates) | throw "q"
  let [k] ← siteTable s!"{name}/k" [turnedEntry] (source :: coordinates) | throw "k"
  let [v] ← siteTable s!"{name}/v" [valueEntry] (source :: coordinates) | throw "v"
  let values ← v.nearest ((n.tensor * (← read name "v")).summed channels)
  discard (turned name turns "q" q n ((C.warming * (← read name "heat")).summed [heat, heatPiece]))
  discard (turned name turns "k" k n)
  let (t, factor :: above :: below :: beyond :: margin) ←
    words s!"{name}/query" (if isTotal then [2, 2, 6, 6, 6] else [1, 1, 6, 6]) heads | throw "query"
  let [o] ← siteTable s!"{name}/o" [farEntry] (heads ++ coordinates) (hashed := true) | throw "o"
  closeAfter 0 { tables := [q.table, k.table, t] }; closeAfter 1 { tables := [v.table] }; closeAfter 2 { tables := [o.table] }
  let (r, tables) ← reach name C q k number
  let implicit (kind : ℕ) : X Tensor := return ← implicitSum kind r.number
  let total ← implicit 0; let heard := (← read name "heard").summed [source]; let one := two (24 + 179)
  exact (factor - above - two 24)
  exact (factor * total * two 179 + factor * (1 - heard) * two 179 + below - one)
  exact (factor * (below + beyond + 1) + below - one)
  for x in margin do exact ((256 * (total + 1 - heard) + (← implicit 1) - 1) * two 179 - 1 - x)
  pure (← o.nearest (factor * two (-24) * (← implicit 2)), values, r, tables)
/-- The chain reads the values only under the weights c that the layer's stage left. A held table has these integers.
Returns it with its exact constraint, which the caller takes. -/
def foldValues (r : Region) (values c : Tensor) : X (Region × Table × Tensor) := do
  let left ← getThe Relation
  let (t, [raised]) ← words s!"{name}/pairs/keys" [13] [source] | throw "keys"
  modifyThe Relation fun _ => left
  pure ({ r with keys := (r.picked * (raised - two 400)).summed [source] }, { t.table with aside := true },
    raised - two 400 - (c * values * two 133).summed coordinates)
end Readable.Chain
