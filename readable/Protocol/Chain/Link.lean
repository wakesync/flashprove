-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The term on e, down to the held tables (spec/LONG.md, section 5, step 8; functions/far/CALLS.md, "The link"). -/
import Protocol.Chain.Reading
import Protocol.Descent
namespace Readable.Chain
open List hiding span
open Model hiding heads
open Bfloat (heads source coordinates)
variable [M : Far] (w : OnPairs)

def stripAt (card slot strip : Ix) : Ix := digits [(card, M.cards), (slot, M.slots), (strip, strips)]
/-- The reference r of a row, or the digits of 2048 r in base 16 from rung 2 on. -/
def Region.tops (r : Region) : List Tensor :=
  if !isTotal then [r.rows.number (range 7) - r.rows.number (range' 7 7)] else (range' 2 63).map fun l =>
    r.rows.number (range' (4 * l - 11) ((if l < 64 then 4 * l - 7 else 258) - (4 * l - 11))) * (2 ^ (11 - 4 * l) : ℕ)
/-- Public arrays: which strips of its slot a strip sees, which slots hold earlier chunks of a slot's request, and what takes
weights on (card, slot, strip) to the tokens. -/
structure Seen where
  (near earlier : Leaf) (spread : (Ix → Ix → Ix → Ex) → P Tensor)
def seen : P Seen := do
  let strip := axis "strip" strips; let n := M.spans / strips
  let kind := .map 1 fun i => sum low < n; same i[0]! (n * i[1]! + low)
  let toStrip ← Atom.numbered { name := "map", axes := [span, strip], kind, masks := [[], []] }
  let earlier := (seated ×ˢ seated).map fun (a, b) => KL.Far.truth (a / parts = b / parts ∧ b < a)
  pure ⟨← dense [strips, strips] (indicator (strips ^ 2) fun i => i % strips ≤ i / strips),
    ← dense [M.cards, M.slots, M.cards, M.slots] earlier,
    fun x => return ((← knownOn [card, slot, strip] fun i => x i[0]! i[1]! i[2]! : Tensor) * toStrip).summed [strip]⟩
variable (C : Seen)

/-- The scores' term is X x Y on (card, slot, strip, source, coordinate, rank, mantissa). X adds the weights of a strip's queries
by rank and mantissa, and Y the table's entries for the keys that the strip sees. -/
def overRows : Summand := let n := M.cards :: M.slots :: strips :: sizes (source :: coordinates) ++ ranks false ++ [8, 16]
  { dims := stacked n, byCard := true, unknown := replicate 2 (range n.length, 1) }
/-- Y at its point is table x K on (card, rank, mantissa), where K adds the weights of the keys: those of the same slot,
and those of earlier chunks times the layer's bit far. -/
def overKeys (table : Leaf) : List Summand := let n := M.cards :: table.shape; let all := range n.length
  [[], [([0], 1)]].map fun bit => { dims := stacked n, byCard := true, known := [(all.tail, table)], unknown := (all, 1) :: bit }
/-- What both sum-checks left, and the rest of the layer's term, as terms on tables. -/
def Region.join (r : Region) (layer : ℕ) (s u v : Reduced) : P (List Tensor) := do
  let onHead ← define "on heads" (arr h < volume heads; w.onHead layer h)
  let onHead : Tensor ← vectorOn heads (onHead [·])
  let onRows (c slot strip : Ix) := s.eq 0 c * s.eq 1 slot * s.eq 2 strip
  let onStrip (c slot strip : Ix) := w.onStrip [stripAt c slot strip]
  let onKeys (c slot strip : Ix) := w.onKeyStrip [stripAt c slot strip]
  let seenBy (c slot other : Ix) := u.eq 0 c * onKeys c slot other * sum strip < strips;
    u.coef * C.near [strip, other] * onRows c slot strip +
      v.coef * sum c' < M.cards, slot' < M.slots; C.earlier [c', slot', c, slot] * onRows c' slot' strip
  let onSource : Tensor ← knownOn [source] s.weights[3]!
  let onCoordinate : Tensor ← knownOn coordinates fun is => product (is.mapIdx fun n i => s.eq (4 + n) i)
  let keys := (← C.spread seenBy) * (← byPosition w.onKey) * (onSource * onCoordinate) * (← looked r.k none u.weights.tail)
  let rows := (← C.spread fun c slot strip => s.coef * onRows c slot strip * onStrip c slot strip) * onHead * onCoordinate *
    (r.picked * onSource).summed [source] * (← looked r.q w (s.weights.drop 8))
  -- The total weight of the keys that a row sees.
  let all ← define "total" (arr ; sum i < stripLength; w.onKey [i])
  let far (c slot _strip : Ix) :=
    sum c' < M.cards, slot' < M.slots, other < strips; C.earlier [c, slot, c', slot'] * onKeys c' slot' other * all []
  let keyWeight := (← C.spread fun c slot strip => sum other < strips; C.near [strip, other] * onKeys c slot other * all []) +
    r.far * (← C.spread far)
  let base := added (← (w.onTops.zip r.tops).mapM fun (x, top) => return (← byPosition x) * top) + (← byPosition w.onRow)
  pure [keys, rows, r.far * (← vectorOn [card] (v.coef 1 * v.eq 0 ·)), (← C.spread onStrip) * keyWeight * base * r.live * onHead,
    (← knownOn [] w.onLater) * r.live.fix [card] 0 * onHead]
/-- A few layers share their sum-checks. -/
def joinFew (few : List (Region × ℕ)) : F Unit := do
  hint "queries and keys" (w, few)
  let rows := (← move (few.map fun _ => overRows)).left
  let table ← tableAt (rows.head!.weights.drop 8)
  let summands ← rows.flatMapM (m := P) fun s => return overKeys (← table (s.coef 1))
  hint "keys" (w, few, rows)
  let keys := (← move summands).left
  for i in range few.length do
    for a in ← few[i]!.1.join w C few[i]!.2 rows[i]! keys[2 * i]! keys[2 * i + 1]! do addTerms (a.summed a.axes).terms
/-- **The link**, second part, ahead of the stage that closes these layers' tables. Look-ups descend before the next few begin. -/
def joinLayers (regions : List (Region × ℕ)) : F Unit := do
  modify ({ · with ways := mapM readStates })
  let C ← seen
  for (few, n) in (regions.toChunks (if isTotal then 1 else 4)).zipIdx do
    if n > 0 then descend [] []
    joinFew w C few
  modify ({ · with shared := [] })
end Readable.Chain
