-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The term on e comes to one point on rows and keys (spec/LONG.md, section 5, step 6; functions/far/FUNCTION.md, section 4). -/
import Protocol.Chain.Plan
import Protocol.Relation
namespace Readable.Chain
open List Model
open KL.Far (centre utmost)
variable [M : Far]

/-- A slot is cut into strips. Here e counts on whole squares of strips, as no weight lies where no tile is. -/
def strips : ℕ := if isTotal then 1 else 4
def stripLength : ℕ := positions / strips
/-- The term is now a sum over layers, heads, rows and the keys that they see, of onHead x onStrip x onKeyStrip x onKey x
(coarse x c + fine x s + onTops x (digits of the reference) + onRow), and onLater for the later keys of a row's block.
Strips count (card, slot, strip), and the other weights go by the position in a strip; coarse may first have a rung. -/
structure OnPairs where
  (onHead : (layer head : Ix) → Ex) (onStrip onKeyStrip : Arr) (onKey coarse fine onRow onLater : Leaf) (onTops : List Leaf)

/-- A sum-check over (tile, key), and one over the squares (band, block). Returns eq on keys and what the second leaves. -/
def toSquares (x : Tiling) (regions : List Region) (e : OnEnds) : O (Arr × Reduced) := do
  let onPlace := arr tile < perPage, key < g; e.onPlace (g * tile + key)
  hint "e by place" (x, regions, e)
  let [r] := (← move [{ Summand.dense onPlace with byCard := false }]).left | throw "e"
  let n := bands ^ 2
  let square ← given "map" [x.tiles.length, n + 1] (.pick (x.tiles.map (·.elim n fun (a, b) => bands * a + b)).toArray)
  let w ← define "on squares" <|
    arr q < n; sum page < x.pages, tile < perPage; square [perPage * page + tile, q] * r.coef * e.onPage page * r.eq 0 tile
  hint "e by square" (r.weights[1]!, regions, e)
  let [s] := (← move [{ Summand.dense w with byCard := false }]).left | throw "e"
  pure (r.weights[1]!, s)
/-- Push i weighs d_i + lift_i by t_i (KL.Far.distance), and class 1 is that of later keys. -/
def onPairs (e : OnEnds) (onKey : Arr) (s : Reduced) : P OnPairs := do
  let K := M.setting; let within := stripLength / g
  require (bands = 2 ^ log2 bands ∧ bands = M.cards * M.slots * strips * within) "strips"
  let t ← define "t" (arr push < K.pushes, which < 2, m < g; sum h < 2; e.t [m, push, which, h] * e.onHalf h)
  let onHead (layer head : Ix) :=
    sum seat < seats, card < M.cards; same head (M.cards * seat + card) * s.coef * e.onUnit card (layers * seat + layer)
  let (block, band) := s.points[0]!.splitAt (log2 bands)
  let inStrip (name : String) (r : List Coin) (w : Ix → Ex) : P Leaf := do
    let low ← eqArray (r.take (log2 within)) within
    define name (arr i < stripLength; sum b < within, m < g; same i (g * b + m) * low [b] * w m)
  let first :: second :: rungs ← (range K.pushes).mapM fun push : ℕ => inStrip "on rows" band (t [push, 0, ·]) | throw "pushes"
  let onRows (name : String) (e : Ix → Ex) := define name (arr i < stripLength; e i)
  let lowest (i : Ix) := -first [i] - 128 * second [i]
  let coarse ← if !isTotal then onRows "coarse" lowest else define "coarse" (arr rung < 65, i < stripLength; total <|
    (lowest i :: rungs.zipWith (fun a below => 16 * below [i] - a [i]) (first :: rungs)).mapIdx fun k x => same rung k * x)
  let above (l : ℕ) : ℤ := if !isTotal then 0 else if l < 64 then 16 * utmost (l + 1) else -2 ^ 12
  let onRow ← onRows "on rows" fun i => .number (K.mid + (K.push 1).lift) * second [i] + total ((first :: rungs).mapIdx fun l a =>
    .number (above l + if l = 0 then K.mid / 128 + (K.push 0).lift else centre l + 1) * a [i])
  let upper ← dense [g, g] (indicator (g * g) fun i => i / g < i % g)
  let masked ← define "masked" (arr m < g; sum j < g; upper [m, j] * onKey [j] * (.number K.apart * t [0, 0, m] + t [0, 1, m]))
  let onBand ← eqArray band bands; let onBlock ← eqArray block bands
  pure { onHead, coarse, onRow, fine := second, onKey := ← inStrip "on keys" block (onKey [·])
         onStrip := ← eqArray (band.drop (log2 within)) (bands / within)
         onKeyStrip := ← eqArray (block.drop (log2 within)) (bands / within)
         onTops := ← if isTotal then pure rungs.tail else do pure [← onRows "on tops" (2048 * first [·])]
         onLater := ← define "on later keys" (arr ; sum b < bands, m < g; onBand [b] * onBlock [b] * masked [m]) }
/-- **The link**, first part. -/
def link (x : Tiling) (regions : List Region) (e : OnEnds) : O OnPairs := do
  let (onKey, s) ← toSquares x regions e; onPairs e onKey s
end Readable.Chain
