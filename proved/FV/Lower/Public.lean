-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The public tables that are the same in all of a plan's batches. -/
import FV.Lower.Known
import FV.Lower.Picks
import KL.Klv
namespace FV.Low.Public
open KL (volume flat)
open KL.Klv (Papers Datum)

/-- A table with one 1 in its last index, written out unless it is huge. -/
def spelled (shape : List ℕ) (places : Array ℕ) : Option Leaf :=
  if volume shape ≤ 2 ^ 20 then some <| .ints shape <| (Array.range (volume shape)).map fun i =>
    let l := KL.Run.unflat shape i; if l.getLastD 0 = places.getD (flat shape.dropLast l) 0 then 1 else 0
  else none

/-- A run's job costs about as much as 128 entries. -/
def leaf : List ℕ → Datum → Option Leaf
  | shape, .dense entries => some (.ints shape entries)
  | [last, top], .pick places =>
    if min (128 * (Picks.runs last places).length) (2 ^ 20) < volume [last, top] then some (.picks last top places) else spelled [last, top] places
  | shape, .pick places => spelled shape places
  | _, .digit .. => none

/-- Leaf i comes from the papers' data under any layout. -/
def Lasts (T : Papers) (i : ℕ) : Prop := T.lists.lookup i = none ∧ i ∈ T.part.book.base ∧ T.index.made.lookup i = none ∧
  i ∉ [KL.dom, KL.givenZ, KL.givenAns, KL.guardZ, KL.guardAns]
instance (T i) : Decidable (Lasts T i) := by unfold Lasts; infer_instance

def leafOf (T : Papers) (i : ℕ) : Option Leaf := if Lasts T i then (T.data.lookup i).bind (leaf ((T.part.data.lookup i).getD [])) else none
def added (T : Papers) (k : Known) : Known := T.data.foldr (fun q k => match leafOf T q.1 with | some leaf => k.set q.1 leaf | none => k) k
end FV.Low.Public
