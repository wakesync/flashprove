-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tests on the sizes of a layout, under which it reads what the text commits. -/
import Protocol.Laid
namespace Readable
open KL List Model
/-- The sizes agree, and the tensor has room. -/
def Spot.fits (x : Spot) (cards run : ℕ) : Bool := let k := x.kept; let t := k.tensors[x.number]!; let columns := x.columns.prod
  (x.groups.flatten = x.head ++ x.lines ++ x.entries ++ x.limbs ∧ x.groups.map (KL.volume <| KL.tops ·) = x.sizes) ∧
  (0 ∉ x.rows ++ x.columns ++ x.limb ∧ x.rows.length + x.columns.length + x.limb.length < 64) ∧
  (x.rows.prod = cards * t.rows ∧ columns ≤ t.pitch) ∧
  (x.number < k.tensors.length ∧ k.fits cards run 1) ∧ (0 < x.form → x.rows.head? = cards) ∧
  (1 < x.form → t.first = 0 ∧ t.pitch = columns ∧ k.parts[t.part]!.2 = columns)
/-- Names are apart, tensors of one part follow one another, and so do the oracles, within so many rows. -/
def apart (spots : List Spot) (cards rows : ℕ) : Bool := spots.all (fun x => x.kept.first + cards * x.kept.rows ≤ rows) ∧
  spots.Pairwise fun x y => let s := x.kept.tensors[x.number]!; let t := y.kept.tensors[y.number]!
    x.name ≠ y.name ∧ (x.kept.first + cards * x.kept.rows ≤ y.kept.first ∨ y.kept.first + cards * y.kept.rows ≤ x.kept.first ∨
      (x.kept.first, x.kept.rows, x.kept.parts) = (y.kept.first, y.kept.rows, y.kept.parts) ∧
      (s.part ≠ t.part ∨ s.first + s.rows * s.pitch ≤ t.first ∨ t.first + t.rows * t.pitch ≤ s.first))
def outline (oracles : List (String × List Shape)) := oracles.map (·.2.map fun x => (x.name, volume x.rows, volume x.columns))
/-- Steps fill the longer rows without gaps, words lie in one row, and a line has room for the numbers of one probe. -/
def guardFits [M : Outline] : Bool := let k := guardLayout; let Z := M.terms
  ((guardSpots ++ rawSpots).all (·.fits 8 (2 ^ 20)) ∧ apart rawSpots 8 (8 * k.rows)) ∧ (M.cards = 8 ∧ 8 ∣ volume ownedLines) ∧
  (k.first = 0 ∧ k.parts.length = 2 ∧ k.parts[1]!.1 = 1 ∧ k.parts[1]!.2 ≤ k.parts[0]!.2) ∧
  (∀ x ∈ guardSpots, let t := k.tensors[x.number]!; t.part = 1 - x.number ∧ t.first = 0 ∧ t.pitch = x.columns.prod) ∧
  Z.anchored ∧ Z.test.more = [] ∧ 5 * (3 + Z.question + Z.prompted.getD 0) ≤ volume channels
def extents (oracles : List (String × List Shape)) :=
  oracles.map fun o => (o.1, o.2.map fun x => (volume x.rows, volume x.columns, x.bits))
def modelFits [M : Model] : Bool := let names := weightNames.map (·.1)
  (modelSpots.all (·.2.fits M.cards (M.rowLength / M.cards)) ∧
    apart (modelSpots.map (·.2)) M.cards (M.cards * modelFrame.rows.sum)) ∧
  (outline modelOracles = outline filedOracles ∧ extents modelOracles = extents filedOracles ∧
    ∀ o ∈ modelOracles ++ filedOracles, ∀ x ∈ o.2, ∀ a ∈ x.rows ++ x.columns, a.masks = []) ∧
  names.Nodup ∧ names ~ (outline modelOracles).flatten.map (·.1)
end Readable
