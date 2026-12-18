-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How the index of a tensor in tiles parts into card, place and word. -/
import Direct.TensorSums
import Direct.TilesMeaning
import Protocol.Hiding.Tiles
namespace Readable
open Direct
abbrev Axis.bare (a : Axis) : Axis := { a with masks := [] }
/-- The index on these axes, each filled up to a power of two. -/
def bitIndex : Axes → (Axis → ℕ) → ℕ
  | [], _ => 0
  | a :: A, η => 2 ^ bitsOfAxes A * η a.bare + bitIndex A η
/-- The indices that spell n. -/
def speltBy : Axes → ℕ → Axis → ℕ
  | [], _ => 0
  | a :: A, n => Function.update (speltBy A (n % volume A)) a (n / volume A)
namespace Tiled
variable (s : Tiled) (cards : ℕ) (η : Axis → ℕ)
def rows : Axes := ((s.axes.take s.line).drop s.byCard.toNat).filter (·.size > 1)
def fit : ℕ := 512 / volume s.inWord.tail
def card : ℕ := if s.byCard then η s.axes.head!.bare else s.shared.elim 0 fun q => η q.1 / q.2.size
def word : ℕ := bitIndex s.inWord η % 512
/-- With indices on the parts of axes that are cut. -/
def wide (v : Axis) : ℕ := if v ∈ bare s.axes then η v else if v ∈ bare s.above then η s.inWord.head!.bare / s.fit
  else s.shared.elim (η v) fun q => if v = q.2 then η q.1 % q.2.size else η v
def place : ℕ := bitIndex s.places.reverse (s.wide η)
structure Fine : Prop where
  columns : ∃ others, s.long = others ++ s.inWord ∧ (s.above = others ∧ bitsOfAxes s.inWord ≤ 9 ∨ ∃ a low, s.inWord = a :: low ∧
    low.all (·.full) ∧ volume low ≤ 512 ∧ s.fit < a.size ∧ s.above = others ++ [a.high s.fit])
  shared : ∀ q ∈ s.shared, s.byCard = false ∧ q.1 ∈ s.rows ∧ q.1.full ∧ cards ∣ q.1.size ∧ q.2 = { name := q.1.name ++ "~", size := q.1.size / cards }
  places : s.places.Perm (((s.rows.map fun a => (s.shared.toList.lookup a).getD a) ++ s.above).filter (·.size > 1))
end Tiled
namespace Tree
variable [Setting] (T : Tree) (u : Values)
abbrev tiles : Tiles := (0, T.first, T.rows, T.areas)
def pieces (part : ℕ) : List (Tiled × ℕ) := T.tensors.filter (·.1.part = part)
/-- The entry of a tensor at these indices, given the rows u. -/
noncomputable def entry (part : ℕ) (η : Axis → ℕ) : Direct.F :=
  ((T.pieces part).map fun q => (q.1.scale : Direct.F) * T.tiles.tile u q.2 (q.1.card η) (q.1.place η) (q.1.word η)).sum
/-- **The tensors**, on (part, index). -/
noncomputable def tensor : Values := fun l => T.entry u l[0]! (speltBy (bare (T.pieces l[0]!).head!.1.axes) l[1]!)
structure Fine : Prop where
  fits : T.tiles.Fits
  each : ∀ q ∈ T.tensors, q.1.Fine Setting.parameters.cards ∧ ∃ y ∈ T.areas, (q.1.bits, q.2) ∈ y.tensors
  same : ∀ q ∈ T.tensors, ∀ p ∈ T.tensors, q.1.part = p.1.part → q.1 = { p.1 with scale := q.1.scale }
  on : ∀ x ∈ T.areas, x.tensors = (T.on x).map (.map (·.bits) id)
end Tree
end Readable
