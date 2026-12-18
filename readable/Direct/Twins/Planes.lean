-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.Matrix
import Direct.Twins.Table
import Direct.Twins.Stack
import Protocol.Planes
noncomputable section
namespace Readable.Direct
instance : Plain Readable.Gather := {}
instance : Plain Readable.Indexed := {}
@[den] theorem den_drawn [Setting] {ω : World} {A : Matrix} {name kind shape bound} : den ω (A.drawn name kind shape bound) (V.fixedArray shape
    (· = (KL.Made.matrix kind (tops shape) bound).val Setting.ground.gen (Setting.string (matrices.idxOf A)))) := by
  intro ω' _ s st a s' k last result m run go
  ran [Matrix.drawn, computed] at run; obtain ⟨plain, given, rfl, rfl⟩ := run
  refine .drawn ⟨m.parameters ▸ ⟨plain, given⟩, rfl⟩ fun y => Plays.of (go _ (ω'.le_and ..) _ _ (den_shown (computed_itself _))
    (Means.shows (by exact { m with early := by simp }) (by simp)))
twin_page Protocol.Planes
variable [Setting]
/-- Entry i of a tensor's padded rows on a card, read off a stack's rows on (column, row). -/
def _root_.Readable.Kept.V.read (k : Kept.V) (run : ℕ) (rows : Values) (t : Placement) (card i : ℕ) : F :=
  let n := k.parts[t.part]!.2; let row := ((k.parts.map (·.1)).take t.part).sum + (t.first + i) / n
  rows [run * card + (t.first + i) % n, k.first + Setting.parameters.cards * (row % k.rows) + row / k.rows]
/-- Tensor n on (card, row, column), read off the rows. -/
def _root_.Readable.Kept.V.tensor (k : Kept.V) (run : ℕ) (rows : Values) (n : ℕ) : Values := fun l =>
  k.read run rows k.tensors[n]! l[0]! (k.tensors[n]!.pitch * l[1]! + l[2]!)
end Readable.Direct
