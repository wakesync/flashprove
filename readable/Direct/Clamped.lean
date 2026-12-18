-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tables whose clamps are counted, and the others. -/
import Direct.Ledger
import Direct.Tally
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model
variable [Setting] [M : Model]
abbrev Noted := List (ℕ × List Tensor.V)
/-- A table by token, and the planes that its clamp notes. -/
structure Clamped (t : Grid.V) (axes : Axes) (base : ℕ) (count : Spec.Cell → Spec.Ex) (c : Noted) : Prop where
  good : t.Good
  laid : ∃ fields : List (String × ℕ), (fields.map (·.2)).sum = t.table.width ∧ t.card = card ∧ t.j1 = [] ∧
    t.along = tokens.tail ∧
    (t.slots, t.j2) = slotsAmong axes.dropLast fields 1 ∧ t.lanes = [axes.getLast!]
  marks : if base = 1 then c = [] else ∃ planes, c = [(t.table.id, planes)] ∧ planes.length + 1 = base ∧
    (∀ v, v ∈ (added.V planes).axes ↔ v ∈ Grid.axes.V t) ∧ ∀ x D cell, Sits x D t cell →
      Is x D (added.V planes) ((count cell).val x.W)
def siteKey (k : ℕ) : String := if k = 0 then "stream/rest" else if k = 1 then "keys" else "inner"
def siteGroups (k : ℕ) : List Axes := if k = 1 then [heads, [pair], coordinate] else [channels]
def siteWidth (i k : ℕ) : ℕ := let S := M.settings; let L := S.block i; let B : Batch := ⟨1, 1, 1, false⟩
  if k = 0 then ((S.outer i).rest B i (S.code.bits + 3) "").width else if k = 1 then (Ten.keyTable S L B i).width else
    (Ten.innerTable L B i).width
def siteCount (i k : ℕ) (t : Spec.Cell) : Spec.Ex :=
  let S := M.settings; let L := S.block i; let N := S.outer i; let n := L.code.bits + 3 - L.inner.less
  if k = 0 then N.counting t N.shift (N.shift + N.top) else if k = 1 then Ints.counted t
    (L.k.shift + L.v.shift + L.v.bits) L.v.top L.v.excess
  else L.inner.counting t (L.inner.shift + (n - L.inner.top)) (L.inner.shift + n)
/-- The stream's rest (0), the keys (1) or the inner table (2) of layer i. -/
structure Site (B : Batch) [Seats B] (l : Log) (i k : ℕ) (t : Grid.V) (c : Noted) : Prop where
  named : .table t ⟨.cell, i, siteKey k⟩ (Seats.groups B ++ siteGroups k) ∈ l
  width : t.table.width = siteWidth i k
  clamped : Clamped t (siteGroups k).flatten (Ten.site M.settings i k).base (siteCount i k) c
def Idle (l : Log) (t : Grid.V) : Prop := ∃ n g, .table t n g ∈ l ∧ n.key ∉ ["stream/rest", "keys", "inner"]
variable {l l' : Log} {t : Grid.V}
theorem Site.mono {B} [Seats B] {i k c} (h : Site B l i k t c) (s : l ⊆ l') : Site B l' i k t c := ⟨s h.1, h.2, h.3⟩
omit [Setting] M in
theorem Idle.mono (h : Idle l t) (s : l ⊆ l') : Idle l' t := let ⟨n, g, a, b⟩ := h; ⟨n, g, s a, b⟩
end Readable.Direct
