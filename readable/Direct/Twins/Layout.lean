-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. Layouts without tiles are their own twins. -/
import Direct.Twins.Link
import Direct.RelationTwin
import Protocol.Layout
noncomputable section
namespace Readable
open Direct
twin Kept.take
variable [Setting] {ω : World}
def Kept.plain (k : Kept) : Kept.V := ⟨k.stack, k.first, k.rows, k.parts, k.tensors, none⟩
theorem Kept.den_plain {k : Kept} (h : k.tiling = none) : den ω k k.plain := by
  obtain ⟨_, _, _, _, _, _⟩ := k; cases h; unfold plain; twin
def guardLayout.V [Outline] := guardLayout.plain
def guardRows.V [Outline] := (guardRows.1, guardRows.2.plain)
def modelLayout.V [Model] := modelLayout.map Kept.plain
@[den] theorem guardLayout.den [Outline] : den ω guardLayout guardLayout.V := Kept.den_plain rfl
@[den] theorem guardRows.den [Outline] : den ω guardRows guardRows.V := ⟨by unfold V; twin, Kept.den_plain rfl⟩
@[den] theorem modelLayout.den [Model] : den ω modelLayout modelLayout.V := List.forall₂_map_right_iff.2 <| List.forall₂_same.2 fun k m => Kept.den_plain <| by
  simp only [modelLayout, layOracles, List.mem_map] at m; obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := m; rfl
end Readable
