-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Long requests read the same layout. -/
import Direct.Laid
import Protocol.Long.Pieces
namespace Readable
open Model Model.Long
theorem layOracles_congr [M : Outline] {a b} (h : extents a = extents b) (stack length width) : layOracles stack length width a = layOracles stack length width b := by
  have k (a : List (String × List Shape)) : (a.map fun (name, shapes) => (name, layTensors stack 0 M.cards (length / M.cards) width (shapes.map fun x => (volume x.rows / M.cards, volume x.columns, ceilDiv x.bits 8)))) =
      (extents a).map fun o => (o.1, layTensors stack 0 M.cards (length / M.cards) width (o.2.map fun x => (x.1 / M.cards, x.2.1, ceilDiv x.2.2 8))) := by simp [extents, Function.comp_def]
  simp only [layOracles, k, h]
variable [M : Model] (G : KL.Ten.Longer) (fit : modelFits)
include fit
theorem layout_long : modelLayout (M := byTokens G) = modelLayout := (layOracles_congr (of_decide_eq_true fit).2.1.2.1 ..).symm
theorem frame_long : modelFrame (M := byTokens G) = modelFrame := congrArg (frameOf M.symbols M.rowLength) (layout_long G fit)
theorem spots_long : modelSpots (M := byTokens G) = modelSpots := by unfold modelSpots; rw [layout_long G fit]; rfl
theorem laid_long : modelLaid (M := byTokens G) = modelLaid := by unfold modelLaid; rw [spots_long G fit]; rfl
theorem fits_long : modelFits (M := byTokens G) := by
  obtain ⟨a, ⟨b, -, e⟩, c, d⟩ := of_decide_eq_true fit
  exact decide_eq_true ⟨by rwa [spots_long G fit, frame_long G fit], ⟨rfl, rfl, List.forall_mem_append.2 ⟨(List.forall_mem_append.1 e).2, (List.forall_mem_append.1 e).2⟩⟩, c, (b ▸ d :)⟩
omit fit
theorem guard_long : (let _ := byTokens G; (guardLaid, guardFits, guardLayout)) = (guardLaid, guardFits, guardLayout) := rfl
end Readable
