-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A batch of long requests finds the tensors where the commit proof has them. -/
import Direct.LongFit
import Direct.LaidLong
namespace Readable.Direct
open KL Model Long List
variable [M : Model] {P : Every.Plan}
variable (h : P.layers.size = M.settings.layers.size)
theorem outline_wide : @instOutline (longModel P) = { instOutline with spanAxes := cardSpans } := by
  unfold instOutline; simp only [Model.settings, Array.size_mapIdx]; rfl
theorem oracles_wide : @modelOracles (longModel P) = filedOracles := by
  have e {α} {f g : Layer × ℕ → List α} (k : ∀ (x : Every.Widths) L i, f (x.block L, i) = g (L, i)) :
      (widened M.settings P).layers.toList.zipIdx.flatMap f = M.settings.layers.toList.zipIdx.flatMap g :=
    congrArg flatten (ext_getElem (by simp) (by simp [k]))
  simp only [filedOracles, modelOracles, Model.oracleOf, layers, Model.settings, Array.size_mapIdx]
  rw [e]; exacts [rfl, fun _ _ _ => rfl]
include h in
theorem names_wide : @weightNames (longModel P) = weightNames := by
  simp only [weightNames, Ten.ranges, Model.settings, Array.size_mapIdx, block_widened h]; rfl
theorem guard_wide : @guardLayout (@instOutline (longModel P)) = guardLayout ∧ @guardLaid (@instOutline (longModel P)) = guardLaid ∧
    @guardFits (@instOutline (longModel P)) = guardFits ∧ @guardFrame (@instOutline (longModel P)) = guardFrame := by
  rw [outline_wide]; exact ⟨rfl, rfl, rfl, rfl⟩
variable (fit : modelFits)
include fit
theorem layout_wide : @modelLayout (longModel P) = modelLayout := by
  unfold modelLayout; rw [oracles_wide]; exact layout_long longer fit
theorem frame_wide : @modelFrame (longModel P) = modelFrame := by unfold modelFrame; rw [layout_wide fit]; rfl
include h
theorem spots_wide : @modelSpots (longModel P) = modelSpots := by
  unfold modelSpots; rw [layout_wide fit, names_wide h, show @filedOracles (longModel P) = _ from oracles_wide]
theorem laid_wide : @laidOut (longModel P) = laidOut := by unfold laidOut modelLaid; rw [spots_wide h fit, guard_wide.2.1]; rfl
theorem fits_wide : @modelFits (longModel P) := by
  have := fits_long longer fit; unfold modelFits at this ⊢
  rw [spots_long _ fit, frame_long _ fit] at this
  rwa [spots_wide h fit, frame_wide fit, names_wide h, show @filedOracles (longModel P) = _ from oracles_wide, oracles_wide]
end Readable.Direct
