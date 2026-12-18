-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf1616K128K.Inputs
import Sets.Bf1616K128K.Texts
import Consts.RoomedLong
import Chain.Key
open KL Readable Consts Chain Direct
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Bf1616K128K
@[reducible] def shape (i : Fin count) : Far := (inputs i).chained Floats.frame 4096 (setting i)
theorem counts (i : Fin count) : let _ := shape i; (inputs i).Counts (Z i) (Roll.byRequest far) 256 ∧
    far = ⟨Floats.frame, setting i, 64, 16, 4096, 8, slots i / 1, (terms i).rows / 32, (terms i).toManner, false⟩ ∧
    (Dsl.atKey parameters (key i)).fields.lookup "commitment" = (Dsl.atKey parameters (key 0)).fields.lookup "commitment" := by
  fin_cases i <;> exact ⟨by kern, by kern, by kern⟩
theorem lengthy (i : Fin count) : @Lengthy (shape i) := by
  have s : @Dy.Short (shape i).toBfloat := by fin_cases i <;> exact @Dy.Short.mk (_) (by kern) (by unfold Bf16.Frame.ok; kern) rfl (by kern) (by kern)
  fin_cases i <;> exact @Lengthy.mk (_) s (by kern) rfl (by kern) (by kern) (@Dy.Slotted.mk (_) s (by kern) (by kern) (by kern))
theorem long (i : Fin count) : @Inputs.Long (shape i) (inputs i) 64 16 := by
  have f (x : Inputs) (Z n P) (h : let _ := floatAt Z x.rowLength; Bfloat.fits (Bf16.words Z) [] Bfloat.oracles) :
      let _ := x.chained Z n P; Bfloat.fits Bfloat.kinds [] Bfloat.oracles := h
  have row : (inputs i).rowLength = 956301312 := by fin_cases i <;> rfl
  refine ⟨⟨?_, rfl⟩, decide_eq_true ⟨⟨f _ _ _ _ (row ▸ Floats.laid_fits), ?_⟩, ?_⟩, lengthy i, ?_, by fin_cases i <;> first | exact .inl rfl | exact .inr rfl⟩ <;> clear f row <;> fin_cases i <;> kern
end Sets.Bf1616K128K
