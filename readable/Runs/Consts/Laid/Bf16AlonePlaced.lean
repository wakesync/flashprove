-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Coded
import Consts.Laid.Bf16Alone
/- The layout at each key of these sets. -/
open KL KL.Klv KL.Bridge Readable Model Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Alone
theorem cut : let _ := floatAt Floats.alone 956301312; guardFits ∧ volume channels = Floats.alone.width ∧ 0 < Floats.alone.width := ⟨by kern, by kern, by kern⟩
theorem laid_fits : let _ := floatAt Floats.alone 956301312; Bfloat.fits (Bf16.words Floats.alone) [] Bfloat.oracles := float_fits (M := floatAt Floats.alone 956301312) (fitting (by kern) (by kern) (by kern) (by kern) (by kern))
theorem coded : let _ : Bfloat := { floatAt Floats.alone 956301312 with symbols := 4294967296 }; Coded Bfloat.stackFrame ∧ Coded guardFrame := ⟨by kern, by kern⟩
variable {x : Inputs} {passes K X L N H} {A : Asides} (h : key x passes = .ok K) (e : x.texts = .ok X) (lay : L ∈ X.layout) (door : A.batch.door.lets True) (row : x.rowLength = 956301312) (s : Stock x.terms 262144 6144)
include h e lay door row s
theorem placed {k} (U : x.lineup = .exact Floats.alone 64 16 k) : let T := K.papers N H A; (∀ W ∈ x.lineup.whole (unshared T ⟨L, x.lineup⟩) T.terms.toManner, W.ok) → WellLaid T ⟨L, x.lineup⟩ :=
  placed_exact h e lay door s (row ▸ cut) small (row ▸ laid_fits) tests U
omit lay door in
theorem frames_sized (n : x.symbols = 4294967296) {k} (U : x.lineup = .exact Floats.alone 64 16 k) : ∀ g, (K.side g).Sized ∧ (K.side g).Rare := sized_float h e n s.1.2.2.2 s.2.2.1 (.inl U) (row ▸ coded)
end Alone
