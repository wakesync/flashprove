-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Coded
import Consts.Laid.Bf16
/- The layout at each key of these sets. -/
open KL KL.Klv KL.Bridge Readable Model Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Floats
theorem cut : let _ := floatAt frame 956301312; guardFits ∧ volume channels = frame.width ∧ 0 < frame.width := ⟨by kern, by kern, by kern⟩
theorem laid_fits : let _ := floatAt frame 956301312; Bfloat.fits (Bf16.words frame) [] Bfloat.oracles := float_fits (M := floatAt frame 956301312) (fitting (by kern) (by kern) (by kern) (by kern) (by kern))
theorem coded : let _ : Bfloat := { floatAt frame 956301312 with symbols := 4294967296 }; Coded Bfloat.stackFrame ∧ Coded guardFrame := ⟨by kern, by kern⟩
variable {x : Inputs} {passes K X L N H} {A : Asides} (h : key x passes = .ok K) (e : x.texts = .ok X) (lay : L ∈ X.layout) (door : A.batch.door.lets True) (row : x.rowLength = 956301312) (s : Stock x.terms 262144 6144)
include h e lay door row s
theorem placed {k} (U : x.lineup = .exact frame 64 16 k) : let T := K.papers N H A; (∀ W ∈ x.lineup.whole (unshared T ⟨L, x.lineup⟩) T.terms.toManner, W.ok) → WellLaid T ⟨L, x.lineup⟩ :=
  placed_exact h e lay door s (row ▸ cut) small (row ▸ laid_fits) tests U
theorem placed_long {k P} (U : x.lineup = .far frame 64 16 k P) (plain : x.terms.clamps = false ∧ x.terms.prompted = none) : let T := K.papers N H A; let L : Setup := ⟨L, x.lineup⟩
    (∀ W ∈ x.lineup.distant (unshared T L) T.terms.toManner, W.ok) → WellLaid T L ∧ ∃ w : (T.guarded (pairMeaning T L)).model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) :=
  placed_far h e lay door s (row ▸ cut) small (row ▸ laid_fits) tests U plain
omit lay door in
theorem frames_sized (n : x.symbols = 4294967296) {k} (U : x.lineup = .exact frame 64 16 k ∨ ∃ P, x.lineup = .far frame 64 16 k P) : ∀ g, (K.side g).Sized ∧ (K.side g).Rare := sized_float h e n s.1.2.2.2 s.2.2.1 U (row ▸ coded)
end Floats
