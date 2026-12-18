-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Coded
import Consts.Laid.HiddenBf16
/- The layout at each key of these sets. -/
open KL KL.Klv KL.Bridge Readable Model Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blend
theorem cut : let _ := floatAt frame 1342177280; guardFits ∧ volume channels = frame.width ∧ 0 < frame.width := ⟨by kern, by kern, by kern⟩
theorem laid_fits : let _ : Mixed := { floatAt frame 1342177280 with sizes }; let m := volume Mixed.tenants.rows
    Bfloat.fits (sizes.plan frame).shapes [("all/tenants", [m])] Mixed.oracles ∧ m = Bf16.Mix.Sizes.bits frame ∧ frame.mix = [] ∧ frame.bound = false := ⟨float_fits (M := floatAt frame 1342177280) (fitting (by kern) (by kern) (by kern) (by kern) (by kern)), by kern, rfl, rfl⟩
theorem coded : let _ : Mixed := { floatAt frame 1342177280 with symbols := 4294967296, sizes }; Coded (Bfloat.stackFrame Mixed.oracles) ∧ Coded guardFrame := ⟨by kern, by kern⟩
variable {x : Inputs} {passes K X L N H} {A : Asides} (h : key x passes = .ok K) (e : x.texts = .ok X) (lay : L ∈ X.layout) (door : A.batch.door.lets True) (row : x.rowLength = 1342177280) (s : Stock x.terms 262144 5120)
include h e lay door row s
theorem placed {k} (U : x.lineup = .hybrid frame sizes 64 16 k) (tidy : sizes.tidy frame) : let T := K.papers N H A; let L : Setup := ⟨L, x.lineup⟩
    x.lineup.suits (unshared T L) → (∀ Y ∈ x.lineup.blend (unshared T L) T.terms.toManner, Y.toWhole.ok) → WellLaid T L :=
  placed_hybrid h e lay door s (row ▸ cut) small U (row ▸ laid_fits) tests tidy
omit lay door in
theorem frames_sized (n : x.symbols = 4294967296) {k} (U : x.lineup = .hybrid frame sizes 64 16 k) : ∀ g, (K.side g).Sized ∧ (K.side g).Rare := sized_hybrid h e n s.1.2.2.2 s.2.2.1 U (row ▸ coded)
end Blend
