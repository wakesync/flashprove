-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Coded
import Sets.Fastest.Laid
/- The layout at each key of these sets. -/
open KL KL.Klv KL.Bridge Readable Model Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem laid_fits : let _ := tenAt Z 268435456; modelFits ∧ guardFits ∧ evenlyCut := ⟨model_fits (M := tenAt Z 268435456) (fitting (by kern) (by kern) (by kern) (by kern) (by kern)) (by kern), by kern, by kern⟩
theorem stocked (rows) : ∀ p ∈ [none, some 96], Stock (terms rows p) Z.dims.tokens Z.dims.width := by
  rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, show _ ≤ 5120 by simp [terms]⟩
theorem coded : let _ : Readable.Model := { tenAt Z 268435456 with symbols := 4294967296 }; Coded modelFrame ∧ Coded guardFrame := ⟨by kern, by kern⟩
variable {x : Inputs} {passes K X L N H} {A : Asides} (h : Readable.key x passes = .ok K) (e : x.texts = .ok X) (lay : L ∈ X.layout) (door : A.batch.door.lets True) (row : x.rowLength = 268435456) (s : Stock x.terms Z.dims.tokens Z.dims.width)
include h e lay door row s
theorem placed (ok : Z.ok ∧ Z.full) (U : x.lineup = .ten Z) : WellLaid (K.papers N H A) ⟨L, x.lineup⟩ := placed_ten h e lay door (row ▸ laid_fits) s tests ok U
theorem placed_long {l P k} (ok : Z.ok ∧ Z.full) (U : x.lineup = .every ⟨Z, l⟩ P k) (far : Every.full Z) : WellLaid (K.papers N H A) ⟨L, x.lineup⟩ := placed_every h e lay door (row ▸ laid_fits) s tests ok U far
omit lay door in
theorem frames_sized (n : x.symbols = 4294967296) (U : x.lineup = .ten Z ∨ ∃ l P k, x.lineup = .every ⟨Z, l⟩ P k) : ∀ g, (K.side g).Sized ∧ (K.side g).Rare := sized_ten h e n s.1.2.2.2 U (row ▸ coded)
end Fastest
