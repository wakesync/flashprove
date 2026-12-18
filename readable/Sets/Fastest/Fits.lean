-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Placed
import Direct.Tested
open KL Readable Consts
def Fastest.places (guard : Bool) : ℕ × ℕ × ℕ := bif guard then (1044480, 46, 46) else (1044480, 55, 55)
theorem Consts.fits_of {x : Inputs} {S} (fit : let _ := tenAt S x.rowLength; modelFits ∧ guardFits ∧ Model.evenlyCut) (s : Stock x.terms S.dims.tokens S.dims.width) (v : 0 < x.terms.vocabulary)
    (U : x.lineup = .ten S ∨ ∃ l P k, x.lineup = .every ⟨S, l⟩ P k) : x.fits := by
  have f := ten_fits fit s
  unfold Inputs.fits Inputs.model; rcases U with U | ⟨_, _, _, U⟩ <;> rw [U] <;> exact decide_eq_true ⟨⟨(f ..).1, (f ..).2.1⟩, (f ..).2.2, s.2.2.1, v⟩
theorem Fastest.fits_at {x : Inputs} (row : x.rowLength = 268435456) {rows p} (m : p ∈ [none, some 96]) (q : x.terms = terms rows p) (U : x.lineup = .ten Z ∨ ∃ l P k, x.lineup = .every ⟨Z, l⟩ P k) : x.fits :=
  fits_of (row ▸ laid_fits) (q ▸ stocked rows p m) (q ▸ Nat.succ_pos _) U
