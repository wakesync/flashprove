-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/BadCells.lean: different cells have different inputs.
-/
import HashCoreProof.FS.Inputs
noncomputable section
open scoped Classical ENNReal
namespace HashCore.Game

theorem coin_inj {h : Dig} {i j : ℕ} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (e : coinInput h i = coinInput h j) : i = j := by
  have := hInput_inj (by simp [Dig.length_bytes, length_le]) e
  exact le_inj (k := 8) (by omega) (by omega) (List.append_inj this rfl).2

theorem place_inj {h : Dig} {i j : ℕ} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (e : placeInput h i = placeInput h j) : i = j := by
  have := hInput_inj (by simp [Dig.length_bytes, length_le]) e
  exact le_inj (k := 8) (by omega) (by omega) (List.append_inj this rfl).2

theorem bits_inj {h : Dig} {t t' i j : ℕ} (ht : t < 2 ^ 32) (ht' : t' < 2 ^ 32) (hi : i < 2 ^ 64)
    (hj : j < 2 ^ 64) (e : bitsInput h t i = bitsInput h t' j) : t = t' ∧ i = j := by
  have := hInput_inj (by simp [Dig.length_bytes, length_le]) e
  simp only [List.append_assoc] at this
  have q := (List.append_inj this rfl).2
  have r := List.append_inj q (by simp [length_le])
  exact ⟨le_inj (k := 4) (by omega) (by omega) r.1, le_inj (k := 8) (by omega) (by omega) r.2⟩

end HashCore.Game
