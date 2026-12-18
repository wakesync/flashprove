-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinCells.lean: positions in distinct cells. -/
import KL.Draws
import KL.PrimeCells
set_option linter.unusedSectionVars false
namespace KL.Bin
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {counts : List ℕ} {n t cell count : ℕ}
theorem cells_from (x : ℕ → ℕ) : ∀ left q entry, (∀ i, q ≤ i → entry i = cellList n cell x q i) → cellsFrom n cell x left q entry = (List.range' q left).map (cellPlace n cell x)
  | 0, _, _, _ => rfl
  | left + 1, q, entry, h => by
    simp only [cellsFrom, List.range'_succ, List.map_cons, cellPlace, cellList, comp_apply, Equiv.swap_apply_left, h _ (Nat.le_add_right _ _)]
    refine congrArg _ (cells_from x left _ _ fun i hi => ?_)
    simp only [cellList, comp_apply]
    split_ifs with e
    · rw [e, Equiv.swap_apply_right, h q le_rfl]
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) e, h i (by omega)]
theorem all_places (x : ℕ → ℕ) (P : ℕ → Prop) : (∀ a ∈ cellPlaces n cell t x, P a) ↔ ∀ q < t, P (cellPlace n cell x q) := by
  simp [cellPlaces, cells_from x t 0 id fun _ _ => rfl]
theorem cellPlace_lt (fit : (Made.cells n t cell).fits count) (x : ℕ → ℕ) {q : ℕ} (hq : q < t) : cellPlace n cell x q < n := by
  obtain ⟨-, c0, dvd, room, -⟩ := of_decide_eq_true fit
  exact (all_places x (· < n)).1 (cellPlaces_lt c0 dvd ((Nat.le_div_iff_mul_le c0).2 room) x) q hq
/-- All positions miss a set of over e places. -/
theorem cells_catch (l e : ℕ) (fit : (Made.cells n t cell).fits (counts.getD l 0)) (_few : counts.sum ≤ 2 ^ 60) (B : Finset ℕ) (inside : B ⊆ range n) (many : e < #B) :
    Pr counts (fun raw => ∀ q < t, cellPlace n cell (raw l) q ∉ B) ≤ up (errSpots n e t) := by
  obtain ⟨-, c0, dvd, room, enough, top⟩ := of_decide_eq_true fit
  refine (Pr_mono fun raw miss => ?_).trans (cells_law l enough c0 dvd ((Nat.le_div_iff_mul_le c0).2 room) top (range n \ B) (c := n - e - 1)
    (by rw [card_sdiff_of_subset inside, card_range]; omega))
  exact (all_places _ (· ∈ range n \ B)).2 fun q hq => mem_sdiff.2 ⟨mem_range.2 (cellPlace_lt fit _ hq), miss q hq⟩
end KL.Bin
