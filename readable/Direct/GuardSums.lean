-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers that the safeguards' format reads, on the axes of the text. -/
import Direct.FormatSums
import Direct.Cell
namespace Readable.Direct.Once
open Finset Function
local notation "F" => ZMod Readable.prime
variable {c rows place word token limb : Axis} {first row : ℕ} {η : Place}

/-- The number of five words from n on. -/
def figure (u : ℕ → F) (n : ℕ) : F := ∑ i ∈ range 5, 65536 ^ i * u (n + i)
variable (five : limb.size = 5) (some : 0 < token.size) (r : InRange η)
include five some r
theorem entry_at (f : ℕ → ℕ) : ((List.range' first (5 * token.size)).map f).getD (index [token, limb] η) 0 = f (first + (5 * η token + η limb)) := by
  have := r token some; have := r limb (by omega)
  rw [List.getD_eq_getElem _ _ (by simp [index, five]; omega)]; simp [index, five]
theorem pick_short (p : 0 < word.size) : let entries := List.range' first (5 * token.size)
    (if index [place] η = (entries.map (· / word.size)).getD (index [token, limb] η) 0 then 1 else 0) * (if index [word] η = (entries.map (· % word.size)).getD (index [token, limb] η) 0 then 1 else 0) =
      if index [place, word] η = entries.getD (index [token, limb] η) 0 then (1 : F) else 0 := by
  have e := entry_at (first := first) five some r id; rw [List.map_id] at e
  simp only [entry_at five some r, e, id, ite_zero_mul_ite_zero, mul_one, index_one, show index [place, word] η = word.size * η place + η word by simp [index]]
  exact if_congr ⟨fun h => by rw [h.1, h.2, Nat.div_add_mod], fun h => by rw [← h]; exact (cut_up (r _ p)).imp .symm .symm⟩ rfl rfl
theorem figure_val (n : [limb, place, word, c, rows, token].Nodup) (lt : row < rows.size) (room : first + 5 * token.size ≤ place.size * word.size) (u : ℕ → F) :
    sumOn (R := F) [limb, place, word] (fun ξ => (((List.range 5).map (65536 ^ ·)).getD (index [limb] ξ) 0 : ℤ) *
      (if index [place, word] ξ = (List.range' first (5 * token.size)).getD (index [token, limb] ξ) 0 then 1 else 0) *
      sumOn [rows] (fun ζ => if index [rows] ζ = row then u (index [c, rows, place, word] ζ) else 0) ξ) η =
    figure u (place.size * word.size * (rows.size * η c + row) + (first + 5 * η token)) := by
  have := r token some
  have ne : c ∉ [limb, place, word] ∧ token ∉ [limb, place, word] ∧ c ≠ rows ∧ rows ∉ [place, word] := by simp at n ⊢; tauto
  rw [sum_two (g := fun i j => if j = first + (5 * η token + i) then 65536 ^ i * u (place.size * word.size * (rows.size * η c + row) + j) else 0) (n.sublist (by simp)) r, five]
  · exact sum_congr rfl fun i m => by have := mem_range.1 m; rw [sum_ite_eq', if_pos (by simp; omega)]; simp only [add_assoc]
  intro ξ s e
  have k := entry_at (first := first) five some s id; rw [List.map_id] at k
  have l : ξ limb < 5 := five ▸ s limb (by omega)
  have x (i) : index [c, rows, place, word] (update ξ rows i) = place.size * word.size * (rows.size * η c + i) + index [place, word] ξ := by
    rw [index, index, index_update ne.2.2.2, update_self, update_of_ne ne.2.2.1, e c ne.1]; simp only [volume_cons, volume_nil]; ring
  simp [k, sumOn, x, lt, l, e token ne.2.1, -List.getD_eq_getElem?_getD, List.getD_eq_getElem]
omit five r in
/-- On one card, for all tokens. -/
theorem on_card {P : F → Prop} {f : ℕ → ℕ → F} {a} (zero : P 0) (lt : a < c.size) (ne : c ≠ token) :
    (∀ η, InRange η → P ((if η c = a then 1 else 0) * f (η c) (η token))) ↔ ∀ k < token.size, P (f a k) :=
  ⟨fun h k m => by simpa [ne] using h _ ((InRange.zero.update lt).update m), fun h η r => by split; exacts [by simpa [*] using h _ (r _ some), by simpa]⟩
end Readable.Direct.Once
