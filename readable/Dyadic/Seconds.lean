-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Second entries. -/
import Dyadic.Entry
namespace KL.Bf16.Entry
open Spec
variable {E : Entry} {b b' z : ℕ → ℤ} {S : ℚ}
theorem second_mem (m : E ∈ entries) : E.second ∈ entries ++ entries.map (·.second) := List.mem_append_right _ (List.mem_map_of_mem m)
theorem second_grid (m : E ∈ entries) (g : Grid E.point S) : Grid E.second.point (E.phi b S) := .sub ((g.sub (boundary_grid
  (List.mem_append_left _ m))).mul (((Grid.two E.first).mul (.int _)).mul (.int _))) (.mono (.int _) (Nat.zero_le _))
/-- **A second entry makes the first strict.** -/
theorem strict_of_second (m : E ∈ entries) (l : E.Laid b) (g : Grid E.point S) (k : E.second.Laid z)
    (near : |E.second.phi z (E.phi b S) - 1 / 2| ≤ 32) (short : E.short.val b = spell z 0 2) : E.Strict b S := by
  have p := Loose.fraction rfl (entries_ok _ m).2 ⟨k, (second_grid m g).sub (boundary_grid (second_mem m)), near⟩
  have := k.cell.1.spell 0 2 (Nat.le_succ 2)
  exact ⟨⟨l, g.sub (boundary_grid (List.mem_append_left _ m)), abs_le.2 ⟨by linarith [p.1], by linarith [p.2]⟩⟩, p, by omega⟩
theorem Strict.exists_second (m : E ∈ entries) (h : E.Strict b S) : ∃ z, E.second.Strict z (E.phi b S) ∧ E.short.val b = spell z 0 2 := by
  obtain ⟨z, a, -, v⟩ := (E.second.fraction_named rfl h.phi (E.short.val b)).strict (entries_fine E m).2 h.grids.2.2 0
  exact ⟨z, v, ((spell_congr fun k m => a _ (show _ < 3 by omega)).trans (spell_pack_head.trans (by have := h.short; omega))).symm⟩
/-- Entries that lie end to end fill a column. -/
theorem exists_column {α} {n f : α → ℕ} {P : α → (ℕ → ℤ) → Prop} : ∀ {l : List α} {a}, l.map f = ((l.map n).scanl (· + ·) a).dropLast →
    (∀ q ∈ l, ∃ z, Bits z (n q) ∧ P q z) → ∃ b, AllBits b ∧ ∀ q ∈ l, a ≤ f q ∧ ∃ z, P q z ∧ Alike z (fun k => b (f q + k)) 0 (n q)
  | [], _, _, _ => ⟨0, fun _ _ _ => .inl rfl, nofun⟩
  | q :: l, a, e, h => by
    rw [List.map_cons, List.map_cons, List.scanl_cons, List.dropLast_cons_of_ne_nil (by simp), List.cons.injEq] at e
    obtain ⟨b, u, v⟩ := exists_column e.2 fun q m => h q (.tail _ m); obtain ⟨z, x, y⟩ := h q (.head _)
    refine ⟨fun k => if a ≤ k ∧ k < a + n q then z (k - a) else b k, fun _ k _ => ?_, List.forall_mem_cons.2 ⟨⟨e.1.ge, z, y, fun k _ _ => ?_⟩,
      fun p m => let ⟨c, w, d, g⟩ := v p m; ⟨by omega, w, d, fun k i j => (if_neg (by omega)).trans (g k i j)⟩⟩⟩
    · dsimp only; split; exacts [x _ (by omega), u _ k k.lt_succ_self]
    · exact (if_pos (by omega)).trans (by rw [e.1, Nat.add_sub_cancel_left])
end KL.Bf16.Entry
