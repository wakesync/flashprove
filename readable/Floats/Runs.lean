-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where residues lie in a section. -/
import Floats.Sum
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
variable {s : Section.V} {r : Run.V} {x : LeafV} {q card row i j : ℕ}
theorem numbered_digits {l} (h : InBox l x.shape) : Leaf.numbered.V x (digits.V (l.zip x.shape)) = x l := by
  obtain ⟨u, a, b⟩ := overAll_digits x.shape
  refine (b fun n y => (if digits.V (l.zip x.shape) = n then 1 else 0) * x y).trans ?_
  simp [digitsV_lt h, a l h]
theorem LeafV.Under.res (h : x.Under q) (j) : x.res j < q := by
  obtain ⟨u, -, b⟩ := overAll_digits x.shape
  rw [LeafV.res, show Leaf.numbered.V x j = _ from b fun n y => (if j = n then 1 else 0) * x y]
  by_cases m : j < x.shape.prod <;> simp [m, h _, Nat.zero_lt_of_lt (h [])]
omit [Setting] in
theorem le_pitch (rows n) : n ≤ pitch rows n := by unfold pitch; split; exacts [Nat.le_pow_clog one_lt_two n, le_rfl]
/-- What the run has at place j. -/
def _root_.Readable.Run.V.at (r : Run.V) (card j : ℕ) : F := ∑ row ∈ range r.rows, ∑ i ∈ range r.n,
  (if j = Run.place.V r row i then 1 else 0) * Leaf.numbered.V r.x (Run.number.V r c card row i)
theorem place_lt (a : row < r.rows) (b : i < r.n) : r.first ≤ Run.place.V r row i ∧ Run.place.V r row i < r.first + r.rows * pitch r.rows r.n := by
  have := le_pitch r.rows r.n; unfold Run.place.V; constructor <;> nlinarith
theorem at_place (a : row < r.rows) (b : i < r.n) : r.at card (Run.place.V r row i) = Leaf.numbered.V r.x (Run.number.V r c card row i) := by
  have le := le_pitch r.rows r.n
  have one row' i' (b' : i' < r.n) (e : Run.place.V r row i = Run.place.V r row' i') : row' = row ∧ i' = i := by
    unfold Run.place.V at e; generalize pitch .. = p at *
    obtain rfl : row' = row := le_antisymm (by nlinarith) (by nlinarith)
    omega
  rw [Run.V.at, sum_eq_single_of_mem row (mem_range.2 a) fun y _ n => sum_eq_zero fun z m => by rw [if_neg (n <| one y z (mem_range.1 m) · |>.1), zero_mul],
    sum_eq_single_of_mem i (mem_range.2 b) fun z m n => by rw [if_neg (n <| one _ z (mem_range.1 m) · |>.2), zero_mul], if_pos rfl, one_mul]
theorem at_off (h : ∀ row < r.rows, ∀ i < r.n, j ≠ Run.place.V r row i) : r.at card j = 0 :=
  sum_eq_zero fun y m => sum_eq_zero fun z n => by rw [if_neg (h y (mem_range.1 m) z (mem_range.1 n)), zero_mul]
theorem _root_.Readable.Section.V.Laid.res_place (h : s.Laid q) (m : r ∈ s.runs) (a : row < r.rows) (b : i < r.n) :
    Run.place.V r row i < s.size ∧ s.res card (Run.place.V r row i) = r.x.res (Run.number.V r c card row i) := by
  have p := place_lt a b; have lt := p.2.trans_le (h.runs r m).2
  refine ⟨lt, (if_pos lt).trans (congrArg ZMod.val ?_)⟩
  obtain ⟨u, v, e⟩ := List.append_of_mem m
  have apart := h.apart; rw [e, List.pairwise_append, List.pairwise_cons] at apart
  have off (l : List Run.V) (k : ∀ y ∈ l, y.first + y.rows * pitch y.rows y.n ≤ r.first ∨ r.first + r.rows * pitch r.rows r.n ≤ y.first) :
      (l.map (·.at card (Run.place.V r row i))).sum = 0 := List.sum_eq_zero <| List.forall_mem_map.2 fun y n => at_off fun _ f _ g => by
    have := place_lt f g; have := k y n; omega
  show (s.runs.map fun y => y.at card (Run.place.V r row i)).sum = _
  rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons, off u fun y n => .inl (apart.2.2 y n r (.head _)),
    off v fun y n => .inr (apart.2.1.1 y n), at_place a b, zero_add, add_zero]
theorem _root_.Readable.Section.V.Laid.res_lt (h : s.Laid q) (pos : 0 < q) (card j) : s.res card j < q := by
  by_cases k : ∃ r ∈ s.runs, ∃ row < r.rows, ∃ i < r.n, j = Run.place.V r row i
  · obtain ⟨r, m, _, a, _, b, rfl⟩ := k; exact (h.res_place m a b).2 ▸ (h.runs r m).1.res _
  have : Section.residue.V s c card j = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun r m => at_off fun y a z b e => k ⟨r, m, y, a, z, b, e⟩)
  simpa [Section.V.res, this]
end Readable.Direct
