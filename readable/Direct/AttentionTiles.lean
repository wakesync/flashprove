-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The text's triangle of tiles is that of the rules. -/
import Direct.Shape
import Protocol.Attention
namespace Readable.Direct
open KL KL.Spec KL.Nemotron
theorem triangle_succ (n) : Model.triangle (n + 1) = Model.triangle n ++ (List.range (n + 1)).map (n, ·) := by
  simp [Model.triangle, List.range_succ (n := n), List.flatMap_append]
theorem length_triangle (n) : (Model.triangle n).length = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triangle_succ, half_step]; simp [ih]
theorem triangle_at {n s k} (hs : s < n) (hk : k ≤ s) : (Model.triangle n)[s * (s + 1) / 2 + k]? = some (s, k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [triangle_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
    · have := half_step s; have := half_mono (show s + 1 ≤ n from h)
      rw [List.getElem?_append_left (by rw [length_triangle]; omega), ih h]
    · rw [List.getElem?_append_right (by rw [length_triangle]; omega), length_triangle]; simp [Nat.lt_succ_of_le hk]
theorem sum_tiles_zip {α} (f : ℕ → List α → ℤ) (z : ∀ k, f k [] = 0) {p : List ℕ} {rows : List (List α)} {n} (h : rows.length ≤ n) (h' : n ≤ p.length) :
    ((p.zip rows).map fun q => f q.1 q.2).sum = ∑ a ∈ Finset.range n, f (p.getD a 0) (rows.getD a []) := by
  induction p generalizing rows n with
  | nil => obtain rfl : n = 0 := by simpa using h'
           simp
  | cons k p ih =>
    rcases rows with _ | ⟨r, rows⟩; · simp [z]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [Finset.sum_range_succ', List.zip_cons_cons, List.map_cons, List.sum_cons, ih (n := n) (by simpa using h) (by simpa using h'), add_comm]
    rfl
theorem weigh_zero {b} {row : List ℤ} (h : ∀ c ∈ row, c = 0) (first) : weigh b first row = 0 := by
  induction row generalizing first with
  | nil => rfl
  | cons c row ih => simp [weigh, h c (by simp), ih fun d m => h d (by simp [m])]
theorem sum_filter_zero {α} {l : List α} {p : α → Bool} {f : α → ℤ} (h : ∀ y, p y = false → f y = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons y l ih => cases e : p y <;> simp [e, ih, h]
/-- The first rule of a curve in cells, as the text lists it. -/
theorem cells_rule (c : Ints.Cells) {G} (b : ℕ → ℤ) (h : c.rule.length ≤ c.size + c.pins) (h' : c.cell + c.pins ≤ G) :
    ((((List.range' G c.size ++ List.range' c.cell (G - c.cell)).zip c.rule).filter (·.2.any (· ≠ 0))).map fun q => b q.1 * weigh b G q.2).sum =
      ∑ a ∈ Finset.range c.size, weigh b G (c.row a) * b (G + a) + ∑ j ∈ Finset.range c.pins, weigh b G (c.row (c.size + j)) * b (c.cell + j) := by
  rw [sum_filter_zero fun y m => by rw [weigh_zero (by simpa using m), mul_zero],
    sum_tiles_zip (fun k row => b k * weigh b G row) (by simp [weigh]) h (by simp; omega), Finset.sum_range_add]
  congr 1 <;> refine Finset.sum_congr rfl fun a m => ?_ <;> rw [Finset.mem_range] at m <;> rw [mul_comm] <;> congr 2
  · simp [List.getElem?_append_left, m]
  · simp [show a < G - c.cell by omega]
theorem listed_at {Z W D η e i key a} {E : Dict} (h : Based Z W) (l : Ten.listed i key (KL.tops (E.map (·.1))) a ∈ Z) (m : Match D η e) (s : E ⊆ D) :
    (Ten.given i key (each (E.map (·.1)))).val W e = a.getD (index E.axes η) 0 := by
  rw [← (m.radix s).1, val_radix, Ten.given, Ex.val_leaf, vals_each]; exact h.data _ l _ (Spec.Ok.tops m.ok _)
variable [Reach] {B : Batch} (hB : B.tiled) (whole : B.longest = B.spans)
include hB whole
theorem spans_reach : 0 < B.spans ∧ B.spans ≤ Reach.spans := by have := hB.sizes; omega
theorem tile_size : (Model.triangle B.spans).length = (Axis.tile B).top + 1 := by
  have := spans_reach hB whole; have := half_mono (show 1 ≤ B.spans by omega)
  simp only [length_triangle, Axis.tile_top, Fold.off_on, cond_false]; rw [if_pos (by omega)]; omega
theorem triangle_get {j} (h : j ≤ (Axis.tile B).top) : (Model.triangle B.spans)[j]? = some (tileRow j, tileColumn j) := by
  obtain ⟨a, b, c, -⟩ := tile_of hB h; have := spans_reach hB whole
  rw [firstTile, if_pos (by omega)] at b
  exact (congrArg _ b).trans (triangle_at a c)
end Readable.Direct
