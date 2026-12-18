-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weights of entryConstraints, constraint by constraint. -/
import Direct.StageRowsMath
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct
open Finset KL
variable {R : Type} [CommRing R] {α : Type}
/-- The number of each product's constraint. -/
def owners (rules : List (List α)) (first : ℕ) : List ℕ := (rules.zipIdx first).flatMap fun x => x.1.map fun _ => x.2
theorem over_all (c e : ℕ → R) (φ : α → R) : ∀ (rules : List (List α)) (i k : ℕ), (∀ n, ∀ q ∈ rules.flatten[n]?, e (k + n) = φ q) →
    (((owners rules i).zipIdx k).map fun x => c x.1 * e x.2).sum = ((rules.zipIdx i).map fun x => c x.2 * (x.1.map φ).sum).sum
  | [], _, _, _ => rfl
  | [] :: rules, i, k, h => by simpa [owners] using over_all c e φ rules (i + 1) k h
  | (q :: rule) :: rules, i, k, h => by
    have := over_all c e φ (rule :: rules) i (k + 1) fun n x m => by rw [add_assoc, add_comm 1]; exact h (n + 1) x m
    have e0 : e k = φ q := h 0 q rfl
    simp only [owners, List.zipIdx_cons, List.flatMap_cons, List.map_cons, List.sum_cons, List.cons_append] at this ⊢
    rw [this, e0]; ring
theorem over_single (f : ℕ × ℕ → R) : ∀ (rules : List (List α)) (i : ℕ), let n := (rules.takeWhile (·.length = 1)).length
    ∑ k ∈ range n, f (i + k, i + k) + ((((owners rules i).zipIdx i).drop n).map f).sum = (((owners rules i).zipIdx i).map f).sum
  | [], _ | [] :: _, _ | (_ :: _ :: _) :: _, _ => by simp
  | [q] :: rules, i => by
    have := over_single f rules (i + 1)
    simp only [owners, List.zipIdx_cons, List.flatMap_cons, List.map_cons, List.sum_cons, List.cons_append, List.map_nil, List.nil_append,
      List.takeWhile_cons, List.length_cons, List.length_nil, zero_add, decide_true, if_true, List.drop_succ_cons, sum_range_succ', add_zero] at this ⊢
    rw [← this]; simp only [add_assoc, add_comm 1]; ring
theorem over_products (c e : ℕ → R) (φ : α → R) (rules : List (List α)) (h : ∀ n, ∀ q ∈ rules.flatten[n]?, e n = φ q) :
    let n := (rules.takeWhile (·.length = 1)).length
    ∑ k ∈ range n, c k * e k + ((((owners rules 0).zipIdx).drop n).map fun x => c x.1 * e x.2).sum =
      ∑ i ∈ range rules.length, c i * ((rules.getD i []).map φ).sum := by
  have := over_single (fun x => c x.1 * e x.2) rules 0
  simp only [zero_add] at this ⊢
  rw [this, over_all c e φ rules 0 0 (by simpa using h), sum_range, ← List.sum_ofFn]
  exact congrArg _ (List.ext_getElem (by simp) fun i a _ => by simp [List.getElem?_eq_getElem (show i < rules.length by simpa using a)])
theorem sum_two {w n : ℕ} (le : w ≤ n) (f g : ℕ → ℕ → R) : ∑ x ∈ range n, ∑ y ∈ range n, (∑ i ∈ range w, ∑ j ∈ range w,
    (if x = i then 1 else 0) * (if y = j then 1 else 0) * f i j) * g x y = ∑ i ∈ range w, ∑ j ∈ range w, f i j * g i j := by
  simp only [sum_mul]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i a => ?_
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun j b => ?_
  simp [(mem_range.1 a).trans_le le, (mem_range.1 b).trans_le le]
/-- What coin i weighs: a constraint, or a plane of zeros. -/
def weighedRow (rules : List EntryRule) (slots width zeros : ℕ) (n : R) (G : ℕ → ℕ → R) (i : ℕ) : R :=
  if i < rules.length then ruleOnGram (rules.getD i []) slots width (width - zeros) n G
  else let x := width - zeros + (i - rules.length); 2 * ∑ slot ∈ range slots, G (width * slot + x) (width * slot + x)
theorem cells_sum (rules : List EntryRule) {slots width zeros : ℕ} (le : zeros ≤ width) (n : R) (G : ℕ → ℕ → R) (c : ℕ → R) :
    ∑ slot ∈ range slots, ∑ x ∈ range width, ∑ y ∈ range width,
      (((List.range zeros).map fun z => 2 * (if x = y then 1 else 0) * (if x = width - zeros + z then 1 else 0) * c (rules.length + z)).sum +
        ∑ i ∈ range (width - zeros), ∑ j ∈ range (width - zeros), (if x = i then 1 else 0) * (if y = j then 1 else 0) *
          ∑ k ∈ range rules.length, c k * ((rules.getD k []).map (cell · i j)).sum) * G (width * slot + x) (width * slot + y) +
      2 * n * slots * ∑ k ∈ range rules.length, c k * ((rules.getD k []).map fun q => (q.1.const.num : R) * q.2.const.num).sum =
    ∑ i ∈ range (rules.length + zeros), c i * weighedRow rules slots width zeros n G i := by
  simp only [add_mul, sum_add_distrib, sum_two (Nat.sub_le width zeros), sum_range_add]
  rw [add_assoc, add_comm]
  congr 1
  · simp only [sum_mul, mul_sum, sum_comm (t := range rules.length), ← sum_add_distrib]
    refine sum_congr rfl fun k m => ?_
    rw [weighedRow, if_pos (mem_range.1 m), ruleOnGram]
    induction rules.getD k [] with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons]; rw [mul_add (c k) (_ + _), ← ih]; simp only [mul_add, add_mul, sum_add_distrib, mul_sum, mul_assoc]; ring
  · simp only [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, sum_mul, sum_comm (t := range zeros)]
    refine sum_congr rfl fun z m => ?_
    rw [weighedRow, if_neg (by omega), Nat.add_sub_cancel_left, mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have := mem_range.1 m
    simp [show width - zeros + z < width by omega]; ring
theorem weighed_iff {p} [Big p] {rules : List EntryRule} {slots width zeros rows : ℕ} {n : ZMod p} {G} : OnGram rules slots width zeros rows n G ↔
    (∀ i < rows - slots * width, G (slots * width + i) (slots * width + i) = 0) ∧ ∀ i < rules.length + zeros, weighedRow rules slots width zeros n G i = 0 := by
  have two : (2 : ZMod p) ≠ 0 := fun e => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e)); have := Big.low (p := p); omega
  refine ⟨fun h => ⟨fun i a => h.unused _ (by omega) (by omega), fun i a => ?_⟩, fun h => ⟨fun i a b => ?_, fun i a => ?_, fun r m => ?_⟩⟩
  · unfold weighedRow; split
    · exact h.rules _ (by rw [List.getD_eq_getElem _ _ ‹_›]; exact List.getElem_mem _)
    · dsimp only; rw [h.planes _ (by omega), mul_zero]
  · simpa [Nat.add_sub_cancel' b] using h.1 (i - slots * width) (by omega)
  · simpa [weighedRow, two] using h.2 (rules.length + i) (by omega)
  · obtain ⟨i, a, rfl⟩ := List.getElem_of_mem m
    simpa [weighedRow, a] using h.2 i (by omega)

/-! ## The weights of twoRows -/
theorem on_grams {n rows : ℕ} (c r : ℕ → R) (G : ℕ → ℕ → ℕ → R) (table size : α → ℕ) (w : α → ℕ → ℕ → R) (l : List α)
    (h : ∀ a ∈ l, table a < n ∧ size a ≤ rows) :
    ∑ k ∈ range n, ∑ i ∈ range rows, ∑ j ∈ range rows, (-(if i = j then 1 else 0) * c k * r i + (l.map fun a => ∑ x ∈ range (size a), ∑ y ∈ range (size a),
      (if k = table a then 1 else 0) * (if i = x then 1 else 0) * (if j = y then 1 else 0) * w a x y).sum) * G k i j =
    (l.map fun a => ∑ x ∈ range (size a), ∑ y ∈ range (size a), w a x y * G (table a) x y).sum -
      ∑ k ∈ range n, ∑ i ∈ range rows, c k * r i * G k i i := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero, zero_sub, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun i m => by simp [mem_range.1 m]
  | cons a l ih =>
    obtain ⟨⟨u, v⟩, h⟩ := List.forall_mem_cons.1 h
    simp only [List.map_cons, List.sum_cons, add_left_comm (_ * r _)]
    simp only [add_mul (∑ _ ∈ _, _), sum_add_distrib]
    rw [ih h, add_sub_assoc, sum_eq_single_of_mem (table a) (mem_range.2 u) fun k _ ne => by simp [ne]]
    simp only [if_true, one_mul, sum_two v]
theorem on_values {rows n : ℕ} (le : n ≤ rows) (f : α → ℕ → R) (Z : ℕ → R) (l : List α) (k : Fin l.length) :
    ∑ i ∈ range rows, (l.mapIdx fun number a => ∑ r ∈ range n, (if k = number then 1 else 0) * (if i = r then 1 else 0) * f a r).sum * Z i =
      ∑ r ∈ range n, f l[k] r * Z r := by
  have this (i : ℕ) : (l.mapIdx fun number a => ∑ r ∈ range n, (if k = number then 1 else 0) * (if i = r then 1 else 0) * f a r).sum =
      ∑ r ∈ range n, (if i = r then 1 else 0) * f l[k] r := by
    rw [List.mapIdx_eq_ofFn, List.sum_ofFn, Fintype.sum_eq_single k fun j ne => by simp [Fin.val_ne_of_ne ne.symm]]
    simp only [if_true, one_mul]; rfl
  simp only [this, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun r m => by simp [(mem_range.1 m).trans_le le]
end Readable.Direct
