-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on implicit sums at one point. -/
import Chain.Implied
import Modular.Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Finset Chain Model Bfloat TermOf
variable [Setting] {θ : Tabs F} {η : Place} {A B : Axes} {point : List FactorV}
theorem eqAtV_split {n l} (r : List CoinV) (h) (lt : l < 2 ^ n) (le : n ≤ r.length) : eqAtV r (2 ^ n * h + l) = eqAtV (r.take n) l * eqAtV (r.drop n) h := by
  have := eqAtV_append (r := r.take n) (r' := r.drop n) (low := l) h (by simpa [le])
  simpa [le, add_comm] using this
theorem eqAtV_index {coins : Axis → List CoinV} (h : ∀ v ∈ A, 2 ^ (coins v).length = v.size) (r : InRange η) :
    2 ^ (A.reverse.flatMap coins).length = volume A ∧ eqAtV (A.reverse.flatMap coins) (index A η) = (A.map fun v => eqAtV (coins v) (η v)).prod := by
  induction A with | nil => simp | cons v A ih => ?_
  obtain ⟨a, b⟩ := ih fun v m => h v (.tail _ m)
  rw [List.reverse_cons, List.flatMap_append, List.length_append, pow_add, index, ← a, eqAtV_split _ _ (a ▸ index_lt r (a ▸ by positivity)) (by simp)]
  simp [-List.length_flatMap, a, b, h, mul_comm]
/-- A vector on each axis, which is E on those of A. -/
theorem prodVal_point {E : Axis → ℕ → F} (n : (A ++ B).Nodup) (p : (point.map (·.2)).Perm ((A ++ B).map ([·])))
    (e : ∀ f ∈ point, ∀ v ∈ A, f.2 = [v] → f.1.val θ [η v] = E v (η v)) :
    prodVal θ point η = val θ B ⟨1, point.filter (within ·.2 B)⟩ η * (A.map fun v => E v (η v)).prod := by
  have apart := (List.nodup_append.1 n).2.2
  have q : ((point.filter (!within ·.2 B)).map (·.2)).Perm (A.map ([·])) := by
    have := p.filter (!within · B); rw [List.filter_map, List.map_append, List.filter_append, List.filter_eq_self (l := A.map _) |>.2,
      List.filter_eq_nil_iff (l := B.map _) |>.2] at this
    · simpa [Function.comp_def] using this
    all_goals simp [within]
    exact fun v m k => apart v m v k rfl
  rw [val_eq, List.removeAll, List.filter_eq_nil_iff.2 fun v m => ?_, sumOn, prodVal_eq, prodVal_eq,
    ← ((List.filter_append_perm (within ·.2 B) point).map _).prod_eq, List.map_append, List.prod_append, (by simp : ((1 : ℚ) : F) = 1), one_mul]
  · refine congrArg _ (.trans ?_ (by simpa [Function.comp_def] using (q.map fun l => E l.head! (η l.head!)).prod_eq))
    refine congrArg _ (List.map_congr_left fun f m => ?_)
    obtain ⟨v, k, u⟩ := List.mem_map.1 (q.subset (List.mem_map_of_mem m))
    simpa [← u] using e f (List.mem_filter.1 m).1 v k u.symm
  · obtain ⟨f, m, k⟩ := mem_varsV.1 m; simpa using List.all_eq_true.1 (List.mem_filter.1 m).2 v k
/-- A claim whose weights on A are the point's. -/
theorem val_parted {c a fs} (h : TermOf.Good (⟨c, (a, A ++ B) :: fs⟩ : TermV)) (n : (A ++ B).Nodup) (shown : AllShown fs) (g : Goods point)
    (p : (fs.filter (meets A ·.2)).isPerm point) (sub : ∀ v ∈ variablesOf.V point, v ∈ A) {P : ℕ → F} {y : ℕ → F} {u : ℕ}
    (e : ∀ η, InRange η → prodVal θ point η = P (index A η) ∧ a.val θ ((A ++ B).map η) = y (index (A ++ B) η) * oneHalf ^ u) :
    val θ [] ⟨c, (a, A ++ B) :: fs⟩ 0 = ∑ i ∈ range (volume A), P i * ∑ j ∈ range (volume B),
      vector.V ⟨c / 2 ^ u, fs.filter (!meets A ·.2)⟩ B j false * y (volume B * i + j) := by
  have sub' v (m : v ∈ A ++ B) : v ∈ vars.V (⟨c, (a, A ++ B) :: fs⟩ : TermV) := mem_varsV.2 ⟨_, List.mem_cons_self, m⟩
  have good {p c} (d : Dyad c) := h.sub d (fs := fs.filter p) fun _ m => .tail _ (List.mem_filter.1 m).1
  have same := isPerm_val (θ := θ) (good .one) g p
  have half : Dyad ((2 : ℚ) ^ u)⁻¹ := dyad_iff.2 ⟨u, 1, by simp⟩
  rw [val_eq_sumOn (A := A ++ B ++ (vars.V ⟨c, (a, A ++ B) :: fs⟩).removeAll (A ++ B)) .zero
    (.filter _ (List.nodup_append.2 ⟨n, nodup_others, fun v k _ c e => (mem_remove.1 c).2 (e ▸ k)⟩)) fun v _ => by
      have := sub' v; simp only [List.mem_append, mem_remove, List.not_mem_nil] at *; tauto, sumOn_append, ← val_eq]
  simp only [mul_sum]; refine sumOn_two n fun η r => ?_
  have held v (m : v ∈ variablesOf.V ((a, A ++ B) :: fs.filter (meets A ·.2))) : v ∈ A ++ B := by
    obtain ⟨f, _ | ⟨_, k⟩, m⟩ := mem_variablesOf.1 m
    exacts [m, List.mem_append_left _ (sub v ((same.2 v).1 (mem_variablesOf.2 ⟨f, k, m⟩)))]
  rw [div_eq_mul_inv, vector_at (θ := θ) (good (Dyad.mul (c := c) h.coef half)) (fun f m => shown f (List.mem_filter.1 m).1) (List.nodup_append.1 n).2.1
    (Defer.volume_pos fun v m => (h.pos v (sub' v (List.mem_append_right _ m))).1) r, ← val_perm ((List.filter_append_perm (meets A ·.2) fs).cons _),
    val_coef, ← List.cons_append, val_append r fun v _ m _ => held v m, val_eq_sumOn (A := []) r .nil fun v _ => by have := held v; tauto,
    val_free_congr (B := B) r fun v m _ => ?_, val_coef (c := c * _), Halved.cast_mul_of_ne_zero (c := c) h.coef half,
    Halved.cast_of (c := _⁻¹) (n := u) (m := 1) (by simp), ← index_append, ← (e η r).1, ← same.1]
  · simp only [sumOn, prodVal, factorVal, (e η r).2, (by simp : ((1 : ℚ) : F) = 1)]; push_cast; ring
  obtain ⟨f, m, k⟩ := mem_varsV.1 m; have := (List.mem_filter.1 m).2
  simp [meets] at this ⊢; exact fun a => (this v a k).elim
theorem sum_kinds {α} (l : List α) (kind : α → ℕ) (n) (le : n ≤ 2) (h : ∀ t ∈ l, kind t < n ∨ kind t = 2) (f : ℕ → α → F) :
    (l.map fun t => f (kind t) t).sum = ∑ k ∈ range n, ((l.filter (kind · = k)).map (f k)).sum + ((l.filter (kind · = 2)).map (f 2)).sum := by
  induction l with | nil => simp | cons t l ih => ?_
  have k j : (((t :: l).filter (kind · = j)).map (f j)).sum = (if kind t = j then f j t else 0) + ((l.filter (kind · = j)).map (f j)).sum := by
    rw [List.filter_cons]; split <;> simp_all
  simp only [k, sum_add_distrib, sum_ite_eq, List.map_cons, List.sum_cons, ih fun t m => h t (.tail _ m), mem_range]
  obtain a | a := h t (.head _)
  · rw [if_pos a, if_neg (by omega)]; ring
  · rw [if_neg (by omega), if_pos a, a]; ring
end Readable.Direct.Mod
