-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers of the neurons' tables are those of the rules. -/
import Protocol.Layer
import KL.TenBody
namespace Readable.Direct
open KL KL.Spec KL.Ten Model Finset

theorem length_stepSizes (stages) : (stepSizes stages).length = (stages.map (·.1)).sum := by simp [stepSizes, List.length_flatMap]
theorem getD_flatMap {α} [Inhabited α] {f : α → List ℤ} {n} {l : List α} (h : ∀ x ∈ l, (f x).length = n) {g r} (a : g < l.length)
    (b : r < n) :
    (l.flatMap f).getD (n * g + r) 0 = (f (l.getD g default)).getD r 0 := by
  induction l generalizing g with
  | nil => simp at a
  | cons x l ih =>
    have e := h x (by simp)
    cases g with
    | zero => simp [List.getElem?_append_left (e ▸ b)]
    | succ g =>
      have := ih (fun y m => h y (by simp [m])) (Nat.lt_of_succ_lt_succ a)
      rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [e]; nlinarith), e, show n * (g + 1) + r - n =
          n * g + r by rw [mul_add]; omega]
      simpa using this
theorem sum_getD (l : List ℤ) : l.sum = ∑ j ∈ range l.length, l.getD j 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.length_cons, sum_range_succ', List.sum_cons, ih, add_comm]; rfl
/-- One form of a curve. -/
theorem curve_form (H : Half) (size : ℕ → ℕ) (cut : ℕ) (times base : ℤ) (c : List ℤ) (len : H.left + c.length = H.planes)
    (row : ℕ → ℤ)
    (h : ∀ k, row k = times * ((if k < H.left then size k else (0 :: H.steps).getD (k - H.left) 0) / 2 ^ cut : ℕ) +
      if k < H.left then 0 else c.getD (k - H.left) 0) :
    let l := ((List.range H.left).map size ++ 0 :: stepSizes H.stages).zipWith (fun size c => times * (size / 2 ^ cut : ℕ) + c)
        (.replicate H.left 0 ++ c)
    let all := (l[H.left]! + base) :: l.set H.left (-l[H.left]! - l.sum)
    all.length = H.planes + 1 ∧ all.getD 0 0 = row H.left + base ∧
      ∀ k < H.planes, all.getD (k + 1) 0 = if k = H.left then -row k - ∑ j ∈ range H.planes, row j else row k := by
  intro l all
  have p : H.planes = H.left + 1 + (stepSizes H.stages).length := by rw [length_stepSizes]; rfl
  have n : l.length = H.planes := by simp [l]; omega
  have v (k) (lt : k < H.planes) : l.getD k 0 = row k := by
    rw [h, List.getD_eq_getElem _ _ (n ▸ lt)]
    simp only [l, List.getElem_zipWith]
    by_cases u : k < H.left
    · rw [List.getElem_append_left (by simpa), List.getElem_append_left (by simpa)]; simp [u]
    · rw [List.getElem_append_right (by simpa using u), List.getElem_append_right (by simpa using u), if_neg u, if_neg u,
        List.getD_eq_getElem (0 :: H.steps) _ (show k - H.left < (0 :: stepSizes H.stages).length by simp; omega),
            List.getD_eq_getElem _ _ (by omega)]
      simp only [List.length_map, List.length_range, List.length_replicate]; rfl
  have w : l[H.left]! = row H.left := by rw [← v _ (by omega)]; simp
  refine ⟨by simp [all, n], by simp [all, w], fun k lt => ?_⟩
  simp only [all, List.getD_cons_succ, w, sum_getD, n, sum_congr rfl fun j m => v j (mem_range.1 m)]
  split
  · subst k; simp [n, lt]
  · rw [← v k lt]; simp [List.getElem?_set_ne (Ne.symm ‹_›)]
theorem curveForms_coef [M : Model] (H : Half) (g : ℕ) (ok : (H.group g).ok H) (z : H.gates = 0) (long : (H.group g).long = []) :
    (curveForms H (H.group g)).length = 3 * (H.planes + 1) ∧
      ∀ f < 3, ∀ k ≤ H.planes, (curveForms H (H.group g)).getD ((H.planes + 1) * f + k) 0 = H.coef M.settings.sum g f k := by
  simp only [Group.ok, decide_eq_true_eq, List.forall_mem_cons] at ok
  obtain ⟨-, -, a, b, c, -⟩ := ok
  have x := curve_form H (fun i => if 2 ^ i ≤ M.settings.sum * (H.group g).gate then 2 ^ i else 0) (H.group g).cut 1 0
      ((H.group g).lag.map (-·))
    (by simpa) (H.row M.settings.sum g 0) fun k => by
      by_cases u : k < H.left <;> simp [Half.row, Half.limit, z, u]; cases (H.group g).lag[k - H.left]? <;> simp [sub_eq_add_neg]
  have y := curve_form H (fun i => if 2 ^ i ≤ M.settings.sum * (H.group g).gate then 2 ^ i else 0) (H.group g).cut 0 0 _ b
    (H.row M.settings.sum g 1) fun k => by simp [Half.row]
  have u := curve_form H (fun i => if 2 ^ i ≤ M.settings.sum * (H.group g).gate then 2 ^ i else 0) (H.group g).cut
      (H.group g).half (H.group g).base _ c
    (H.row M.settings.sum g 2) fun k => by simp [Half.row, Half.limit, z]
  have more (f k) : H.further g f k = 0 := by simp [Half.further, long]
  unfold curveForms; dsimp only at x y u ⊢
  generalize (_ :: List.set _ _ _ : List ℤ) = A at x ⊢
  generalize (_ :: List.set _ _ _ : List ℤ) = B at y ⊢
  generalize (_ :: List.set _ _ _ : List ℤ) = C at u ⊢
  refine ⟨by simp [x.1, y.1, u.1]; omega, fun f hf k hk => ?_⟩
  have e := getD_flatMap (f := id) (l := [A, B, C]) (n := H.planes + 1) (by simp [x.1, y.1, u.1]) hf (Nat.lt_succ_of_le hk)
  simp only [List.flatMap_cons, List.flatMap_nil, id, List.append_nil, ← List.append_assoc] at e
  rw [e]
  interval_cases f <;> cases k <;> simp only [Half.coef, more, List.getD_cons_zero, List.getD_cons_succ, add_zero]
  exacts [by simpa using x.2.1, x.2.2 _ hk, by simpa using y.2.1, y.2.2 _ hk, by simpa using u.2.1, u.2.2 _ hk]

variable {W : World} {e : Env} {t : Spec.Cell} {n : ℕ}
theorem val_stepValue (first stages) : (Ten.stepValue t n first stages).val W e = spell (t.bits W e) 0 n -
    (2 ^ n + (stepSizes stages).sum : ℕ) * t.bits W e n + weigh (t.bits W e) first ((stepSizes stages).map (↑)) := by
  have app (b : ℕ → ℤ) (k l : List ℤ) (f) : weigh b f (k ++ l) = weigh b f k + weigh b (f + k.length) l := by
    induction k generalizing f with
    | nil => simp [weigh]
    | cons x k ih => simp only [List.cons_append, weigh, ih, List.length_cons]; rw [add_assoc, add_assoc, add_comm 1]
  induction stages generalizing first with
  | nil => simp [Ten.stepValue, stepSizes, weigh, Ints.pow2]
  | cons q l ih =>
    obtain ⟨bits, step⟩ := q
    have s : (((List.range bits).map fun i => 2 ^ (step + i)).sum : ℕ) = (2 : ℤ) ^ step * (2 ^ bits - 1) := by
      induction bits with
      | zero => simp
      | succ b h => rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, h]; simp; ring
    have : stepSizes ((bits, step) :: l) = ((List.range bits).map fun i => 2 ^ (step + i)) ++ stepSizes l := rfl
    simp only [Ten.stepValue, Ex.val_add, ih, this, List.map_append, app, List.map_map, weigh_range, List.sum_append,
        Nat.cast_add, s,
      List.length_map, List.length_range, Ex.val_mul, Ex.val_sub, Cell.val_number, Cell.val_plane, Ints.pow2, Ex.val_num, spell,
          mul_sub, mul_sum]
    simp only [Function.comp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]; ring
theorem weigh_getD (b : ℕ → ℤ) (l : List ℤ) (f) : weigh b f l = ∑ j ∈ range l.length, l.getD j 0 * b (f + j) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => rw [List.length_cons, sum_range_succ', weigh, ih, add_comm]; simp [add_assoc, add_comm 1]
/-- The fourth form spells the argument. -/
theorem argument_val (S : Steps) : let sizes := stepSizes S.stages
    let l : List ℤ := (List.range S.left).map (2 ^ ·) ++ (-(2 ^ S.left + sizes.sum : ℕ) : ℤ) :: sizes.map (↑)
    ∑ j ∈ range S.planes, l.getD j 0 * t.bits W e j = (Ten.stepValue t S.left (S.left + 1) S.stages).val W e := by
  intro sizes l
  rw [val_stepValue, Steps.planes, ← length_stepSizes, sum_range_add, sum_range_succ, weigh_getD, List.length_map,
      sub_eq_add_neg, ← neg_mul]
  refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun j m => ?_) (by simp [l, sizes])) (sum_congr rfl fun j m => ?_)
  · have := mem_range.1 m; simp [l, List.getElem?_append_left, this]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp [show S.left + 1 + j - S.left = j + 1 by omega, sizes]
/-- The rule of stage i. -/
def stepRule (t : Spec.Cell) (n first : ℕ) (stages : List (ℕ × ℕ)) (i : ℕ) : Spec.Ex :=
  let start := first + ((stages.map (·.1)).take i).sum; let q := stages.getD i (0, n); let next := stages.getD (i + 1) (0, n)
  (Spec.Ex.upTo next.1 (fun k => t.plane (start + q.1 + k) - t.plane n) + .upTo (next.2 - q.2) fun k =>
      t.plane (q.2 + k) - t.plane n) *
    (.upTo q.1 fun k => 1 - t.plane n - t.plane (start + k))
theorem stepRules_eq (first stages) : Ten.stepRules t n first stages =
    (List.range stages.length).map (stepRule t n first stages) := by
  induction stages generalizing first with
  | nil => rfl
  | cons q l ih =>
    rw [Ten.stepRules, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · cases l <;> rfl
    · exact List.map_congr_left fun i _ => by simp [stepRule, add_assoc]
theorem fits_ends {last first stages} (h : Ten.fits n last first stages) {i} (lt : i < stages.length) :
    (stages.getD i (0, n)).2 ≤ (stages.getD (i + 1) (0, n)).2 ∧ (stages.getD (i + 1) (0, n)).2 ≤ n := by
  induction stages generalizing first i with
  | nil => simp at lt
  | cons q l ih =>
    simp only [Ten.fits, decide_eq_true_eq] at h
    cases i with
    | zero => cases l <;> exact ⟨h.2.2.1, h.2.2.2.2.1⟩
    | succ i => exact ih h.2.2.2.2.2 (Nat.lt_of_succ_lt_succ lt)
theorem splitLengths_range {α} (f : ℕ → α) (sizes : List ℕ) (i) : (sizes.splitLengths ((List.range sizes.sum).map f)).getD i [] =
    (List.range (sizes.getD i 0)).map fun k => f ((sizes.take i).sum + k) := by
  induction sizes generalizing f i with
  | nil => simp
  | cons s l ih =>
    rw [List.sum_cons, List.range_add, List.map_append, List.splitLengths_cons, List.take_left' (by simp),
        List.drop_left' (by simp), List.map_map]
    cases i with
    | zero => simp
    | succ i => simpa [add_assoc] using ih (f ∘ (s + ·)) i
end Readable.Direct
