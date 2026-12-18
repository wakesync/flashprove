-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The digits in which clamps are counted are those of the rules (KL.Spec.Tally). -/
import Direct.Shape
import Protocol.Norm
import KL.Lineup
namespace Readable.Direct
open KL KL.Spec Model List

/-- Single axes with their variables. -/
abbrev Pairs := List (Var × Axis)
def Pairs.dict (Z : Pairs) : Dict := Z.map fun p => (p.1, [p.2])
def Pairs.Sized (Z : Pairs) : Prop := ∀ p ∈ Z, p.2.size = p.1.top + 1
variable {Z Y : Pairs}
@[simp] theorem Pairs.axes_dict : Z.dict.axes = Z.map (·.2) := by induction Z <;> simp_all [dict, Dict.axes]
@[simp] theorem Pairs.vars_dict : Z.dict.map (·.1) = Z.map (·.1) := by simp [dict]
theorem Pairs.Sized.volume (h : Z.Sized) : Readable.volume (Z.map (·.2)) = KL.volume (KL.tops (Z.map (·.1))) := by
  induction Z with
  | nil => rfl
  | cons p Z ih => simpa [h p (by simp), KL.volume, KL.tops] using ih fun q m => h q (by simp [m])
def slotRun (n width rows : ℕ) (size : ℕ × ℕ → ℕ) : ℕ × ℕ :=
  let runs := [n, n - 1].flatMap fun j => ((range (j + 1)).map (·, j)).filter (size · * width ≤ rows)
  runs.foldl (fun b q => if size b < size q then q else b) (runs.headD (n, n))
theorem slotRun_le {n width rows size} : (slotRun n width rows size).1 ≤ (slotRun n width rows size).2 := by
  unfold slotRun; extract_lets runs
  have all : ∀ q ∈ runs, q.1 ≤ q.2 := by
    simp only [runs, mem_flatMap, mem_filter, mem_map, mem_range]; rintro _ ⟨j, -, ⟨i, h, rfl⟩, -⟩; exact Nat.le_of_lt_succ h
  refine foldlRecOn (motive := fun q : ℕ × ℕ => q.1 ≤ q.2) _ _ ?_ fun b h q m => by split; exacts [all q m, h]
  clear_value runs; cases runs; exacts [le_rfl, all _ (by simp)]
def Pairs.order (Z : Pairs) (width rows : ℕ) : Pairs :=
  let q := slotRun Z.length width rows fun q => KL.volume (KL.tops ((Z.map (·.1)).extract q.1 q.2))
  Z.take q.1 ++ Z.drop q.2 ++ Z.extract q.1 q.2
theorem split_three {α} (l : List α) {i j} (h : i ≤ j) : l = l.take i ++ l.extract i j ++ l.drop j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; simp [extract_eq_take_drop, ← drop_drop]
theorem Pairs.order_perm {width rows} : (Z.order width rows).Perm Z := by
  have {i j} (h : i ≤ j) : (Z.take i ++ Z.drop j ++ Z.extract i j).Perm Z := by
    refine .trans ?_ (.of_eq (split_three Z h).symm); rw [append_assoc, append_assoc]; exact perm_append_comm.append_left _
  exact this slotRun_le
theorem Pairs.order_vars {width rows} : laidOrder (Z.map (·.1)) width rows = ((Z.order width rows).map (·.1)).reverse := by
  simp only [laidOrder, order, slotRun, length_map, map_append, map_take, map_drop, extract_eq_take_drop]
theorem diff_middle {α} [DecidableEq α] {a b c : List α} (h : (a ++ b ++ c).Nodup) : (a ++ b ++ c).diff b = a ++ c := by
  rw [h.sdiff_eq_filter]; simp only [nodup_append, mem_append] at h
  rw [filter_append, filter_append, filter_eq_self.2, filter_eq_nil_iff.2, filter_eq_self.2, append_nil] <;> grind
theorem Pairs.order_axes [M : Model] (u : M.turned → Model.query ∉ Z.map (·.2)) (h : Z.Sized) (n : (Z.map (·.2)).Nodup) {fields} :
    let s := slotsAmong (Z.map (·.2)) fields 1; s.2 ++ s.1 = (Z.order (fields.map (·.2)).sum M.rows).map (·.2) := by
  set A := Z.map (·.2); let f (q : ℕ × ℕ) := A.extract q.1 q.2
  have size (q : ℕ × ℕ) : KL.volume (KL.tops ((Z.map (·.1)).extract q.1 q.2)) = Readable.volume (f q) := by
    simp only [f, A, extract_eq_take_drop, ← map_drop, ← map_take]
    exact (Sized.volume fun p m => h p (mem_of_mem_drop (mem_of_mem_take m))).symm
  have tails (j) (le : j ≤ A.length) : (A.take j).tails = ((range (j + 1)).map (·, j)).map f :=
    ext_getElem (by simp [le]) fun i _ _ => by simp [f, extract_eq_take_drop, drop_take]
  have run : (slotsAmong A fields 1).1 = f (slotRun Z.length (fields.map (·.2)).sum M.rows fun q => Readable.volume (f q)) := by
    have l : Z.length = A.length := (length_map _).symm
    simp only [slotsAmong, slotRun, range_succ (n := 1), range_one, flatMap_cons, flatMap_nil, cons_append, nil_append,
      Nat.sub_zero,
      tails _ le_rfl, tails _ (Nat.sub_le _ 1), l, append_nil, ← filter_append, ← map_append]
    have far (q) : M.turned → Model.query ∉ f q := fun a m => u a (mem_of_mem_drop (mem_of_mem_take m))
    rw [filter_map, foldl_map, Function.comp_def]; simp only [and_iff_left (far _)]
    generalize filter _ _ = runs
    have : (runs.map f).head! = f (runs.headD (A.length, A.length)) := by cases runs <;> simp [f]; rfl
    rw [this]; apply foldl_hom f; intro _ _; split <;> rfl
  intro s; have : s.2 = A.diff s.1 := rfl
  simp only [this, s, run, order, size, map_append, map_take, map_drop, extract_eq_take_drop]
  congr 1
  have {i j} (h : i ≤ j) : A.diff (A.extract i j) = A.take i ++ A.drop j := by
    have := diff_middle (split_three A h ▸ n); rw [← split_three A h] at this; convert this
  exact this slotRun_le
def Pairs.digits (Z : Pairs) (base : ℕ) : Pairs :=
  Z.foldr (fun p d => if base ^ (Readable.volume (d.map (·.2)) * p.2.size) < 2 ^ 47 then d ++ [p] else d) []
theorem Pairs.digits_sub {base} : (Z.digits base).Sublist Z.reverse := by
  induction Z with
  | nil => exact .slnil
  | cons p Z ih => rw [digits, foldr_cons, reverse_cons]; split; exacts [ih.append_right _, ih.trans (sublist_append_left ..)]
theorem Pairs.digits_axes {base} : (Z.map (·.2)).foldr (fun x d =>
    if base ^ (Readable.volume d * x.size) < 2 ^ 47 then d ++ [x] else d) [] =
    (Z.digits base).map (·.2) := by
  induction Z with
  | nil => rfl
  | cons p Z ih => rw [map_cons, foldr_cons, ih, digits, digits, foldr_cons]; split <;> simp
theorem Pairs.digits_vars (h : Z.Sized) {T : Tally} (e : T.order = (Z.map (·.1)).reverse) :
    T.digits = (Z.digits T.base).map (·.1) := by
  rw [Tally.digits, e, foldl_reverse]; clear e
  induction Z with
  | nil => rfl
  | cons p Z ih =>
    have s : Sized (digits Z T.base ++ [p]) := fun q m => h q (by
      rcases mem_append.1 m with m | m; exacts [mem_cons_of_mem _ (mem_reverse.1 (digits_sub.subset m)), by simp_all])
    have := s.volume; simp only [map_append, map_cons, map_nil, volume_append, volume_cons, volume_nil, mul_one] at this
    rw [map_cons, foldr_cons, ih fun q m => h q (by simp [m]), ← this, digits, digits, foldr_cons]; split <;> simp

theorem largestDivisor_two {n} : largestDivisor n 2 = if n % 2 = 0 then 2 else 1 := by
  simp [largestDivisor, Nat.findGreatest, Nat.dvd_iff_mod_eq_zero]
theorem largestDivisor_three {n} : largestDivisor n 3 = if n % 3 = 0 then 3 else if n % 2 = 0 then 2 else 1 := by
  simp [largestDivisor, Nat.findGreatest, Nat.dvd_iff_mod_eq_zero]
theorem thirds_sizes {m k} (h : 0 < m) : let b := largestDivisor m 2; let a := largestDivisor (m / b) 2
    (Ten.thirds m k).map (·.top + 1) = [m / b / a, a, b] := by
  simp only [largestDivisor_two, Ten.thirds, map]; split_ifs <;> simp <;> omega
theorem Pairs.sized_zip {vs : List Var} {A : Axes} (h : sizes A = vs.map (·.top + 1)) : Sized (vs.zip A) := by
  induction vs generalizing A <;> cases A <;> simp_all [Sized, sizes]; grind
theorem channel_sizes [D : Ten.Dims] : sizes (axis "part" 2 :: splitAxis "d" (D.width / 2) [2, 2,
    if D.width % 5 = 0 then 5 else 3, 32]) =
    (Ten.channels ++ [Ten.lane]).map (·.top + 1) := by
  obtain ⟨a, -, b⟩ := D.sizes.1
  have c : largestDivisor (D.width / 2) 32 = 32 := largestDivisor_eq (by omega)
  unfold Ten.channels; extract_lets n k
  have d : largestDivisor n (if D.width % 5 = 0 then 5 else 3) = k := by
    split
    · rw [largestDivisor_eq (by omega)]; exact (if_pos (by omega)).symm
    · rw [largestDivisor_three]; exact (if_neg (by omega)).symm
  have e : D.width / 2 / 32 = n := Nat.div_div_eq_div_mul ..
  have p : 0 < k ∧ 0 < n / k := by simp only [k]; split_ifs <;> omega
  simp only [sizes, splitAxis, foldr, c, e, d, mapIdx_cons, mapIdx_nil, map_append, map_cons, map_nil, thirds_sizes p.2, axis,
    Nat.sub_add_cancel p.1]
  rfl
variable [M : Model]
theorem channels_sized : Pairs.Sized ((Ten.channels ++ [Ten.lane]).zip channels) := Pairs.sized_zip channel_sizes
theorem entries_sized [S : Short] : Pairs.Sized ((Ten.entries ++ [Ten.lane]).zip keyAxes) := Pairs.sized_zip <| by
  rw [keyAxes, S.heads, Ten.entries, map_append, map_append, thirds_sizes Ten.Dims.sizes.2.2.1.1]; rfl
end Readable.Direct
