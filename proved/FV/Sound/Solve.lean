-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Solve.lean is sound. -/
import FV.Lower.Solve
import FV.Sound.Job
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}

namespace Solve
open Finset Function
variable {j : Job} {v : Var} {a b : Lin} {e e' : Env} {l : List ℤ}

/-! ## A job's summand -/

noncomputable def summand (R : Base) (ν : Values) (j : Job) (l : List ℤ) (e : Env) : (R.on ν).K :=
  j.coef * if j.out.map (·.val e) = l then product R ν j.fs e else 0

theorem val_eq : j.val R ν l = sumOver j.vars (summand R ν j l) fun _ => 0 := (KL.sumOver_mul ..).symm

/-- The sum over v comes last. -/
theorem val_last (h : v ∈ j.vars) :
    j.val R ν l = sumOver (j.vars.erase v) (fun e => ∑ i ∈ range (v.top + 1), summand R ν j l (update e v i)) fun _ => 0 := by
  rw [val_eq, KL.sumOver_perm _ ((List.perm_cons_erase h).trans (List.perm_append_singleton ..).symm), KL.sumOver_append]; rfl

theorem lt_fresh (h : v ∈ j.vars ++ j.out.flatMap Lin.vars ++ j.fs.flatMap Fac.vars) : v.name < j.fresh := by
  unfold Job.fresh
  generalize j.vars ++ _ ++ _ = vs at h
  induction vs using List.reverseRecOn with
  | nil => cases h
  | append_singleton vs u ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, lt_max_iff]
    exact (List.mem_append.1 h).imp ih fun h => by simp [List.mem_singleton.1 h]

/-- Fresh variables aren't read. -/
theorem summand_congr (h : ∀ u : Var, u.name < j.fresh → e u = e' u) : summand R ν j l e = summand R ν j l e' := by
  have out : j.out.map (·.val e) = j.out.map (·.val e') := List.map_congr_left fun a ha => Lin.val_congr fun u hu =>
    h u (lt_fresh (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hu⟩))))
  rw [summand, summand, out, product_congr fun f hf u hu => h u (lt_fresh (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hu⟩)))]

theorem val_update (a : Lin) (v i) : a.val (update e v i) = (a.without v).val e + a.weight v * i := by
  rw [a.val_without v, update_self]
  exact congrArg (· + _) (Lin.val_congr fun u hu => update_of_ne (ne_of_mem_of_not_mem hu (a.not_mem_without v)) ..)

theorem summand_change {new} {i : ℕ} (h : b.val e = i) : summand R ν (change j v new b) l e = summand R ν j l (update e v i) := by
  have (a : Lin) : (a.subst v b).val e = a.val (update e v i) := by rw [Lin.val_subst, val_update, h]
  simp only [summand, change, product, Fac.val, List.map_map, comp_def, this]

theorem summand_given {n} : summand R ν (given j n a) l e = if 0 ≤ a.val e ∧ a.val e < n then summand R ν j l e else 0 := by
  by_cases h : 0 ≤ a.val e ∧ a.val e < n <;>
    simp only [summand, given, product_append, product_cons, product_nil, Fac.val_within, h, and_self, if_true, if_false, mul_one, mul_zero, ite_self]

theorem summand_tie : summand R ν (given j 1 a) l e = if a.val e = 0 then summand R ν j l e else 0 :=
  summand_given.trans (if_congr (by omega) rfl rfl)

/-! ## Blocks -/

/-- Variables with one value needn't be summed over. -/
theorem sumOver_filter {K : Type} [AddCommMonoid K] (f : Env → K) (vs : List Var) (he : Ok e) : sumOver (vs.filter (·.top ≠ 0)) f e = sumOver vs f e := by
  induction vs generalizing e with
  | nil => rfl
  | cons v vs ih =>
    by_cases z : v.top = 0
    · have : update e v 0 = e := update_eq_self_iff.2 (by have := he v; omega)
      rw [List.filter_cons_of_neg (by simpa), KL.sumOver_cons, z, sum_range_one, this, ih he]
    · rw [List.filter_cons_of_pos (by simpa)]
      exact sum_congr rfl fun i hi => ih (he.update (Nat.le_of_lt_succ (mem_range.1 hi)))

theorem sum_rows {A : Type} [AddCommMonoid A] (f : ℕ → A) (first K m : ℕ) :
    ∑ x ∈ range m, ∑ y ∈ range K, f (first + x * K + y) = ∑ i ∈ Ico first (first + m * K), f i := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]; simp only [add_assoc]

theorem block_val {first m K} (h : m * K ≠ 0) : (block j v first m K).val R ν l =
    sumOver (j.vars.erase v) (fun e => ∑ i ∈ Ico first (first + m * K), summand R ν j l (update e v i)) fun _ => 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (left_ne_zero_of_mul h)
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (right_ne_zero_of_mul h)
  refine val_eq.trans ((KL.sumOver_append ..).trans (KL.sumOver_congr _ ok_zero fun e he _ => ?_))
  rw [sumOver_filter _ _ he, ← sum_rows]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have ok : Ok (update (update e ⟨m, j.fresh⟩ x) ⟨K, j.fresh + 1⟩ y) :=
    (he.update (Nat.le_of_lt_succ (mem_range.1 hx))).update (Nat.le_of_lt_succ (mem_range.1 hy))
  refine (summand_change (i := first + x * (K + 1) + y) ((Lin.val_of ok ..).trans ?_)).trans (summand_congr fun u old => ?_)
  · simp; ring
  · have : u ≠ ⟨m, j.fresh⟩ ∧ u ≠ ⟨K, j.fresh + 1⟩ := by constructor <;> rintro rfl <;> simp at old
    simp [update_apply, this]

theorem blocks_ok : ∀ {sizes first}, (blocks j v first sizes).Post ν fun js => ∀ l,
    total R ν js l = sumOver (j.vars.erase v) (fun e => ∑ i ∈ Ico first (v.top + 1), summand R ν j l (update e v i)) fun _ => 0
  | [], first => by
    mb need_ok => _ rfl
    exact .pure (by simp)
  | (m, K) :: sizes, first => by
    mb need_ok => _ room
    mb blocks_ok => js rest
    refine .pure fun l => ?_
    split_ifs with empty
    · rw [rest, empty, add_zero]
    · simp only [total_cons, Pi.add_apply, block_val empty, rest, ← KL.sumOver_add, sum_Ico_consecutive _ (Nat.le_add_right ..) room]

theorem inBlocks_ok {sizes} : (inBlocks v sizes).Sound R ν := fun _ => .ite (fun _ => .pure (by simp)) fun _ =>
  need_ok.bind fun _ mem => blocks_ok.mono fun _ h => funext fun l => by rw [h, val_last mem, range_eq_Ico]
end Solve

theorem cutAt_ok {v points} : (cutAt v points).Sound R ν := Solve.inBlocks_ok
theorem splitBy_ok {v K c} : (splitBy v K c).Sound R ν := Solve.inBlocks_ok

/-! ## Conditions -/

namespace Solve
open Finset Function
variable {j : Job} {v : Var} {a : Lin} {e : Env} {l : List ℤ}

theorem given_val {n} : (given j n a).val R ν l = sumOver j.vars (summand R ν (given j n a) l) fun _ => 0 := val_eq

theorem val_digits (a : Lin) (B : ℤ) (e) : a.val e = (low a B).val e + B * (high a B).val e := by
  obtain ⟨c, ms⟩ := a
  simp only [Lin.val, low, high, zero_add, add_assoc, add_right_inj]
  induction ms with
  | nil => simp
  | cons m ms ih =>
    by_cases h : m.1 % B = 0
    · rw [List.filter_cons_of_neg (by simp only [h]; decide), List.filter_cons_of_pos (by simp only [h]; decide)]
      simp only [List.map_cons, List.sum_cons, ih]
      linear_combination -(e m.2 : ℤ) * Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
    · rw [List.filter_cons_of_pos (by exact decide_eq_true h), List.filter_cons_of_neg (by rwa [decide_eq_true_eq])]
      simp only [List.map_cons, List.sum_cons, ih, add_assoc]

theorem mem_carries {B k : ℤ} (he : Ok e) (pos : 0 < B) (h : a.val e = k * B) : ∃ i < (carries a B).2, (carries a B).1 + i = k := by
  have : k ≤ a.hi / B := Int.le_ediv_of_mul_le pos (h ▸ a.le_hi he)
  have : -k ≤ -a.lo / B := Int.le_ediv_of_mul_le pos (by linarith [a.lo_le he])
  refine ⟨(k + -a.lo / B).toNat, ?_, ?_⟩ <;> simp only [carries] <;> omega

/-- If a tie holds, then just one carry fits it, and otherwise none. -/
theorem summand_digits {B : ℤ} (he : Ok e) (pos : 0 < B) : let ks := carries (low a B) B
    ∑ i ∈ range ks.2, summand R ν (given (given j 1 ((low a B).add ⟨ks.1 + i, []⟩ (-B))) 1 ((high a B).add ⟨ks.1 + i, []⟩)) l e =
      summand R ν (given j 1 a) l e := by
  simp only [summand_tie, Lin.val_add, Lin.val_const, val_digits a B, one_mul, ← ite_and]
  split_ifs with tie
  · obtain ⟨i, lt, carry⟩ := mem_carries (a := low a B) (k := -(high a B).val e) he pos (by linarith)
    rw [sum_eq_single_of_mem i (mem_range.2 lt) fun _ _ _ => if_neg fun h => by have := h.1; omega, carry]
    exact if_pos ⟨by ring, by linarith⟩
  · exact sum_eq_zero fun i _ => if_neg fun h => tie (by linear_combination B * h.1 + h.2)

theorem Rule.use_ok {n} : ∀ rule : Rule, (rule.use j n a).Post ν fun js => total R ν js = (given j n a).val R ν
  | .kill => by
    mb need_ok => _ never
    refine .pure (funext fun l => (given_val.trans (KL.sumOver_eq_zero _ ok_zero fun e he _ => ?_)).symm)
    exact summand_given.trans (if_neg (by have := a.lo_le he; have := a.le_hi he; omega))
  | .drop => by
    mb need_ok => _ always
    refine .pure (funext fun l => ?_)
    rw [total_cons, total_nil, add_zero, given_val, val_eq]
    exact KL.sumOver_congr _ ok_zero fun e he _ => (summand_given.trans (if_pos (by have := a.lo_le he; have := a.le_hi he; omega))).symm
  | .digits B => by
    mb need_ok => _ ⟨rfl, pos⟩
    refine .pure (funext fun l => ?_)
    rw [given_val, ← KL.sumOver_congr _ ok_zero fun e he _ => summand_digits he pos, KL.sumOver_sum, total, List.map_map]
    exact sum_congr (s₁ := range _) rfl fun i _ => val_eq
  | .isolate v => by
    mb need_ok => _ ⟨rfl, mem, unit⟩
    refine .pure (funext fun l => ?_)
    rw [total_cons, total_nil, add_zero, given_val, val_last (j := given j 1 a) mem]
    refine (KL.sumOver_append ..).trans (KL.sumOver_ext _ _ fun e _ => summand_given.trans ?_)
    generalize hb : Lin.add ⟨0, []⟩ (a.without v) (-a.weight v) = b
    have tie (i : ℕ) : a.val (update e v i) = 0 ↔ b.val e = i := by
      rw [val_update, ← hb, Lin.val_add, Lin.val_const]; rcases unit with u | u <;> rw [u] <;> omega
    simp only [summand_tie, tie]
    split_ifs with fits
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le fits.1
      simp only [hi, Nat.cast_inj, sum_ite_eq, summand_change hi]
      exact (if_pos (mem_range.2 (by omega))).symm
    · exact (sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; omega)).symm
  | .cut .. => cutAt_ok _
  | .split .. => splitBy_ok _
  | .stuck => .throw

theorem given_eraseIdx {i n} (h : j.fs[i]? = some (.within n a)) : (given { j with fs := j.fs.eraseIdx i } n a).val R ν = j.val R ν := by
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.1 h
  exact Job.val_factors fun e _ => product_perm ((List.perm_append_singleton ..).trans (same ▸ List.getElem_cons_eraseIdx_perm lt))

theorem run_ok : ∀ fuel, (run fuel).Sound R ν
  | 0, _ => .throw
  | fuel + 1, j => by
    unfold run
    split
    · exact .pure (by simp)
    split
    · mb Rule.use_ok (R := R) _ => js same
      exact ((run_ok fuel).all js).mono fun _ h => h.trans (same.trans (given_eraseIdx ‹_›))
    · exact .throw
end Solve

theorem solve_ok : solve.Sound R ν := Solve.run_ok _
end FV.Low
