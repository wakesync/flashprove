-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The basic facts about affine forms, factors, jobs and passes. KL/Sums.lean has those about sumOver. -/
import FV.Lower.Job
import KL.Algebra
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values} {e e' : Env}

theorem ok_zero : Ok fun _ => 0 := fun _ => Nat.zero_le _

namespace Lin
@[simp] theorem val_const (c) : val ⟨c, []⟩ e = c := by simp [val]
theorem sum_put (m v) : ∀ l, ((put m v l).map fun x => x.1 * (e x.2 : ℤ)).sum = m * e v + (l.map fun x => x.1 * (e x.2 : ℤ)).sum
  | [] => by simp [put]
  | x :: l => by
    unfold put; split_ifs with a b
    · subst a; simp only [List.map_cons, List.sum_cons, ← add_assoc, ← add_mul, b, zero_mul, zero_add]
    · subst a; simp only [List.map_cons, List.sum_cons]; ring
    · rfl
    · simp only [List.map_cons, List.sum_cons, sum_put m v l]; ring
theorem val_of (h : Ok e) (c ms) : (of c ms).val e = c + (ms.map fun m => m.1 * (e m.2 : ℤ)).sum := by
  simp only [val, of, add_right_inj]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with z
    · rcases z with z | z
      · simp [ih, z]
      · simp [ih, show e m.2 = 0 from Nat.le_zero.1 (z ▸ h m.2)]
    · rw [sum_put, ih]
theorem val_var (h : Ok e) (v m c) : (var v m c).val e = c + m * e v := by simp [var, val_of h]
theorem val_ofAff (h : Ok e) (a) : (ofAff a).val e = a.val e := by simp [ofAff, val_of h, KL.Aff.val, Function.comp_def]
theorem val_radix (h : Ok e) (vs) : (radix vs).val e = KL.flat (KL.tops vs) (vs.map e) := by
  rw [radix, val_ofAff h, Nat.cast_inj]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have : (KL.radix vs).c = 0 := by cases vs <;> rfl
    simp only [KL.Aff.val, this, zero_add] at ih
    simp [KL.radix, KL.Aff.val, KL.flat, KL.tops, ih, mul_comm]
@[simp] theorem val_add (a b k) : (add a b k).val e = a.val e + k * b.val e := by
  have (l : List (ℤ × Var)) : ((l.foldr (fun m l => put (k * m.1) m.2 l) a.ms).map fun x => x.1 * (e x.2 : ℤ)).sum =
      (a.ms.map fun x => x.1 * (e x.2 : ℤ)).sum + k * (l.map fun x => x.1 * (e x.2 : ℤ)).sum := by
    induction l with
    | nil => simp
    | cons m l ih => simp only [List.foldr_cons, sum_put, ih, List.map_cons, List.sum_cons]; ring
  simp only [add, val]; split_ifs with z
  · simp [z]
  · rw [this]; ring
theorem val_without (a : Lin) (v) : a.val e = (a.without v).val e + a.weight v * e v := by
  obtain ⟨c, ms⟩ := a
  simp only [val, without, weight, add_assoc, add_right_inj]
  induction ms with
  | nil => simp
  | cons m ms ih => by_cases h : m.2 = v <;> simp only [List.map_cons, List.sum_cons, ih] <;> simp [h] <;> ring
theorem not_mem_without (a : Lin) (v) : v ∉ (a.without v).vars := by simp [vars, without]
theorem val_subst (a : Lin) (v b) : (a.subst v b).val e = (a.without v).val e + a.weight v * b.val e := by
  simp only [subst]; split_ifs with z
  · simp [a.val_without v, z]
  · simp
theorem val_congr {a : Lin} (h : ∀ v ∈ a.vars, e v = e' v) : a.val e = a.val e' :=
  congrArg (a.c + List.sum ·) (List.map_congr_left fun m hm => by rw [h _ (List.mem_map_of_mem hm)])
theorem lo_le (h : Ok e) (a : Lin) : a.lo ≤ a.val e := add_le_add le_rfl <| List.sum_le_sum fun m _ => by
  have : (e m.2 : ℤ) ≤ m.2.top := by exact_mod_cast h m.2
  rcases le_total m.1 0 with z | z <;> simp only [min_eq_left, min_eq_right, z] <;> nlinarith [Int.natCast_nonneg (e m.2)]
theorem le_hi (h : Ok e) (a : Lin) : a.val e ≤ a.hi := add_le_add le_rfl <| List.sum_le_sum fun m _ => by
  have : (e m.2 : ℤ) ≤ m.2.top := by exact_mod_cast h m.2
  rcases le_total m.1 0 with z | z <;> simp only [max_eq_left, max_eq_right, z] <;> nlinarith [Int.natCast_nonneg (e m.2)]
end Lin

@[simp] theorem Fac.val_table (r x) : (Fac.table r x).val R ν e = (ν r).tab (R.on ν) (x.val e).toNat := rfl
@[simp] theorem Fac.val_within (n x) : (Fac.within n x).val R ν e = if 0 ≤ x.val e ∧ x.val e < n then 1 else 0 := rfl
@[simp] theorem Fac.val_tie (x y) : (Fac.tie x y).val R ν e = if x.val e = y.val e then 1 else 0 := by
  rw [Fac.tie, Fac.val_within, Lin.val_add]; exact if_congr (by omega) rfl rfl
theorem Fac.val_congr {f : Fac} (h : ∀ v ∈ f.vars, e v = e' v) : f.val R ν e = f.val R ν e' :=
  congrArg (f.kind.val R ν) (List.map_congr_left fun a ha => Lin.val_congr fun v hv => h v (List.mem_flatMap.2 ⟨a, ha, hv⟩))
@[simp] theorem product_nil : product R ν [] e = 1 := rfl
@[simp] theorem product_cons (f fs) : product R ν (f :: fs) e = f.val R ν e * product R ν fs e := rfl
@[simp] theorem product_append (a b) : product R ν (a ++ b) e = product R ν a e * product R ν b e := by simp [product]
theorem product_perm {a b} (h : List.Perm a b) : product R ν a e = product R ν b e := (h.map _).prod_eq
theorem product_congr {fs : List Fac} (h : ∀ f ∈ fs, ∀ v ∈ f.vars, e v = e' v) : product R ν fs e = product R ν fs e' :=
  congrArg List.prod (List.map_congr_left fun f hf => Fac.val_congr (h f hf))

@[simp] theorem total_nil : total R ν [] = 0 := rfl
@[simp] theorem total_cons (j js) : total R ν (j :: js) = j.val R ν + total R ν js := rfl
@[simp] theorem total_append (a b) : total R ν (a ++ b) = total R ν a + total R ν b := funext fun _ => by simp [total]

/-- Other factors with the same product. -/
theorem Job.val_factors {j : Job} {fs} (h : ∀ e, Ok e → product R ν fs e = product R ν j.fs e) : { j with fs }.val R ν = j.val R ν :=
  funext fun _ => congrArg _ (KL.sumOver_congr _ ok_zero fun e he _ => by simp only [h e he])

theorem Job.summed_ok {j : Job} {gone on new off} (parts : j.fs.Perm (on ++ off))
    (h : ∀ e, Ok e → product R ν new e = sumOver gone (product R ν on) e) : (j.summed gone new off).Post ν fun k => k.val R ν = j.val R ν := by
  mb need_ok => _ ⟨nodup, nodup', own⟩
  refine .pure (funext fun l => congrArg ((j.coef : (R.on ν).K) * ·) ?_)
  have order : j.vars.Perm (j.vars.filter (· ∉ gone) ++ gone) := by
    refine (List.perm_ext_iff_of_nodup nodup ((nodup.filter _).append nodup' ?_)).2 fun v => ?_
    · intro v a b; simp [b] at a
    · by_cases g : v ∈ gone <;> simp [g, own v]
  rw [KL.sumOver_perm _ order, KL.sumOver_append]
  refine KL.sumOver_congr _ ok_zero fun e he _ => ?_
  dsimp only
  rw [product_append, h e he, mul_comm, ← ite_zero_mul, ← KL.sumOver_mul]
  refine KL.sumOver_ext _ _ fun e' same => ?_
  have out : j.out.map (·.val e') = j.out.map (·.val e) :=
    List.map_congr_left fun a ha => Lin.val_congr fun v hv => same v fun g => (own v g).2.1 a ha hv
  rw [out, product_perm parts, product_append, ite_zero_mul, mul_comm,
    product_congr (fs := off) (e := e') (e' := e) fun f hf v hv => same v fun g => (own v g).2.2 f hf hv]

theorem Pass.Sound.all {p : Pass} (h : p.Sound R ν) (js) : (p.all js).Post ν fun ks => total R ν ks = total R ν js := by
  refine .map ((M.Post.mapM fun j _ => h j).mono fun ks each => ?_)
  induction each with
  | nil => rfl
  | cons a _ ih => simp [a, ih]
theorem Pass.Sound.andThen {p q : Pass} (h : p.Sound R ν) (g : q.Sound R ν) : (p.andThen q).Sound R ν := fun j =>
  (h j).bind fun js same => same ▸ g.all js

theorem level_eq (v : KL.E) (l) : level v l = KL.Bin.level v l := by induction l <;> simp [level, KL.Bin.level, *]
theorem basis_eq (x) (v : KL.E) : basis 0 32 x v = KL.Bin.basis x v := by simp only [basis, KL.Bin.basis, zero_add, level_eq]
end FV.Low
