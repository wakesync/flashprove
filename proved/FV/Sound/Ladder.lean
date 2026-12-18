-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Ladder.lean is sound. -/
import FV.Lower.Ladder
import FV.Sound.Fuse
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}

namespace Ladder
open Solve Function
variable {j : Job}

theorem halves_ok {s f} : (halves s f).Post ν fun fs => ∀ e, Ok e → product R ν fs e = f.val R ν e := by
  unfold halves; split; swap; exact .throw
  rename_i bits x
  mb need_ok => _ ⟨lo, hi, up⟩
  refine .pure fun e he => ?_
  have sum := Tables.low_high (e := e) x (2 ^ s)
  replace lo := lo.trans (Lin.lo_le he _); replace hi := (Lin.le_hi he _).trans_lt hi; replace up := up.trans (Lin.lo_le he _)
  simp only [product_cons, product_nil, mul_one, Fac.val, Kind.val, List.map_cons, List.map_nil, List.getD_cons_zero, sum, List.map_map]
  generalize (Tables.low x (2 ^ s)).val e = a at *; generalize (Tables.high x (2 ^ s)).val e = b at *
  lift a to ℕ using lo; lift b to ℕ using up
  rw [show ((a : ℤ) + 2 ^ s * b) = (2 ^ s * b + a : ℕ) by push_cast; ring]
  simp only [Int.toNat_natCast, Nat.testBit_two_pow_mul_add b (show a < 2 ^ s by exact_mod_cast hi)]
  induction bits with
  | nil => simp
  | cons c bits ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    by_cases h : c.1 < s
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h), List.map_cons, List.prod_cons, mul_left_comm, if_pos h]
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h), List.map_cons, List.prod_cons, mul_assoc, if_neg h]; rfl

theorem named_val {place : Lin} {t} {top : ℕ} (lo : 0 ≤ place.lo) (hi : place.hi ≤ top) (new : ⟨top, j.fresh⟩ ∉ place.vars) : (named j place t ⟨top, j.fresh⟩).val R ν = j.val R ν := by
  unfold named; split; rfl
  rename_i f fs same
  funext l
  rw [val_eq, val_eq, KL.sumOver_append]
  refine KL.sumOver_congr _ ok_zero fun e he _ => ?_
  obtain ⟨i, at_i⟩ := Int.eq_ofNat_of_zero_le (lo.trans (Lin.lo_le he place))
  have stays (k) : place.val (update e ⟨top, j.fresh⟩ k) = i := at_i ▸ Lin.val_congr fun v hv => update_of_ne (ne_of_mem_of_not_mem hv new) ..
  have own (k) : Lin.val ⟨0, [(1, ⟨top, j.fresh⟩)]⟩ (update e ⟨top, j.fresh⟩ k) = k := by simp [Lin.val]
  simp only [KL.sumOver_cons, KL.sumOver_nil]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by have := (Lin.le_hi he place).trans hi; omega)) fun k _ ne => by
    simp [summand, stays, own, ne.symm]]
  rw [summand_congr (j := j) (e := e) (e' := update e ⟨top, j.fresh⟩ i) fun u lt => (update_of_ne (fun h => by simp [h] at lt) ..).symm]
  simp only [summand, same, product_cons, Fac.val_tie, stays, own, if_true, one_mul]
  simp [Fac.val, comp_def, stays, own]

theorem merge_ok {gone place t top} : (merge R j gone place t top).Post ν fun k => k.val R ν = j.val R ν := by
  unfold merge; extract_lets y k
  mb need_ok => _ ⟨lo, hi, new, stays, some⟩
  mb scattered_ok => r table
  have head : k.fs = .tie place ⟨0, [(1, y)]⟩ :: k.fs.tail := by simp only [k, named]; split; exacts [absurd ‹_› some, rfl]
  refine (Job.summed_ok (R := R) (.trans (.of_eq head) ((List.filter_append_perm (reads gone) _).symm.cons _) : k.fs.Perm ((_ :: _) ++ _)) fun e he => ?_).bind fun m same => .pure ?_
  · have own (e : Env) : Lin.val ⟨0, [(1, y)]⟩ e = e y := by simp [Lin.val]
    rw [product_cons, product_nil, mul_one, Fac.val_table, Lin.val_add, Lin.val_radix he, own, add_comm, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast,
      table e he _ (Nat.lt_succ_of_le (he y))]
    exact KL.sumOver_ext _ _ fun a agree => by rw [product_cons, Fac.val_tie, own, agree y stays, ite_zero_mul, one_mul]
  · refine (Job.val_factors fun e _ => product_perm ?_).trans (same.trans (named_val lo hi new))
    rw [← List.drop_one]; exact List.perm_append_comm.trans (.of_eq (List.take_append_drop ..))

theorem summed_ok {gone} : (summed R j gone).Post ν fun k => k.val R ν = j.val R ν := by
  mb Contract.reduce_ok => q hq
  mb need_ok => _ none
  exact Job.summed_ok (List.filter_append_perm ..).symm fun e he => by rw [← hq e he, none, KL.sumOver_nil]

/-- Each factor gives way to others. -/
theorem each_ok {g : Fac × ℕ → M (List Fac)} (h : ∀ q, (g q).Post ν fun fs => ∀ e, Ok e → product R ν fs e = q.1.val R ν e) :
    (j.fs.zipIdx.mapM g).Post ν fun l => ∀ e, Ok e → product R ν l.flatten e = product R ν j.fs e :=
  (M.Post.mapM fun q _ => h q).mono fun l all e he => by
    rw [Tables.product_flatten, Tables.map_eq all (f := fun q => q.1.val R ν e) fun _ _ x => x e he, product]
    conv_rhs => rw [← List.zipIdx_map_fst 0 j.fs, List.map_map]
    rfl

theorem product_bits (e : Env) : ∀ fs : List Fac, product R ν (fs.filter fun f => !(f.kind matches .eq [])) e = product R ν fs e
  | [] => rfl
  | ⟨kind, args⟩ :: fs => by
    rw [List.filter_cons]; split
    · rename_i same; cases same; exact (product_bits e fs).trans (one_mul _).symm
    · exact congrArg (_ * ·) (product_bits e fs)

theorem one {k : Job} (h : k.val R ν = j.val R ν) : (pure [k] : M _).Post ν fun js => total R ν js = j.val R ν := .pure (by simpa using h)

theorem Act.use_ok : ∀ act : Act, (act.use R).Sound R ν
  | .first _, _ => one (Job.val_factors fun _ _ => product_perm (List.perm_append_comm.trans (.of_eq (List.take_append_drop ..))))
  | .halves .., _ => (each_ok fun _ => .ite (fun _ => halves_ok) fun _ => .pure (by simp)).bind fun _ h =>
    one (Job.val_factors fun e he => (product_bits e _).trans (h e he))
  | .tables .., _ => (each_ok fun _ => .ite (fun _ => Tables.tabulate_ok) fun _ => .pure (by simp)).bind fun _ h => one (Job.val_factors h)
  | .split .., j => splitBy_ok j
  | .solve .., j => by
    rw [Act.use]; split; swap; exact .throw
    exact (Rule.use_ok _).mono fun _ h => h.trans (given_eraseIdx ‹_›)
  | .fuse .., _ => (Fuse.joined_ok.bind fun _ h => Fuse.fused_ok.mono fun _ g => g.trans h).bind fun _ => one
  | .merge .., _ => merge_ok.bind fun _ => one
  | .sum _, _ => summed_ok.bind fun _ => one

theorem follow_ok {σ : Type} {choose : σ → Job → Option (Act × σ)} : ∀ fuel state, (follow R choose fuel state).Sound R ν
  | 0, _, _ => one rfl
  | fuel + 1, _, j => by
    rw [follow]; split; exact one rfl
    exact (Act.use_ok _).andThen (follow_ok fuel _) j
end Ladder

theorem untied_ok : (untied R).Sound R ν := fun j => .ite (fun _ => Fuse.easy_ok _ j) fun _ => solveFused_ok j
theorem ladder_ok {many} : (ladder R many).Sound R ν := fun j => .tryCatch (Ladder.follow_ok _ _ j) fun _ => Ladder.one rfl
end FV.Low
