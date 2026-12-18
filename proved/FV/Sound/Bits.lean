-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Bits.lean is sound. -/
import FV.Lower.Bits
import FV.Sound.Contract
import FV.Sound.Solve
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}

namespace Bits
open Finset (range)
open Function (update)
variable {e : Env} {j : Job} {off on rest : List Fac} {gone : List Var}

theorem divide_perm {α : Type} : ∀ (mask : List Bool) (l : List α), l.Perm ((divide mask l).1 ++ (divide mask l).2)
  | [], l => by simp [divide]
  | _ :: _, [] => by simp [divide]
  | true :: mask, a :: l => (divide_perm mask l).cons a
  | false :: mask, a :: l => ((divide_perm mask l).cons a).trans List.perm_middle.symm
theorem Same.val {a b : Lin} (h : Same a b) (he : Ok e) : a.val e = b.val e := by
  have lo := Lin.lo_le he (a.add b (-1)); have hi := Lin.le_hi he (a.add b (-1))
  rw [Lin.val_add] at lo hi; omega
theorem val_update {a : Lin} {v} (h : v ∉ a.vars) (i) : a.val (update e v i) = a.val e :=
  Lin.val_congr fun u hu => Function.update_of_ne (by rintro rfl; exact h hu) ..
theorem Rows.Fit.index {r : Rows} (h : r.Fit gone) (he : Ok e) :
    ∃ i < r.count, ∀ e' : Env, (∀ v ∉ gone, e' v = e v) → r.index.val e' = i := by
  have := Lin.lo_le he r.index; have := Lin.le_hi he r.index; obtain ⟨_, _, own⟩ := h
  exact ⟨(r.index.val e).toNat, by omega, fun e' same => (Lin.val_congr fun v hv => same v (own v hv)).trans (by omega)⟩

theorem lookup_ok {bytes size row value y r own a} (parts : j.fs.Perm (⟨.byte bytes size, [row, value]⟩ :: ⟨.table r own, [a]⟩ :: off)) :
    (lookup j bytes size row value y r a off).Post ν fun k => k.val R ν = j.val R ν := by
  mb need_ok => _ ⟨same, rfl, free, step, least⟩
  refine Job.summed_ok (on := [_, _]) parts fun e he => ?_
  have lt := Nat.mod_lt ((ν bytes).byte (row.val e).toNat) y.top.succ_pos
  have hot (i) (hi : i < y.top + 1) : (value.val (update e y i)).toNat = i := by
    have ok := he.update (Nat.le_of_lt_succ hi); simp [same.val ok, Lin.val_var ok]
  rw [KL.sumOver_cons, Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 lt)]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le step
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (least.trans (Lin.lo_le he _))
    have this (i : ℕ) : (a.val (update e y i)).toNat = x + m * i := by
      rw [a.val_without y, val_update (a.not_mem_without y), hm, hx, Function.update_self]; rfl
    simp [Fac.val, Kind.val, hot _ lt, val_update free, this, hm, hx]
  · intro i hi other
    simp [Fac.val, Kind.val, hot i (Finset.mem_range.1 hi), val_update free, other]

theorem gathered_ok {bytes size row value others} (parts : j.fs.Perm (⟨.byte bytes size, [row, value]⟩ :: (on ++ off))) :
    (gathered R j bytes size row value gone others on off).Post ν fun k => k.val R ν = j.val R ν := by
  mb need_ok => _ ⟨pos, least, free⟩
  mb scattered_ok => r table
  refine Job.summed_ok (on := _ :: on) parts fun e he => ?_
  refine .trans ?_ ((table e he _ (Nat.mod_lt ((ν bytes).byte (row.val e).toNat) pos)).trans (KL.sumOver_congr _ he fun e' he' same => ?_))
  · simp [Fac.val, Kind.val, Lin.val_radix he, Int.toNat_mul]
  · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (least.trans (Lin.lo_le he' _))
    have : row.val e' = row.val e := Lin.val_congr fun v hv => same v (free v hv)
    simp only [hy, Nat.cast_inj]
    simp [Fac.val, Kind.val, hy, this]

theorem picked_ok {r bytes step size x row v start rows} (parts : j.fs = ⟨.gather r bytes step size, [x, row]⟩ :: off) :
    (picked R j r bytes step size x row v start rows off).Post ν fun k => k.val R ν = j.val R ν := by
  mb need_ok => _ ⟨odd, rfl, place, byte, fit⟩
  mb emit_ok => sums table
  replace table : ν sums = Op.Bits.picksIn (R.on ν) (ν bytes) (ν r) rows.first rows.stride rows.count (v.top + 1) size start := by
    cases R <;> cases odd <;> exact table
  refine Job.summed_ok (on := [_]) (.of_eq parts) fun e he => ?_
  obtain ⟨i, lt, index⟩ := fit.index he
  rw [product_cons, product_nil, mul_one, Fac.val_table, index e fun _ _ => rfl, Int.toNat_natCast, table, Op.Bits.picksIn, Val.tab_table _ lt, KL.sumOver_cons]
  refine Finset.sum_congr rfl fun k hk => ?_
  have ok := he.update (Finset.mem_range_succ_iff.1 hk)
  have hx : (x.val (update e v k)).toNat = start + size * k := by rw [place.val ok, Lin.val_var ok, Function.update_self]; rfl
  have hr : row.val (update e v k) = (rows.first + rows.stride * i + k : ℕ) := by
    simp [byte.val ok, Rows.start, Lin.val_var ok, index (update e v k) fun u hu => Function.update_of_ne (by simpa using hu) ..]
  simp only [KL.sumOver_nil, product_cons, product_nil, mul_one, Fac.val, Kind.val, List.map, List.getD_cons_zero, List.getD_cons_succ, hx, hr, Int.toNat_natCast, one_mul, Val.tab_F]

theorem weigh_ok {bytes a low len rows} (parts : j.fs.Perm (⟨.bit bytes, [a]⟩ :: (on ++ off))) :
    (weigh j bytes a low len gone rows on off).Post ν fun k => k.val .F ν = j.val .F ν := by
  mb need_ok => _ ⟨place, least, most, fit⟩
  mb scattered_ok => w weights
  mb emit_ok => sums (table : _ = Op.Bits.weigh (ν bytes) (ν w) rows.first rows.stride rows.count len)
  refine Job.summed_ok (on := _ :: on) parts fun e he => ?_
  obtain ⟨i, lt, index⟩ := fit.index he
  rw [product_cons, product_nil, mul_one, Fac.val_table, index e fun _ _ => rfl, Int.toNat_natCast, table, Op.Bits.weigh, Val.tab_table _ lt]
  let bit (b : ℕ) : Z := ((ν bytes).bit (8 * (rows.first + rows.stride * i) + b) : ℕ)
  calc _ = ∑ b ∈ range (8 * len), sumOver gone (fun e => bit b * if low.val e = b then product .F ν on e else 0) e :=
        Finset.sum_congr rfl fun b hb => by
          rw [KL.sumOver_mul]
          exact congrArg (bit b * ·) (.trans (by simp [KL.flat, KL.tops]) (weights e he b (Finset.mem_range.1 hb)))
    _ = _ := ?_
  rw [← KL.sumOver_sum]
  refine KL.sumOver_congr _ he fun e' he' same => ?_
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (least.trans (Lin.lo_le he' _))
  have small : b < 8 * len := by have := Lin.le_hi he' low; omega
  have ha : a.val e' = (8 * (rows.first + rows.stride * i) + b : ℕ) := by simp [place.val he', Rows.start, index e' same, hb, add_comm]
  have : Fac.val .F ν ⟨.bit bytes, [a]⟩ e' = bit b := by simp only [Fac.val, Kind.val, List.map, List.getD_cons_zero, ha, Int.toNat_natCast, bit]
  simp [hb, small, this]

theorem spread_ok {bytes a} (parts : j.fs.Perm (⟨.bit bytes, [a]⟩ :: off)) : (spread R j bytes a off).Post ν fun k => k.val R ν = j.val R ν := by
  mb need_ok => _ least
  mb emit_ok => r table
  replace table : ν r = Op.Bits.spread (R.on ν) (ν bytes) a.lo.toNat ((a.hi - a.lo).toNat + 1) := by cases R <;> exact table
  refine Job.summed_ok (on := [_]) parts fun e he => ?_
  have := Lin.lo_le he a; have := Lin.le_hi he a
  simp only [KL.sumOver_nil, product_cons, Fac.val_table, Lin.val_add, Lin.val_const]
  rw [table, Op.Bits.spread, Val.tab_table _ (by omega), show a.lo.toNat + _ = (a.val e).toNat by omega]; rfl

theorem tryPicks_ok : (tryPicks R j).Post ν fun k => k.val R ν = j.val R ν := by
  unfold tryPicks
  split; swap; exact .pure rfl
  split; exacts [picked_ok ‹_›, .pure rfl]

theorem oneByte_ok {bytes size row value} (parts : j.fs.Perm (⟨.byte bytes size, [row, value]⟩ :: rest)) :
    (oneByte R j bytes size row value rest).Post ν fun k => k.val R ν = j.val R ν := by
  replace parts := parts.trans ((divide_perm (tableFor j size row value rest).1 rest).cons _)
  simp only [oneByte]
  split; swap; exact gathered_ok parts
  rename_i one _
  exact .ite (fun _ => lookup_ok (by rw [one] at parts; exact parts)) fun _ => gathered_ok parts

theorem oneBit_ok {bytes a} (parts : j.fs.Perm (⟨.bit bytes, [a]⟩ :: rest)) : (oneBit R j bytes a rest).Post ν fun k => k.val R ν = j.val R ν := by
  unfold oneBit
  split; exacts [weigh_ok (parts.trans ((divide_perm _ rest).cons _)), spread_ok parts]

theorem removeAll_ok : ∀ fuel (j : Job), (removeAll R fuel j).Post ν fun k => k.val R ν = j.val R ν
  | 0, _ => .pure rfl
  | fuel + 1, j => by
    have parts := divide_perm (next j.fs) j.fs
    have more (k : Job) (same : k.val R ν = j.val R ν) : (removeAll R fuel k).Post ν fun k => k.val R ν = j.val R ν := same ▸ removeAll_ok fuel k
    unfold removeAll
    split
    · rw [‹divide _ _ = _›] at parts
      exact ((oneByte_ok parts).bind fun k same => tryPicks_ok.mono fun _ h => h.trans same).bind more
    · rw [‹divide _ _ = _›] at parts
      exact (oneBit_ok parts).bind more
    · exact .pure rfl

theorem cutAll_ok : ∀ fuel, (cutAll fuel).Sound R ν
  | 0, _ => .pure (by simp)
  | fuel + 1, j => by
    unfold cutAll
    split; exacts [.pure (by simp), cutAt_ok.andThen (cutAll_ok fuel) j, splitBy_ok j]
end Bits

theorem beforeBits_ok : beforeBits.Sound R ν := Bits.cutAll_ok _
theorem weighed_ok : (weighed R).Sound R ν := fun j => (Bits.removeAll_ok _ j).bind fun _ same => .pure (by simp [same])
end FV.Low
