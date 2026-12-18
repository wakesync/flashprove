-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Places.lean is sound. -/
import FV.Lower.Places
import FV.Sound.Job
namespace FV.Low
open KL (Var Env Ok sumOver)
open Function (update)
variable {R : Base} {ν : Values}

namespace Places
theorem points_ok {r count n} : (points R r count n).Post ν fun p => ∀ s < count, (ν p).tab (R.on ν) s = (R.on ν).point ((ν r).nat s % n) :=
  .ite (fun _ => .throw) fun field => emit_ok.mono fun p h s hs => by
    rw [show ν p = Op.Points.val (R.on ν) (ν r) count n by rw [h]; cases R <;> first | exact absurd rfl field | rfl]
    exact Val.tab_table _ hs

theorem shifted_ok {r count n c} : (shifted R r count n c).Post ν fun p => 0 < n → ∀ s < count, (ν p).tab (R.on ν) s = (R.on ν).point (c + (ν r).nat s % n) := by
  refine .ite (fun zero => points_ok.mono fun _ h _ => by simpa [zero] using h) fun _ => ?_
  mb emit_ok => t same
  replace same : ν t = .numbers ((List.range count).map fun s => c + (ν r).nat s % n) := same
  refine points_ok.mono fun _ h pos s hs => ?_
  rw [h s hs, same, ← Nat.mod_eq_of_lt (Nat.add_lt_add_left (Nat.mod_lt ((ν r).nat s) pos) c)]; simp [Val.nat, hs]

theorem val_update {a : Lin} {v} (h : v ∉ a.vars) (e : Env) (i) : a.val (update e v i) = a.val e :=
  Lin.val_congr fun _ hu => Function.update_of_ne (ne_of_mem_of_not_mem hu h) _ _

theorem moved_ok {p count c s v f} : (moved p count c s v f).Post ν fun g =>
    ∀ e i, (ν p).tab (R.on ν) (s.val e).toNat = (R.on ν).point (c + i) → g.val R ν e = f.val R ν (update e v i) := by
  obtain ⟨kind, args⟩ := f
  unfold moved
  extract_lets x; clear_value x
  mb need_ok => _ ⟨(rfl : args = _), free⟩
  have place (e : Env) (i) : (Lin.val ⟨c, [(1, v)]⟩ (update e v i)).toNat = c + i := by simp [Lin.val]; omega
  dsimp only; split
  · refine .pure fun e i h => ?_
    split_ifs with one <;> simp [Fac.table, Fac.val, Kind.val, place, val_update free, h, one]
  · exact .pure fun e i h => by simp [Fac.val, Kind.val, place, val_update free, h]
  · exact .throw

theorem one_ok {j : Job} {r count n s v others} (parts : j.fs.Perm (⟨.place r count n, [s, ⟨0, [(1, v)]⟩]⟩ :: others)) :
    (one R j r count n s v others).Post ν fun k => k.val R ν = j.val R ν := by
  mb need_ok => _ ⟨some, every, listed, free⟩
  mb shifted_ok => p hp
  mb (M.Post.mapM fun _ _ => moved_ok (R := R)) => new each
  refine Job.summed_ok (on := _ :: others.filter (v ∈ ·.vars))
    (parts.trans (.cons _ (by simpa using (List.filter_append_perm (v ∈ ·.vars) others).symm))) fun e he => ?_
  have point := hp some _ ((Int.toNat_le_toNat (Lin.le_hi he s)).trans_lt listed)
  have hot (i) : Fac.val R ν ⟨.place r count n, [s, ⟨0, [(1, v)]⟩]⟩ (update e v i) = if i = (ν r).nat (s.val e).toNat % n then 1 else 0 := by
    simp only [Fac.val, List.map_cons, val_update free]; exact if_congr (by simp [Lin.val]) rfl rfl
  simp only [KL.sumOver_cons, KL.sumOver_nil, product_cons, hot, ite_zero_mul, one_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 ((Nat.mod_lt _ some).trans_le every))]
  generalize others.filter (v ∈ ·.vars) = on at each
  induction each with
  | nil => rfl
  | cons h _ ih => rw [product_cons, product_cons, ih, h _ _ point]

theorem all_ok : ∀ fuel, (all R fuel).Sound R ν
  | 0, _ => .throw
  | fuel + 1, j => by
    unfold all; split
    · exact need_ok.bind fun _ _ => .pure (by simp)
    · rename_i parts
      rw [List.partition_eq_filter_filter, Prod.mk.injEq] at parts
      refine (one_ok ?_).bind fun k same => same ▸ all_ok fuel k
      rw [← List.cons_append, ← parts.1, ← parts.2]
      exact (List.filter_append_perm _ _).symm
    · exact .throw
end Places

theorem places_ok : (places R).Sound R ν := Places.all_ok _
end FV.Low
