-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Picks.lean is sound. -/
import FV.Lower.Picks
import FV.Sound.Job
namespace FV.Low.Picks
variable {R : Base} {ν : Values}

theorem Run.job_val (r : Run) (row place : ℕ) : r.job.val R ν [row, place] = (r.pairs.map fun q => if q = (row, place) then 1 else 0).sum := by
  rw [Run.pairs, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Job.val, Run.job, Int.cast_one, one_mul, product_nil]
  split_ifs with single
  · simp [Lin.val_var ok_zero, single, -Finset.sum_boole]
  · refine Finset.sum_congr rfl fun t ht => if_congr ?_ rfl rfl
    have ok := ok_zero.update (v := ⟨r.top, 0⟩) (Finset.mem_range_succ_iff.1 ht)
    simp only [List.map_cons, List.map_nil, Lin.val_var ok, Function.update_self, one_mul, List.cons.injEq, and_true, Prod.mk.injEq]
    norm_cast

theorem jobs_ok {last places} : (jobs last places).Post ν fun js => ∀ row ≤ last, ∀ place : ℕ,
    total R ν js [row, place] = if place = places.getD row 0 then 1 else 0 := by
  mb need_ok => _ same
  refine .pure fun row le place => ?_
  have all (rs : List Run) : total R ν (rs.map Run.job) [row, place] = ((rs.flatMap Run.pairs).map fun q => if q = (row, place) then 1 else 0).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.map_cons, total_cons, Pi.add_apply, ih, r.job_val, List.flatMap_cons, List.map_append, List.sum_append]
  rw [all, same, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Finset.sum_eq_single_of_mem row (Finset.mem_range_succ_iff.2 le)]
  · exact if_congr (by simp [eq_comm]) rfl rfl
  · exact fun _ _ ne => if_neg fun e => ne (congrArg Prod.fst e)
end FV.Low.Picks
