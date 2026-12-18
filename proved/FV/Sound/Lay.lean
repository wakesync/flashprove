-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Lay.lean is sound. -/
import FV.Lower.Lay
import FV.Sound.Places
import FV.Sound.Tables
import FV.Sound.Wires
import FV.Sound.Switch
import FV.Sound.Polys
import FV.Sound.Ladder
import FV.Sound.Tensor
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}

theorem passes_ok {jobs} : (passes R jobs).Sound R ν :=
  Pass.Sound.andThen (fun j => .ite (fun _ => by
    refine .ite ?_ ?_ <;> refine fun _ => M.Post.any.bind fun _ _ => .ite ?_ ?_ <;> intro <;> (repeat refine M.Post.any.bind fun _ _ => ?_) <;>
      exact .ite (fun _ => Ladder.one rfl) fun _ => ladder_ok j) fun _ => Ladder.one rfl) <| solveFused_ok.andThen <| places_ok.andThen <| beforeBits_ok.andThen <| tables_ok.andThen <| tensors_ok.andThen <| matrices_ok.andThen <|
    weighed_ok.andThen <| wires_ok.andThen <| switched_ok.andThen Contract.sumsFirst_ok
theorem total_entries (i : ℕ) : ∀ (words : List ℕ) (n), total R ν ((words.zipIdx n).map entry) [i] = if n ≤ i then (words.getD (i - n) 0 : ℕ) else 0
  | [], _ => by simp
  | w :: words, n => by
    rw [List.zipIdx_cons, List.map_cons, total_cons, Pi.add_apply, total_entries]
    obtain h | rfl | h := lt_trichotomy n i
    · rw [show i - n = i - (n + 1) + 1 by omega]; simp [entry, Job.val, sumOver, h.ne, h.le, Nat.succ_le_of_lt h]
    · simp [entry, Job.val, sumOver]
    · simp [entry, Job.val, sumOver, h.ne', h.not_ge, show ¬n + 1 ≤ i by omega]
theorem lay_ok {size js} : (lay R size js).Post ν (Lays R ν size js) := .ite
  (fun ⟨late, all, same⟩ => const_ok.mono fun _ h i hi => by
    rw [h i (by simpa [all] using hi), show total R ν js = _ from congrArg _ (List.ext_getElem (l₂ := (js.map _).zipIdx.map entry) (by simp) fun k hk _ =>
      (Polys.same_eq (List.all_eq_true.1 same _ (List.mem_of_getElem (List.getElem_zip (h := by simpa using hk))))).trans (List.getElem_map ..).symm), total_entries]
    cases R <;> first | rfl | cases late) fun _ =>
  (passes_ok.all js).bind fun _ same => gathered_ok.bind fun _ again => layPlain_ok.mono fun _ h i hi => (h i hi).trans (congrFun (again.trans same) _)
end FV.Low
