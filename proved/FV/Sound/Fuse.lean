-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Fuse.lean is sound. -/
import FV.Lower.Fuse
import FV.Sound.Tables
import FV.Sound.Solve
import FV.Sound.Contract
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}

namespace Fuse
open Solve Function
variable {u v : Var} {j : Job}

theorem onto_val {a x} (step : inStep u v a) (new : x ∉ a.vars) (e : Env) (i k) :
    (onto u v x a).val (update e x (i * (v.top + 1) + k)) = a.val (update (update e u i) v k) := by
  rw [val_update a, val_update (a.without v), of_decide_eq_true step, onto, Lin.val_add, Lin.val_congr (e' := e)]
  · simp [Lin.val]; ring
  · refine fun w hw => update_of_ne (fun same => new ?_) ..
    exact same ▸ ((List.filter_sublist.trans List.filter_sublist).map _).subset hw

theorem fused_ok : (fused u v j).Post ν fun k => k.val R ν = j.val R ν := by
  mb need_ok => _ ⟨hu, hv, out, fs⟩
  refine .pure (funext fun l => ?_)
  have order : j.vars.Perm ((j.vars.erase u).erase v ++ [u, v]) :=
    ((List.perm_cons_erase hu).trans ((List.perm_cons_erase hv).cons u)).trans (List.perm_append_comm (l₁ := [u, v]))
  rw [val_eq, val_eq, KL.sumOver_perm _ order, KL.sumOver_append, KL.sumOver_append]
  refine KL.sumOver_ext _ _ fun e _ => ?_
  simp only [KL.sumOver_cons, KL.sumOver_nil]
  rw [show u.top * (v.top + 1) + v.top + 1 = 0 + (u.top + 1) * (v.top + 1) by ring, Finset.range_eq_Ico (0 + _), ← sum_rows]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [zero_add]
  refine congrArg ((j.coef : (R.on ν).K) * ·) (if_congr (Eq.congr ?_ rfl) ?_ rfl)
  · rw [List.map_map]
    exact List.map_congr_left fun a ha => onto_val (out a ha)
      (fun h => (lt_fresh (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap_of_mem ha h)))).false) ..
  · simp only [product, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun f hf => congrArg (f.kind.val R ν) ?_)
    rw [List.map_map]
    exact List.map_congr_left fun a ha => onto_val (fs f hf a ha)
      (fun h => (lt_fresh (List.mem_append_right _ (List.mem_flatMap_of_mem (f := Fac.vars) hf (List.mem_flatMap_of_mem ha h)))).false) ..

theorem joined_ok : (joined R u v j).Post ν fun k => k.val R ν = j.val R ν := by
  refine .ite (fun _ => .pure rfl) fun _ => ?_
  mb tabled_ok => r table
  refine Job.summed_ok (List.filter_append_perm (apart u v) _).symm fun e he => ?_
  rw [← table e he, product_cons, product_nil, mul_one, Fac.val_table, Lin.val_radix he, Int.toNat_natCast]

theorem easy_ok : ∀ fuel, (easy fuel).Sound R ν
  | 0, _ => .pure (by simp)
  | fuel + 1, j => by
    unfold easy
    split; exact .pure (by simp)
    split; swap; exact .pure (by simp)
    split; exact .pure (by simp)
    mb Rule.use_ok (R := R) _ => js same
    exact ((easy_ok fuel).all js).mono fun _ h => h.trans (same.trans (given_eraseIdx ‹_›))

theorem bounded_ok : ∀ fuel js, (bounded fuel js).Post ν fun ks => total R ν ks = total R ν js
  | _, [] => by rw [bounded]; exact .pure rfl
  | 0, _ :: _ => .throw
  | fuel + 1, j :: js => by
    rw [bounded]
    split; exact .map ((bounded_ok fuel js).mono fun _ h => by rw [total_cons, total_cons, h])
    split; swap; exact .throw
    mb Rule.use_ok (R := R) _ => ks same
    exact (bounded_ok fuel _).mono fun _ h => by rw [h, total_append, total_cons, same.trans (given_eraseIdx ‹_›)]

/-- The way's jobs have the job's value. -/
abbrev Keeps (R : Base) (ν : Values) (j : Job) (m : M Way) : Prop := m.Post ν fun way => total R ν way.1 = j.val R ν

theorem carried_ok : Keeps R ν j (carried j) := by
  unfold carried; dsimp only
  split; swap; exact .throw
  mb .any => B _
  mb Rule.use_ok (R := R) _ => js same
  exact .map ((bounded_ok _ js).mono fun _ h => h.trans (same.trans (given_eraseIdx ‹_›)))

theorem better_ok {first other} (g : Keeps R ν j first) (h : Keeps R ν j other) : Keeps R ν j (better first other) := by
  refine .tryCatch (g.bind fun _ same => .ite (fun _ => .pure same) fun _ => ?_) fun _ => .tryCatch h fun _ => .throw
  exact .tryCatch (.map (h.mono fun way again => by unfold cheaper; split_ifs; exacts [again, same])) fun _ => .pure same

theorem step_ok {next : Job → M Way} (h : ∀ j, Keeps R ν j (next j)) : Keeps R ν j (step R next j) := by
  mb .any => ⟨_, u, v⟩ _
  mb .any => _ _
  mb joined_ok => k same
  mb .any => _ _
  mb fused_ok (R := R) => k' again
  mb h k' => way last
  exact .pure (last.trans (again.trans same))

theorem steps_ok {next : Job → M Way} (h : ∀ j, Keeps R ν j (next j)) : Keeps R ν j (steps R next j) := by
  mb tables_ok j => js same
  mb M.Post.mapM (fun j _ => step_ok (j := j) h) => ways each
  refine .pure (Eq.trans ?_ same); clear same
  induction each with
  | nil => rfl
  | cons first _ ih => simp only [List.flatMap_cons, total_append, total_cons, first] at ih ⊢; rw [ih]

theorem search_ok : ∀ fuel fusing j, Keeps R ν j (search R fuel fusing j)
  | 0, _, j => .map (solve_ok j)
  | fuel + 1, _, _ => by
    rw [search]
    exact .ite (fun _ => step_ok (search_ok fuel true)) fun _ =>
      better_ok (better_ok (.map ((bounded_ok (R := R) _ _).mono fun _ h => by simpa using h)) carried_ok) (steps_ok (search_ok fuel true))

theorem searched_ok : (searched R).Sound R ν := (easy_ok _).andThen fun j => .tryCatch (.map (search_ok ..)) fun _ => solve_ok j
end Fuse

theorem solveFused_ok : (solveFused R).Sound R ν := fun j =>
  .ite (fun _ => .tryCatch (solve_ok j) fun _ => Fuse.searched_ok j) fun _ => Fuse.searched_ok j
end FV.Low
