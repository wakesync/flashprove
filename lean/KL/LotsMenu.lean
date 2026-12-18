-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsMenu.lean: what the format of a class says of its masks and switches. -/
import KL.LotsKit
import KL.MenuTidy
namespace KL.Menu
open Spec
variable [Depth] (fs : List Family)
def laws : Lots.Laws := let raw (m : Mask) : Nm := ⟨.weight, m.layer, m.key⟩
  ⟨(masks fs).map (fun m => (raw m, m.coarse.top)) ++ (List.range (layers + 1)).flatMap fun i => (switches fs i).map fun k => (⟨.weight, i, k⟩, 0), [raw wide],
    (List.range layers).flatMap fun i => fs.flatMap fun F => let s k : Nm := ⟨.weight, i + 1, F.key k⟩
      (s F.whole, ⟨.weight, 0, F.key "family"⟩) :: F.inside.map (fun q => (s q.1, s q.2)) ++ (F.needs (i + 1)).map fun q => (s q.1, raw q.2)⟩
theorem laws_hold {fs} (ok : ok fs) {W : World} (h : (common fs).Passes [] W.weights) : (laws fs).Hold W := by
  obtain ⟨V, ⟨small, -⟩, same, h⟩ := h
  have is (i k) : W ⟨.weight, i, k⟩ = V ⟨.weight, i, k⟩ := (congrFun₂ same i k).symm
  have mok := List.all_eq_true.1 (of_decide_eq_true ok).1
  have z (a m e he) := (h.of_all (.head _) e he).zero a m
  simp only [both, List.forall_mem_append, List.forall_mem_cons (a := _ - _), List.forall_mem_map, List.forall_mem_flatMap, List.mem_range] at z
  obtain ⟨⟨⟨⟨-, -, z3, -⟩, ⟨z4, z5⟩, z8, -⟩, z6⟩, z7⟩ := z
  have one {n l} (d : prime ∣ 1 - V n l) : V n l = 1 := eq_of_small (by simpa using d.neg_right) (small ..) (by simp)
  simp only [Lots.Laws.Hold, laws, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range, is]
  refine ⟨⟨fun m k => ?_, fun i hi k m => ?_⟩, ⟨one (by simpa [Mask.raw] using z3 _ ok_zero), nofun⟩, fun i hi F m => ?_⟩
  · refine (run_of (Mask.runs (mok m k) small (List.forall_mem_cons.2 ⟨z4 m k, z6 m k⟩)).2.2.2 fun j hj o => ?_).imp fun _ r j hj => r.2 j (by omega)
    have := z6 m k _ (.tail _ (.head _)) _ (ok_zero.update (v := m.before) (i := j) (by simp only [Mask.before]; omega))
    simp only [Ex.val_mul, Ex.val_sum] at this; generalize m.coarse.top + 1 = n at this hj
    exact eq_of_small (by simpa [Mask.raw, Mask.coarse, Mask.before, add_comm 1, hj, o] using this) (small ..) (by simp)
  · obtain a | a : V ⟨.weight, i, k⟩ [0] = 0 ∨ _ = (1 : ℤ) := bit_of (small ..) (by simpa [bitRule] using z5 i hi k m _ ok_zero)
    exacts [⟨0, by simpa using a⟩, ⟨1, by simpa using a⟩]
  have y (a m') := z7 i hi a (List.mem_append_right _ (List.mem_flatMap.2 ⟨F, m, m'⟩)) _ ok_zero
  exact ⟨⟨fun o => one (by simpa [Family.switch, word, o] using y _ (.head _)), fun q k o => one (by simpa [Family.partOf, Family.switch, word, o] using z8 i hi F m q k _ ok_zero)⟩,
    fun q k o => one (by simpa [Family.switch, word, Mask.raw, o] using y _ (List.mem_append_right _ (List.mem_map_of_mem k)))⟩
end KL.Menu
