-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaOne.lean: each of the block's prescribed tables has one setting. After HybridMambaOne. -/
import KL.ReachMambaState
import KL.SuperSilu
namespace KL.Reach.MambaRules
open Super Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries weights data earlier
open Nemotron.Axis (mark)
open Super.Hybrid (Shape)
variable [Shape] [Deal] {κ i : ℕ} {l : List Nm} {finer : Bool} {F : Tensors → Prop} {D : Data}
omit [Deal] in
theorem avoids_conv {name copy fs} (h : cell i copy ∉ l) (k : ∀ n ∈ l, n.kind = .cell) : Avoids l (convolved i name copy fs) := by
  have w (j key) : (⟨.weight, j, key⟩ : Nm) ∉ l := fun m => nomatch k _ m
  have d (j key) : (⟨.data, j, key⟩ : Nm) ∉ l := fun m => nomatch k _ m
  simp [convolved, keys, back, datum, mine, owned, matrix, Nemotron.weights, h, w, d]
theorem marks_one : (marksTab i).One data F := fun W W' e he p p' _ o H H' k hk => by
  obtain ⟨x, hx, h, z⟩ := marks_lay p he H
  obtain ⟨y, hy, h', z'⟩ := marks_lay p' he H'
  rw [Ex.val_congr (W := W) _ e fun n m => o n ((show Avoids [cell i "mamba/steps/marks"] _ by simp [edges, numbered, datum, age, length, own, stateAt, cell]) n m)] at z'
  have := same_mod z z' (abs_le.2 (by omega)) (abs_le.2 (by omega))
  have m : e mark < 32 := Nat.lt_succ_of_le (he mark)
  have v (W j) : (marksTab i).cell.bits W e j = markOf W i e j (e mark) := by simp [marksTab, markOf, marksAt, Cell.bits]
  change k < 4 at hk
  rw [v, v, h k hk _ m, h' k hk _ m, show y k = x k by interval_cases k <;> omega]
omit [Deal] in
theorem step_one : (stepTab i).One D F := one_of fun W W' e H => by
  obtain ⟨A, D, ⟨a0, a1, -⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, -⟩ := steps_low H.bits H.zero
  obtain ⟨A', D', ⟨a0', a1', -⟩, ⟨b0', b1'⟩, ⟨c0', c1'⟩, -⟩ := steps_low H.bits' H.zero'
  have o (y) (h : Avoids [cell i "mamba/steps/step_words"] y) := H.outer y h
  rw [o _ (by simp [argument, mine, owned, stored, matrix, Nemotron.weights, cell])] at b0'
  obtain rfl := same_mod b0 b0' (by omega) (by omega)
  rw [o _ (by simp [rate, mine, owned, matrix, Nemotron.weights, cell])] at b1'
  obtain rfl := same_mod b1 b1' (by omega) (by omega)
  exact (c0.same c0' H.bits H.bits' (by decide)).trans (c1.same c1' H.bits H.bits' (by decide)) le_rfl
theorem weight_one : (weightTab i).One D F := one_of fun W W' e H => by
  obtain ⟨E, a, b, c⟩ := Doubling.lay laid_ok.2 H.bits H.zero (by decide)
  obtain ⟨E', a', b', c'⟩ := Doubling.lay laid_ok.2 H.bits' H.zero' (by decide)
  rw [H.outer _ (by change Avoids _ _; simp [Doubling.argument, Doubling.octave, steps, weighed, entry, rate, mine, owned, deep, matrix, Nemotron.weights, exponent, choices, own, stateAt, cell])] at b'
  obtain rfl := same_mod b b' (by omega) (by omega)
  exact c.same c' H.bits H.bits' (by decide)
theorem gain_one : (gainTab i).One D F := one_of fun W W' e H => by
  obtain ⟨A, X, ⟨a0, a1, a2⟩, ⟨b0, b1⟩, c0, c1, c2⟩ := gain_lay H.bits H.zero
  obtain ⟨A', X', ⟨a0', a1', a2'⟩, ⟨b0', b1'⟩, c0', c1', c2'⟩ := gain_lay H.bits' H.zero'
  have o (y) (h : Avoids [cell i "mamba/steps/gain_words"] y) := H.outer y h
  rw [o _ (by simp [deep, own, stateAt, exponent, choices, cell])] at a1'
  rw [o _ (by simp [mine, owned, matrix, Nemotron.weights, cell])] at b0' c2'
  obtain rfl := same_mod a1 a1' (by omega) (by omega)
  have x := (above_val b1).1; have x' := (above_val b1').1
  obtain rfl := same_mod b0 b0' (abs_le.2 (by omega)) (abs_le.2 (by omega))
  have q := same_mod c2 c2' (by omega) (by omega)
  have := H.bits.spell 230 13; have := H.bits.spell 243 13; have := H.bits'.spell 230 13; have := H.bits'.spell 243 13
  have u := floor_eq (d := gaining.within A') ((add_comm ..).trans (congrArg _ (mul_comm (spell ((gains i).bits W' e) 185 45) _))) (H.bits'.spell 230 13).1 (by omega)
  have v := floor_eq (d := gaining.within A') (q.trans ((add_comm ..).trans (congrArg _ (mul_comm ..)))) (by omega) (by omega)
  exact ((((a2.same a2' H.bits H.bits' (by decide)).trans (b1.same b1' H.bits H.bits' (by decide)) le_rfl).trans (same_of H.bits H.bits' 185 45 (u.1.symm.trans v.1)) le_rfl).trans
    (same_of H.bits H.bits' 230 13 (u.2.symm.trans v.2))).trans (same_of H.bits H.bits' 243 13 (by omega))
omit [Deal] in
theorem length_one : (lengthTab i).One D F := one_of fun W W' e H => by
  obtain ⟨A, a, p, x⟩ := root_lay H.bits H.zero (by simp)
  obtain ⟨A', a', p', x'⟩ := root_lay H.bits' H.zero' (by simp)
  have o (y) (h : Avoids [cell i "mamba/gate/lengths"] y) := H.outer y h
  rw [o _ (by simp [stored, cell])] at p'
  obtain rfl := same_mod p p' (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact ((same_of H.bits H.bits' 0 52 (x'.1.trans x.1.symm)).trans (same_of H.bits H.bits' 52 65 (x'.2.1.trans x.2.1.symm))).trans (same_of H.bits H.bits' 117 53 (x'.2.2.trans x.2.2.symm))
theorem one : ∀ t ∈ tabs i ++ ownTabs i κ finer, t.One data F := by
  simp only [tabs, ownTabs, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨one_of fun W W' e H => ?_, step_one, gain_one, marks_one, weight_one, one_of fun W W' e H => ?_, one_of fun W W' e H => ?_, length_one, one_of fun W W' e H => ?_, by simp⟩
  swap
  · have := (Silu.one (Silu.all_ok.1 _) H.bits H.bits' H.zero H.zero' (abs_le.2 (H.within _ (.head _))) (abs_le.2 (H.within' _ (.head _)))
      (H.outer _ (avoids_conv (by simp [entry, cell]) (by simp [entry, cell]))) (by cases finer <;> decide)).2
    cases finer <;> exact this
  · have p := Silu.one Silu.all_ok.2.1 H.bits H.bits' (fun r m => H.zero r (.tail _ m)) (fun r m => H.zero' r (.tail _ m)) (abs_le.2 (H.within _ (.head _))) (abs_le.2 (H.within' _ (.head _)))
      (H.outer _ (avoids_conv (by simp [entry, cell]) (by simp [entry, cell]))) (by decide)
    exact p.2.trans (shifted_same H.bits H.bits' (H.zero _ (.head _)) (H.zero' _ (.head _)) (abs_le.2 (H.within _ (.tail _ (.head _)))) (abs_le.2 (H.within' _ (.tail _ (.head _))))
      (by rw [Ex.val_mul, p.1, H.outer _ (avoids_pick (by simp [choices, entry, cell])), ← Ex.val_mul])).2 le_rfl
  swap
  · have z := H.zero _ (.head _); have z' := H.zero' _ (.head _)
    rw [Ex.val_sub, Cell.val_number] at z z'; rw [H.outer _ (by change Avoids _ _; simp [multipliers, factors, own, stateAt, entry, cell])] at z'
    exact same_of H.bits H.bits' 0 95 (same_mod z z' ((H.bits.abs_spell ..).trans (by norm_num)) ((H.bits'.abs_spell ..).trans (by norm_num)))
  have z := H.zero; have z' := H.zero'
  simp only [List.forall_mem_append, List.forall_mem_cons] at z z'
  have wi {k n} (hk : (k, n) ∈ [("mamba/gate/y", 88), ("mamba/gate/silu", 88), ("mamba/gate/normed", if finer then 88 else 84)]) : |(stored room κ k channels).val W e| ≤ 2 ^ n ∧ |(stored room κ k channels).val W' e| ≤ 2 ^ n :=
    ⟨abs_le.2 (H.within _ (List.mem_map_of_mem hk)), abs_le.2 (H.within' _ (List.mem_map_of_mem hk))⟩
  have y := shifted_same H.bits H.bits' z.1.1 z'.1.1 (wi (.head _)).1 (wi (.head _)).2 (H.outer _ (by change Avoids _ _; simp [scan, keys, pairs, ahead, marked, past, datum, weight, matched, marksAt, KL.Mamba.past, KL.Mamba.known, gains, entry, stored, cell])) (by omega) (by split <;> omega)
  have q := Silu.one (Silu.all_ok.2.2 finer) H.bits H.bits' z.2 z'.2 (wi (.tail _ (.head _))).1 (wi (.tail _ (.head _))).2 (H.outer _ (by
    change Avoids _ _; simp [mine, owned, stored, entry, matrix, Nemotron.weights, cell])) (by cases finer <;> decide)
  have u : (stored room κ "mamba/gate/sums" channels).val W' e = (stored room κ "mamba/gate/sums" channels).val W e := by
    have := dvd_sub z'.1.2.1 z.1.2.1
    rw [Ex.val_sub, Ex.val_sub, Ex.val_mul, Ex.val_mul, y.1, q.1, sub_sub_sub_cancel_right] at this
    have a := H.small' (cell κ "mamba/gate/sums") (vals e (tok room channels)); have b := H.small (cell κ "mamba/gate/sums") (vals e (tok room channels))
    exact sub_eq_zero.1 (zero_of_small this ((abs_sub ..).trans_lt (by simp only [stored, Ex.val_leaf]; omega)))
  have := (y.2.trans q.2 le_rfl).trans (shifted_same H.bits H.bits' z.1.2.2.1 z'.1.2.2.1 (wi (.tail _ (.tail _ (.head _)))).1 (wi (.tail _ (.tail _ (.head _)))).2
    (by rw [Ex.val_mul, u, H.outer _ (by change Avoids _ _; unfold multiplier; split <;> simp [multipliers, entry, cell]), ← Ex.val_mul]) (by cases finer <;> decide) (by cases finer <;> decide)).2 (by cases finer <;> decide)
  cases finer <;> exact this
end KL.Reach.MambaRules
