-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridMambaOne.lean: each of the Mamba block's prescribed tables has one setting. -/
import KL.HybridState
import KL.HybridKit
import KL.SuperSilu
namespace KL.Super.Hybrid.MambaRules
open Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries weights data
open Nemotron.Axis (mark)
variable [Shape] {κ : ℕ} {ε : Ex} {B : Batch} {i : ℕ} {S : Source} {l : List Nm} {finer : Bool} {F : Tensors → Prop} {D : Data}
theorem avoids_conv {name fs} (h : S.name "features" ∉ l) (k : ∀ n ∈ l, n.kind = .cell) : Avoids l (convolved B i S name fs) := by
  have w (j key) : (⟨.weight, j, key⟩ : Nm) ∉ l := fun m => nomatch k _ m
  have d (j key) : (⟨.data, j, key⟩ : Nm) ∉ l := fun m => nomatch k _ m
  have : Avoids l (KL.Mamba.recentInside B) := by
    unfold KL.Mamba.recentInside; split_ifs; exacts [List.forall_mem_singleton.2 (d _ _), List.forall_mem_singleton.2 (d _ _)]
  simp [convolved, timesCoded, times, matrix, Nemotron.weights, KL.Mamba.known, h, w, d, this]
theorem marks_one : (marksTab B i).One (data B) F := fun W W' e he p p' _ o H H' k hk => by
  have c {W} (p : Based (data B) W) (k) (hk : k ≤ 31) : W ⟨.data, 0, "mamba/count"⟩ [k] = k := by
    simpa using p.data (_, [31], fun l => l.getD 0 0) (by simp [data, KL.Mamba.data]) [k] (by simpa)
  obtain ⟨u, hu, a, ha, b, hb, -, h, z⟩ := marks_lay H
  obtain ⟨u', hu', a', ha', b', hb', -, h', z'⟩ := marks_lay H'
  have z := z (c p); have z' := z' (c p')
  rw [Ex.val_congr (W := W) _ e fun n m => o n ((show Avoids [cell i "mamba/steps/marks"] _ by simp [KL.Mamba.known, age, length, own, stateAt, cell]) n m)] at z'
  have := same_mod z z' (abs_le.2 (by omega)) (abs_le.2 (by omega))
  obtain ⟨rfl, rfl, rfl⟩ : u' = u ∧ a' = a ∧ b' = b := by omega
  have m : e mark < 32 := Nat.lt_succ_of_le (he mark)
  have v (W j) : (marksTab B i).cell.bits W e j = (marksAt B i (.on [edge]) (.num (e mark))).bits W e j := by simp [marksTab, marksAt, Cell.bits]
  rw [v, v]; change k < 2 + min (more B) 1 at hk
  obtain ⟨rfl, c⟩ | rfl | rfl : k = 0 ∧ more B ≠ 0 ∨ k = min (more B) 1 ∨ k = min (more B) 1 + 1 := by omega
  exacts [((h' _ m).1 c).trans ((h _ m).1 c).symm, (h' _ m).2.1.trans (h _ m).2.1.symm, (h' _ m).2.2.trans (h _ m).2.2.symm]
theorem step_one (hs : Avoids [cell i "mamba/steps/step_words"] (S.features B)) : (stepTab B i S).One D F := one_of fun W W' e H => by
  obtain ⟨A, D, ⟨a0, a1, -⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, -⟩ := steps_lay H.bits H.zero
  obtain ⟨A', D', ⟨a0', a1', -⟩, ⟨b0', b1'⟩, ⟨c0', c1'⟩, -⟩ := steps_lay H.bits' H.zero'
  have o (y) (h : Avoids [cell i "mamba/steps/step_words"] y) := H.outer y h
  rw [o _ (by simp [timesCoded, times, hs]; simp [matrix, Nemotron.weights, cell])] at b0'
  obtain rfl := same_mod b0 b0' (by omega) (by omega)
  rw [o _ (by simp [rate, matrix, Nemotron.weights, cell])] at b1'
  obtain rfl := same_mod b1 b1' (by omega) (by omega)
  exact (c0.same c0' H.bits H.bits' (by decide)).trans (c1.same c1' H.bits H.bits' (by decide)) le_rfl
theorem weight_one : (weightTab B i).One D F := one_of fun W W' e H => by
  obtain ⟨E, a, b, c⟩ := Doubling.lay Doubling.all_ok.2.1 H.bits H.zero (by decide)
  obtain ⟨E', a', b', c'⟩ := Doubling.lay Doubling.all_ok.2.1 H.bits' H.zero' (by decide)
  rw [H.outer _ (by change Avoids _ _; simp [Doubling.argument, Doubling.octave, steps, weighed, entry, rate, matrix, Nemotron.weights, exponent, choices, own, stateAt, cell])] at b'
  obtain rfl := same_mod b b' (by omega) (by omega)
  exact c.same c' H.bits H.bits' (by decide)
theorem gain_one : (gainTab B i).One D F := one_of fun W W' e H => by
  obtain ⟨A, X, ⟨a0, a1, a2⟩, ⟨b0, b1⟩, c0, c1, c2⟩ := gain_lay H.bits H.zero
  obtain ⟨A', X', ⟨a0', a1', a2'⟩, ⟨b0', b1'⟩, c0', c1', c2'⟩ := gain_lay H.bits' H.zero'
  have o (y) (h : Avoids [cell i "mamba/steps/gain_words"] y) := H.outer y h
  rw [o _ (by simp [own, stateAt, exponent, choices, cell])] at a1'
  rw [o _ (by simp [matrix, Nemotron.weights, cell])] at b0' c2'
  obtain rfl := same_mod a1 a1' (by omega) (by omega)
  have x := (above_val b1).1; have x' := (above_val b1').1
  obtain rfl := same_mod b0 b0' (abs_le.2 (by omega)) (abs_le.2 (by omega))
  have q := same_mod c2 c2' (by omega) (by omega)
  have := H.bits.spell 230 13; have := H.bits.spell 243 13; have := H.bits'.spell 230 13; have := H.bits'.spell 243 13
  have u := floor_eq (d := gaining.within A') ((add_comm ..).trans (congrArg _ (mul_comm (spell ((gains B i).bits W' e) 185 45) _))) (H.bits'.spell 230 13).1 (by omega)
  have v := floor_eq (d := gaining.within A') (q.trans ((add_comm ..).trans (congrArg _ (mul_comm ..)))) (by omega) (by omega)
  exact ((((a2.same a2' H.bits H.bits' (by decide)).trans (b1.same b1' H.bits H.bits' (by decide)) le_rfl).trans (same_of H.bits H.bits' 185 45 (u.1.symm.trans v.1)) le_rfl).trans
    (same_of H.bits H.bits' 230 13 (u.2.symm.trans v.2))).trans (same_of H.bits H.bits' 243 13 (by omega))
theorem length_one : (lengthTab B i).One D F := one_of fun W W' e H => by
  obtain ⟨A, a, p, x⟩ := root_lay H.bits H.zero (by simp)
  obtain ⟨A', a', p', x'⟩ := root_lay H.bits' H.zero' (by simp)
  have o (y) (h : Avoids [cell i "mamba/gate/lengths"] y) := H.outer y h
  rw [o _ (by simp [stored, cell])] at p'
  obtain rfl := same_mod p p' (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact ((same_of H.bits H.bits' 0 52 (x'.1.trans x.1.symm)).trans (same_of H.bits H.bits' 52 65 (x'.2.1.trans x.2.1.symm))).trans (same_of H.bits H.bits' 117 53 (x'.2.2.trans x.2.2.symm))
theorem one (hs : S.named) : ∀ t ∈ tabs B i S ++ ownTabs B i κ finer S, t.One (data B) F := by
  simp only [tabs, ownTabs, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨one_of fun W W' e H => ?_, step_one (avoids_leaf.2 (by simpa using hs.ne _ _)), gain_one, marks_one, weight_one, one_of fun W W' e H => ?_, one_of fun W W' e H => ?_, length_one, one_of fun W W' e H => ?_, by simp⟩
  swap
  · have := (Silu.one (Silu.all_ok.1 _) H.bits H.bits' H.zero H.zero' (abs_le.2 (H.within _ (.head _))) (abs_le.2 (H.within' _ (.head _)))
      (H.outer _ (avoids_conv (by simp [entry, hs.ne "features" "mamba/x/table", hs.ne "features" "mamba/x/silu"]) (by simp [entry, cell]))) (by cases finer <;> decide)).2
    cases finer <;> exact this
  · have p := Silu.one Silu.all_ok.2.1 H.bits H.bits' (fun r m => H.zero r (.tail _ m)) (fun r m => H.zero' r (.tail _ m)) (abs_le.2 (H.within _ (.head _))) (abs_le.2 (H.within' _ (.head _)))
      (H.outer _ (avoids_conv (by simp [entry, hs.ne "features" "mamba/bc/table", hs.ne "features" "mamba/bc/silu", hs.ne "features" "mamba/bc/shifted"]) (by simp [entry, cell]))) (by decide)
    exact p.2.trans (shifted_same H.bits H.bits' (H.zero _ (.head _)) (H.zero' _ (.head _)) (abs_le.2 (H.within _ (.tail _ (.head _)))) (abs_le.2 (H.within' _ (.tail _ (.head _))))
      (by rw [Ex.val_mul, p.1, H.outer _ (avoids_pick (by simp [choices, entry, cell])), ← Ex.val_mul])).2 le_rfl
  swap
  · have z := H.zero _ (.head _); have z' := H.zero' _ (.head _)
    rw [Ex.val_sub, Cell.val_number] at z z'; rw [H.outer _ (by change Avoids _ _; simp [multipliers, factors, own, stateAt, entry, cell])] at z'
    exact same_of H.bits H.bits' 0 95 (same_mod z z' ((H.bits.abs_spell ..).trans (by norm_num)) ((H.bits'.abs_spell ..).trans (by norm_num)))
  have z := H.zero; have z' := H.zero'
  simp only [List.forall_mem_append, List.forall_mem_cons] at z z'
  have wi {k n} (hk : (k, n) ∈ [("mamba/gate/y", 88), ("mamba/gate/silu", 88), ("mamba/gate/normed", if finer then 88 else 84)]) : |(stored B κ k channels).val W e| ≤ 2 ^ n ∧ |(stored B κ k channels).val W' e| ≤ 2 ^ n :=
    ⟨abs_le.2 (H.within _ (List.mem_map_of_mem hk)), abs_le.2 (H.within' _ (List.mem_map_of_mem hk))⟩
  have y := shifted_same H.bits H.bits' z.1.1 z'.1.1 (wi (.head _)).1 (wi (.head _)).2 (H.outer _ (by change Avoids _ _; unfold scan pairs ahead; split_ifs <;> simp [ weight, matched, marksAt, KL.Mamba.past, KL.Mamba.known, gains, entry, stored, cell])) (by omega) (by split <;> omega)
  have q := Silu.one (Silu.all_ok.2.2 finer) H.bits H.bits' z.2 z'.2 (wi (.tail _ (.head _))).1 (wi (.tail _ (.head _))).2 (H.outer _ (by
    change Avoids _ _; simp [timesCoded, times, Source.features, entry, matrix, Nemotron.weights, hs.ne "features" "mamba/gate/table", hs.ne "features" "mamba/gate/y", hs.ne "features" "mamba/gate/silu",
      hs.ne "features" "mamba/gate/sums", hs.ne "features" "mamba/gate/normed", -List.mem_map]; simp [cell])) (by cases finer <;> decide)
  have u : (stored B κ "mamba/gate/sums" channels).val W' e = (stored B κ "mamba/gate/sums" channels).val W e := by
    have := dvd_sub z'.1.2.1 z.1.2.1
    rw [Ex.val_sub, Ex.val_sub, Ex.val_mul, Ex.val_mul, y.1, q.1, sub_sub_sub_cancel_right] at this
    have a := H.small' (cell κ "mamba/gate/sums") (vals e (tok B channels)); have b := H.small (cell κ "mamba/gate/sums") (vals e (tok B channels))
    exact sub_eq_zero.1 (zero_of_small this ((abs_sub ..).trans_lt (by simp only [stored, Ex.val_leaf]; omega)))
  have := (y.2.trans q.2 le_rfl).trans (shifted_same H.bits H.bits' z.1.2.2.1 z'.1.2.2.1 (wi (.tail _ (.tail _ (.head _)))).1 (wi (.tail _ (.tail _ (.head _)))).2
    (by rw [Ex.val_mul, u, H.outer _ (by change Avoids _ _; unfold multiplier; split <;> simp [multipliers, entry, cell]), ← Ex.val_mul]) (by cases finer <;> decide) (by cases finer <;> decide)).2 (by cases finer <;> decide)
  cases finer <;> exact this
end KL.Super.Hybrid.MambaRules
