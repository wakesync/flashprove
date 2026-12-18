-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaSizes.lean: the sizes of the block's numbers. After HybridMambaSizes. -/
import KL.HybridMambaSizes
import KL.ReachMambaWalk
namespace KL.Super.Hybrid.Far.Mamba
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries
open Nemotron.Axis
open Hybrid.MambaRules (channels Extra)
open Hybrid.Mamba (x bc log choice x_le bc_short floor_le log_fits)
variable [Shape] (finer : Bool) (w : Layer) (ρ : ℕ → Row) (t g h c : ℕ)
theorem scanned_le : |scanned finer w ρ t g h c| ≤ 14 * 2 ^ 21 * (8166 * 2046 * if finer then 1163296 else 651296) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => abs_mul_le (abs_of_nonneg (Low.reads_nonneg ..)).le (abs_mul_le (cauchy (A := 8166 * 2046) (by norm_num)
    ((mul_le_mul (bc_short ..) (bc_short ..) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans (by norm_num))) (x_le ..))).trans ?_)
  rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ((Low.walk_reads ..).1.trans ?_) (by split <;> norm_num)
  have := (Low.walk_total (w "floor" [g, h]) (token w ρ g h) t).1; omega
variable {w} (K : Kept MambaRules.weights w)
include K
variable {g h c} (hg : g ≤ group.top) (hh : h ≤ head.top)
include hg
section
variable (X : Extra w)
include hh X
theorem skip_le : let a := (words w ρ g h t).depth / 16 + (token w ρ g h t).lift; let n := w "skip" [g, h] * 2 ^ (41 - (gaining.octaves.piece (a / 2 ^ 22) - 1))
    2 ^ 41 * w "skip" [g, h] / gain w ρ t g h = n / gaining.within a ∧ |n| ≤ 2 ^ 41 * 32735 :=
  skip_is ⟨(floor_le K hg hh X).1, (floor_le K hg hh X).2, (Low.walk_total ..).2.2⟩ (X g hg h hh).2
theorem y_le (c) : |scanned finer w ρ t g h c + 16 * (2 ^ 41 * w "skip" [g, h] / gain w ρ t g h) * x finer w ρ t g h c| ≤ 2 ^ 34 * (44938 * if finer then 1163296 else 651296) ∧
    |y finer w ρ t g h c| ≤ 2 ^ (if finer then 36 else 35) ∧ |gated finer w ρ t g h c| ≤ 2 ^ 55 - 1 := by
  suffices p : _ from ⟨p, (abs_near p).trans (by cases finer <;> decide), (abs_mul_le (abs_near p) (Silu.value_le (Silu.all_ok.2.2 finer) _)).trans (by cases finer <;> decide)⟩
  have q := skip_le ρ t K hg hh X; have := gaining.within_le ((words w ρ g h t).depth / 16 + (token w ρ g h t).lift) 4092 8185
  exact (abs_add_le' (scanned_le ..) (abs_mul_le (abs_mul_le (B := 2 ^ 44) le_rfl (q.1 ▸ abs_div_le (by omega) (q.2.trans (by omega)))) (x_le ..))).trans (by cases finer <;> decide)
omit hh
theorem out_le : ∑ h ∈ range (head.top + 1), ∑ c ∈ range 64, out finer w ρ t g h c ^ 2 ≤ (if finer then 4260000 else 372300) ^ 2 ∧ ∀ h ≤ head.top, ∀ c ≤ 63, |out finer w ρ t g h c| ≤ 2 ^ if finer then 23 else 15 :=
  Gate.out_short finer (fun _ => gaining_le _) fun _ hh c _ => (y_le finer ρ t K hg hh X c).2.2
omit hg in
theorem update_le (K' : Kept (MambaRules.lastWeights finer) w) {k} (hk : k ≤ d.top) : |update finer w ρ t k| ≤ if finer then 12 * 10 ^ 13 else 28 * 10 ^ 10 := by
  have p := sum_le_card_nsmul (range (group.top + 1)) _ _ fun g m => (out_le finer ρ t K (Nat.le_of_lt_succ (mem_range.1 m)) X).1
  have q : (group.top + 1 : ℕ) * ∑ g ∈ range (group.top + 1), ∑ h ∈ range (head.top + 1), ∑ c ∈ range 64, w (Mamba.last finer) ([k, g, h] ++ [c]) ^ 2 ≤ (if finer then 9955842 else 262144) ^ 2 * 8 := by
    cases finer <;> simpa [along, channels, Mamba.last] using (K' _ (.head _)).2 [k] (.cons hk .nil)
  simp only [update, line, ← sum_product', card_range, nsmul_eq_mul] at p q ⊢
  exact (cauchy_scaled (m := 8) (X := if finer then 12050000 else 1053100) ⟨by omega, by positivity, by cases finer <;> decide⟩ (by cases finer <;> simp at p ⊢ <;> omega) q).trans (by cases finer <;> decide)
end
variable {ρ} (S : ∀ j, Short (ρ j))
include S hh
theorem token_fits : (token w ρ g h t).Fits := by
  have := (log_fits t K hg hh S).2.1; have := fading_le (log w ρ g h t + 16 * w "rate" [g, h])
  have p (s) := (Shorter.facts (choice w ρ t g s) (Shorter.choice_le _)).2.1
  have := p 0; have := p 1; have := (show ∀ c ≤ 47, Shorter.exponent c ≤ 49618931 by decide +kernel) (choice w ρ t g 0) (Shorter.choice_le _)
  simp only [Token.Fits, token]; omega
end KL.Super.Hybrid.Far.Mamba
