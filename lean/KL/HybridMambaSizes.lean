-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridMambaSizes.lean: the sizes of a Mamba block's numbers. After SuperMambaSizes. -/
import KL.HybridKit
import KL.HybridMambaRules
import KL.SuperMambaSizes
namespace KL.Super.Hybrid
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries
open Nemotron.Axis
open Hybrid.MambaRules (heads channels states Extra)

variable [Shape]
theorem MambaRules.sized {w l} (F : Kept MambaRules.weights w) (key axes A) (hl : List.Forall₂ (· ≤ ·) l (tops axes))
    (h : ∃ q ∈ MambaRules.weights, q.key = key ∧ q.lines ++ q.line = axes ∧ -A ≤ q.least ∧ q.most ≤ A := by simp [MambaRules.weights, channels, heads, states]) : |w key l| ≤ A := Hybrid.sized F key axes A hl h
namespace Gate
open Super.Gate (length unit cut unit_le)
variable {G : ℕ → ℤ} (finer : Bool) (g : ℕ → ℕ → ℤ)
theorem whole_is (G) : 1024 < whole G g ∧ ∑ h ∈ range (head.top + 1), length G g h * length G g h + 1000 ≤ whole G g * whole G g := by
  have p := squares_nonneg (n := head.top + 1) (length G g); have := fits
  obtain ⟨a, -, b⟩ := root_is 0 (show 0 ≤ ∑ h ∈ range (head.top + 1), length G g h * length G g h + Shape.least by omega)
  rw [← whole] at a b
  exact ⟨by_contra fun c => by have := mul_self_le_mul_self a.le (not_lt.1 c); omega, by omega⟩
theorem factor_le (G) : 0 ≤ unit finer / whole G g ∧ unit finer / whole G g < 2 ^ 53 :=
  have := (whole_is g G).1; have := unit_le finer; ⟨Int.ediv_nonneg this.1 (by omega), Int.ediv_lt_of_lt_mul (by omega) (by omega)⟩
/-- A group's length before the cut, whatever it is made from. -/
theorem scaled_short (hG : ∀ h, 0 ≤ G h) {U k D : ℤ} (hU : 0 ≤ U ∧ 0 < D ∧ U * 2 ^ 34 = D * k) : ∑ h ∈ range (head.top + 1), ∑ c ∈ range 64, (g h c * (U / whole G g * G h / D)) ^ 2 ≤ (129 * k) ^ 2 := by
  obtain ⟨d0, d1⟩ := whole_is g G
  have := fits
  have one (h) : whole G g * whole G g * ∑ c ∈ range 64, (g h c * (U / whole G g * G h / D)) ^ 2 ≤ 16640 * k ^ 2 * (length G g h * length G g h + 16) := by
    obtain ⟨r0, -, r1⟩ := root_is 6 (squares_nonneg (n := 64) (g h))
    have q1 := Int.ediv_mul_le U (show whole G g ≠ 0 by omega); have m0 := Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg hU.1 (show 0 ≤ whole G g by omega)) (hG h)) hU.2.1.le
    have m := Int.ediv_mul_le (U / whole G g * G h) hU.2.1.ne'
    have l : root 6 (∑ c ∈ range 64, g h c * g h c) * G h ≤ 2 ^ 34 * (2 * length G g h + 1) := by unfold length near; omega
    simp only [mul_pow (g h _), ← sum_mul, sq (g h _)]
    generalize root 6 _ = r at *; generalize ∑ c ∈ range 64, g h c * g h c = s at *; generalize U / whole G g * G h / D = x at *; generalize U / whole G g = q at *; generalize whole G g = d at *
    have dr := mul_nonneg (show 0 ≤ d by omega) r0.le
    have u : x * (d * r) ≤ k * (2 * length G g h + 1) := le_of_mul_le_mul_left (by
      linear_combination mul_le_mul_of_nonneg_right m dr + mul_le_mul_of_nonneg_right q1 (mul_nonneg r0.le (hG h)) + mul_le_mul_of_nonneg_left l hU.1 + (2 * length G g h + 1) * hU.2.2) hU.2.1
    linear_combination 4096 * mul_self_le_mul_self (mul_nonneg m0 dr) u + mul_le_mul_of_nonneg_right r1.le (mul_self_nonneg (d * x)) + 256 * sq_nonneg (k * (length G g h - 32))
  have all := sum_le_sum fun h (_ : h ∈ range (head.top + 1)) => one h
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at all
  refine (le_of_mul_le_mul_left (all.trans ((mul_le_mul_of_nonneg_left (c := whole G g * whole G g) (by omega) (by positivity)).trans_eq (mul_comm ..))) (mul_pos (by omega) (by omega))).trans ?_
  linear_combination sq_nonneg k
variable {g} (hG : ∀ h, 0 ≤ G h ∧ G h ≤ 2 ^ 29 * 8185) (hg : ∀ h ≤ head.top, ∀ c ≤ 63, |g h c| ≤ 2 ^ 55 - 1)
include hG hg
theorem out_short : ∑ h ∈ range (head.top + 1), ∑ c ∈ range 64, out finer G g h c ^ 2 ≤ (if finer then 4260000 else 372300) ^ 2 ∧ ∀ h ≤ head.top, ∀ c ≤ 63, |out finer G g h c| ≤ 2 ^ if finer then 23 else 15 := by
  have entry {x : ℕ → ℕ → ℤ} {A} (hA : 0 ≤ A) (s : ∑ h ∈ range (head.top + 1), ∑ c ∈ range 64, x h c ^ 2 ≤ A ^ 2) (h) (hh : h ≤ head.top) (c) (hc : c ≤ 63) : |x h c| ≤ A :=
    entry_le (n := 64) (x := x h) hA ((single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_range.2 (show h < head.top + 1 by omega))).trans s) (by omega)
  have := fits
  cases finer <;> simp only [out, multiplier, cut, unit, if_true, if_false, Bool.false_eq_true, mul_add, mul_one]
  · have s := scaled_short g (fun h => (hG h).1) (U := 181 * 2 ^ 55) (k := 181 * 2 ^ 42) (D := 2 ^ 47) (by norm_num)
    refine ⟨?_, fun h hh c hc => (abs_near (B := 23349 + 8192) ((abs_add_le' (entry (by norm_num) s h hh c hc) (hg h hh c hc)).trans (by norm_num))).trans (by norm_num)⟩
    have p (y z : ℤ) (hz : |z| ≤ 2 ^ 55 - 1) : 2 ^ 84 * near (y + z) 42 ^ 2 ≤ 2 * y ^ 2 + 2 * (2 ^ 42 * 8193) ^ 2 := by
      obtain ⟨u, a, b, c⟩ : ∃ u, -(2 ^ 42 * 8193) ≤ u ∧ u ≤ 2 ^ 42 * 8193 ∧ 2 ^ 42 * near (y + z) 42 = y + u := ⟨2 ^ 42 * near (y + z) 42 - y, by rw [abs_le] at hz; unfold near; omega, by rw [abs_le] at hz; unfold near; omega, by ring⟩
      linear_combination sq_nonneg (y - u) + 2 * mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b) + (2 ^ 42 * near (y + z) 42 + y + u) * c
    have := sum_le_sum fun h (m : h ∈ range (head.top + 1)) => sum_le_sum fun c (n : c ∈ range 64) => p (g h c * (181 * 2 ^ 55 / whole G g * G h / 2 ^ 47)) _ (hg h (Nat.le_of_lt_succ (mem_range.1 m)) c (Nat.le_of_lt_succ (mem_range.1 n)))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this; omega
  have s := scaled_short g (fun h => (hG h).1) (U := 2 ^ 63) (k := 2 ^ 52) (D := 2 ^ 45) (by norm_num)
  refine ⟨?_, fun h hh c hc => (abs_near (B := 129 * 2 ^ 15) ((entry (by norm_num) s h hh c hc).trans (by norm_num))).trans (by norm_num)⟩
  have p (y : ℤ) : 2 ^ 80 * near y 37 ^ 2 ≤ 65 * y ^ 2 + 65 * 2 ^ 78 := by
    obtain ⟨u, a, b, c⟩ : ∃ u, -2 ^ 36 ≤ u ∧ u ≤ 2 ^ 36 ∧ 2 ^ 37 * near y 37 = y + u := ⟨2 ^ 37 * near y 37 - y, by unfold near; omega, by unfold near; omega, by ring⟩
    nlinarith [sq_nonneg (y - 64 * u), mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b), congrArg (· ^ 2) c]
  have := sum_le_sum fun h (_ : h ∈ range (head.top + 1)) => sum_le_sum fun c (_ : c ∈ range 64) => p (g h c * (2 ^ 63 / whole G g * G h / 2 ^ 45))
  simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this; omega
theorem length_le {h} (hh : h ≤ head.top) : let s := ∑ c ∈ range 64, g h c * g h c
    s < 2 ^ 116 ∧ root 6 s ≤ 2 ^ 52 ∧ (0 ≤ root 6 s * G h ∧ root 6 s * G h ≤ 2 ^ 81 * 8185) ∧ |length G g h| ≤ 2 ^ 48 * 8185 := by
  intro s
  have p : s < 2 ^ 116 := (abs_le.1 (abs_sum_le fun c hc => abs_mul_le (hg h hh c (by omega)) (hg h hh c (by omega)))).2.trans_lt (by norm_num)
  obtain ⟨r0, r1, -⟩ := root_is 6 (A := s) (squares_nonneg _)
  have r : root 6 s ≤ 2 ^ 52 := by_contra fun c => by have := mul_self_le_mul_self (a := (2 : ℤ) ^ 52) (b := root 6 s - 1) (by norm_num) (by omega); omega
  have u := mul_nonneg r0.le (hG h).1; have v := mul_le_mul r (hG h).2 (hG h).1 (by norm_num)
  exact ⟨p, r, ⟨u, by omega⟩, by simp only [length, near, abs_le, s] at *; omega⟩
theorem whole_le : ∑ h ∈ range (head.top + 1), length G g h * length G g h ≤ 2 ^ 100 * 8185 ^ 2 ∧ whole G g ≤ 2 ^ 63 := by
  have p := (abs_le.1 (abs_sum_le (n := head.top + 1) fun h hh => abs_mul_le (length_le hG hg (show h ≤ head.top by omega)).2.2.2 (length_le hG hg (show h ≤ head.top by omega)).2.2.2)).2; have q := squares_nonneg (n := head.top + 1) (length G g); have := fits
  obtain ⟨-, r, -⟩ := root_is 0 (show 0 ≤ ∑ h ∈ range (head.top + 1), length G g h * length G g h + Shape.least by omega)
  rw [← whole] at r
  exact ⟨by omega, by_contra fun c => by have := mul_self_le_mul_self (a := (2 : ℤ) ^ 63) (b := whole G g - 1) (by norm_num) (by omega); omega⟩
end Gate

namespace Mamba
variable (finer : Bool) (w : Layer) (ρ : ℕ → Row) (t g h c : ℕ)
theorem x_le : |x finer w ρ t g h c| ≤ if finer then 1163296 else 651296 := (Silu.value_le (Silu.all_ok.1 finer) _).trans (by cases finer <;> decide)
theorem long_le : |long w ρ t g h c| ≤ 600066 := Silu.value_le Silu.all_ok.2.1 _
abbrev squares (s : ℕ) : ℤ := (if s = 0 then 16 else 1) * ∑ k ∈ range 128, long w ρ t g s k * long w ρ t g s k
theorem squares_is (s) : 0 ≤ squares w ρ t g s ∧ squares w ρ t g s < Shorter.floor 48 := by
  have := (abs_le.1 (abs_sum_le (n := 128) fun k _ => abs_mul_le (long_le w ρ t g s k) (long_le w ρ t g s k))).2; have := squares_nonneg (n := 128) (long w ρ t g s)
  rw [show Shorter.floor 48 = 882663501186844 by decide +kernel, squares]; split_ifs <;> omega
theorem bc_short (s) : ∑ k ∈ range 128, bc w ρ t g s k ^ 2 ≤ ((if s = 0 then 2040 else 8160) + 6) ^ 2 := by
  have p := squares_is w ρ t g s
  have q := (mul_le_mul_of_nonneg_right (Shorter.choice_is p.1 p.2).2.le (sq_nonneg _)).trans (Shorter.facts _ (Shorter.choice_le _)).2.2
  refine near_length (by omega) (by norm_num) ?_ (by norm_num)
  rw [squares, mul_assoc] at q; simp only [mul_pow (long ..), ← sum_mul, sq (long ..), choice]; split_ifs at q ⊢ <;> omega
theorem scanned_le : |scanned finer w ρ t g h c| ≤ 14 * 2 ^ 17 * (8166 * 2046 * if finer then 1163296 else 651296) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => abs_mul_le (abs_of_nonneg (reads_nonneg ..)).le (abs_mul_le (cauchy (A := 8166 * 2046) (by norm_num)
    ((mul_le_mul (bc_short ..) (bc_short ..) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans (by norm_num))) (x_le ..))).trans ?_)
  rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ((walk_reads ..).1.trans ?_) (by split <;> norm_num)
  have := (walk_total (w "floor" [g, h]) (token w ρ g h) t).1; omega
variable {w} (K : Kept MambaRules.weights w)
include K
variable {g h c} (hg : g ≤ group.top) (hh : h ≤ head.top)
include hg
section
variable (X : Extra w)
include hh X
theorem floor_le : 0 ≤ w "floor" [g, h] ∧ w "floor" [g, h] ≤ 9 := ⟨(X g hg h hh).1, (abs_le.1 (MambaRules.sized K "floor" [group, head] 9 (by shape))).2⟩
theorem skip_le : let a := (words w ρ g h t).depth / 16 + (token w ρ g h t).lift; let n := w "skip" [g, h] * 2 ^ (41 - (gaining.octaves.piece (a / 2 ^ 22) - 1))
    2 ^ 41 * w "skip" [g, h] / gain w ρ t g h = n / gaining.within a ∧ |n| ≤ 2 ^ 41 * 32735 :=
  skip_is ⟨(floor_le K hg hh X).1, (floor_le K hg hh X).2, (walk_total ..).2.2⟩ (X g hg h hh).2
theorem y_le (c) : |scanned finer w ρ t g h c + 2 ^ 41 * w "skip" [g, h] / gain w ρ t g h * x finer w ρ t g h c| ≤ 2 ^ 30 * (44938 * if finer then 1163296 else 651296) ∧
    |y finer w ρ t g h c| ≤ 2 ^ (if finer then 36 else 35) ∧ |gated finer w ρ t g h c| ≤ 2 ^ 55 - 1 := by
  suffices p : _ from ⟨p, (abs_near p).trans (by cases finer <;> decide), (abs_mul_le (abs_near p) (Silu.value_le (Silu.all_ok.2.2 finer) _)).trans (by cases finer <;> decide)⟩
  have q := skip_le ρ t K hg hh X; have := gaining.within_le ((words w ρ g h t).depth / 16 + (token w ρ g h t).lift) 4092 8185
  exact (abs_add_le' (scanned_le ..) (abs_mul_le (A := 2 ^ 44) (q.1 ▸ abs_div_le (by omega) (q.2.trans (by omega))) (x_le ..))).trans (by cases finer <;> decide)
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
include S
omit K hg S in
theorem conv_most {key l} {T B : ℤ} (h : ∀ j, |onStream (ρ j) (w key) l| ≤ 8353600) (h1 : ∑ a ∈ range 4, |w (key ++ "_taps") (l ++ [a])| ≤ T) (h2 : |w (key ++ "_bias") l| ≤ B) : |conv w ρ key l t| ≤ T * 8353600 + 2 ^ 12 * B :=
  abs_add_le' ((abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => abs_mul_le le_rfl (B := 8353600) (by split_ifs; exacts [h _, by simp])).trans (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h1 (by norm_num)))) (abs_mul_le le_rfl h2)
theorem long_fits {s k} (hs : s ≤ 1) (hk : k ≤ 127) : |conv w ρ "bc" [g, s, k] t| < 2 ^ 38 := (conv_most t (fun j => K.meets (S j) "bc" [group, side, state] (by shape)) ((K (two' "bc_taps" [group, side, state] [tap] (.total 30720)) (by listed)).2 _ (by shape))
  (MambaRules.sized K "bc_bias" [group, side, state] (2 ^ 22) (by shape))).trans_lt (by norm_num)
include hh
theorem x_fits (hc : c ≤ 63) : |conv w ρ "x" [g, h, c] t| < 2 ^ 38 ∧ |w "z_scale" [g, h, c] * onStream (ρ t) (w "z") [g, h, c]| < 2 ^ 29 :=
  ⟨(conv_most t (fun j => K.meets (S j) "x" [group, head, channel] (by shape)) ((K (two' "x_taps" [group, head, channel] [tap] (.total 30400)) (by listed)).2 _ (by shape)) (MambaRules.sized K "x_bias" [group, head, channel] 5000000 (by shape))).trans_lt (by norm_num),
   (abs_mul_le (MambaRules.sized K "z_scale" [group, head, channel] 64 (by shape)) (K.meets (S t) "z" [group, head, channel] (by shape))).trans_lt (by norm_num)⟩
theorem log_fits : |w "step_scale" [g, h] * onStream (ρ t) (w "step") [g, h] + w "step_bias" [g, h]| ≤ 2 ^ 28 ∧ (-26 * 2 ^ 22 ≤ log w ρ g h t ∧ log w ρ g h t ≤ 29400000) ∧ |w "rate" [g, h]| ≤ 8421504 :=
  have p := (abs_add_le' (abs_mul_le (MambaRules.sized K "step_scale" [group, head] 31 (l := [g, h]) (by shape)) (K.meets (S t) "step" [group, head] (l := [g, h]) (by shape)))
    (MambaRules.sized K "step_bias" [group, head] 8421504 (l := [g, h]) (by shape))).trans (show _ ≤ (2 : ℤ) ^ 28 by norm_num)
  ⟨p, curve_range logStep_ok ⟨le_trans (by decide) (abs_le.1 p).1, (abs_le.1 p).2.trans_lt (by decide)⟩ (by decide +kernel), MambaRules.sized K "rate" [group, head] _ (by shape)⟩
theorem token_fits : (token w ρ g h t).Fits := by
  have := (log_fits t K hg hh S).2.1; have := decaying_le (log w ρ g h t + 16 * w "rate" [g, h])
  have p (s) := (Shorter.facts (choice w ρ t g s) (Shorter.choice_le _)).2.1
  have := p 0; have := p 1; have := (show ∀ c ≤ 47, Shorter.exponent c ≤ 49618931 by decide +kernel) (choice w ρ t g 0) (Shorter.choice_le _)
  simp only [Token.Fits, token]; omega
end Mamba
end KL.Super.Hybrid
