-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ReadHybridCurves
import KL.SaysEveryFull
import KL.SaysReachLaw
import KL.SeatBits
import KL.TransformerTables

/-! The fixed blockwise rule of int_hybrid. -/

open KL KL.Eval KL.Says Finset
namespace Proofs.Facts

theorem hybrid_blockwise (h : Menu.Distant.joinOk () = true) (t : ℕ) (within : t < 2 ^ 17) (score : Vec ℤ) :
    let p := Hybrid.Blockwise.weights ⟨8192, 2048, 22, 5⟩ score t
    let ρ : ℝ := 1877004 / 2 ^ 22
    let ν := 2 ^ 17 / Real.log (1 / ρ)
    let y j := Real.exp ((score j - largest score t : ℤ) / ν)
    let seen := range (t + 1)
    (∀ j ≤ t, |p j / 2 ^ 44 - y j| ≤ y j / 15 + 1 / 2000 + 1 / 2 ^ 21) ∧
    ∑ j ∈ seen with p j = 0, y j ≤ 65 / (2 ^ 9 * ρ) * ∑ j ∈ seen with p j ≠ 0, y j + (t + 1) / 2 ^ 21 ∧
    64 ≤ 2 ^ 68 / ∑ j ∈ seen, p j := by
  intro p ρ ν y seen
  obtain ⟨⟨-, keys⟩, total⟩ := Menu.Distant.full h le_rfl
  obtain ⟨a, b⟩ := keys score t; obtain ⟨pos, big⟩ := total t within score
  have e (j) (m : j ∈ seen) : p j = Menu.Distant.weight t score j := Hybrid.weights_eq score (Nat.le_of_lt_succ (mem_range.1 m))
  have g0 : Super.Hybrid.Far.dropping.weight 0 = 2 ^ 22 := rfl
  have g1 : Super.Hybrid.Far.dropping.weight 1 = 1877004 := rfl
  have f0 : Super.Attention.falling 0 = 2 ^ 22 := (Super.Attention.falling_range (A := 0)).2.2
  rw [g0, g1] at a b; rw [f0] at a
  have z (j) : y j = Real.exp (-(Ints.largest score t - score j : ℤ) / ((2 ^ 17 : ℤ) / Real.log ((2 ^ 22 : ℤ) / (1877004 : ℤ)))) := by
    simp only [y, ν, ρ, largest_eq]; push_cast; rw [neg_sub]; norm_num
  refine ⟨fun j le => ?_, ?_, ?_⟩
  · rw [e j (mem_range.2 (by omega)), z]
    have k := a j le
    have : (((1877004 : ℤ) : ℝ) / (2 ^ 22 : ℤ)) ^ Reached.steps (2 ^ 17) t score j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine le_trans (le_of_eq (by norm_num [Menu.Distant.weight])) (k.trans ?_)
    push_cast at this ⊢; linarith
  · rw [filter_congr fun j m => by rw [e j m], filter_congr (p := (p · ≠ 0)) fun j m => by rw [e j m], funext z]
    exact b.trans_eq (congrArg₂ (· + ·) (congrArg₂ (· * ·) (by norm_num [ρ]) rfl) (by push_cast; ring))
  rw [sum_congr rfl e]
  generalize ∑ j ∈ _, Menu.Distant.weight t score j = T at pos big ⊢
  have : 0 < Menu.Distant.finer t := by unfold Menu.Distant.finer; split <;> decide
  have k := (Int.le_ediv_iff_mul_le (by positivity)).1 big
  exact Int.le_ediv_of_mul_le pos (by nlinarith)

theorem largest_at (f : ℕ → ℤ) (t : ℕ) : (∃ j ≤ t, f j = largest f t) ∧ ∀ j ≤ t, f j ≤ largest f t := by
  induction t with
  | zero => simp [largest]
  | succ t ih =>
    obtain ⟨⟨j, le, e⟩, top⟩ := ih
    refine ⟨?_, fun k m => m.eq_or_lt.elim (fun e => by subst e; exact le_max_right ..) fun l => (top k (by omega)).trans (le_max_left ..)⟩
    rcases le_total (largest f t) (f (t + 1)) with h | h
    exacts [⟨_, le_rfl, (max_eq_right h).symm⟩, ⟨j, by omega, e.trans (max_eq_left h).symm⟩]

end Proofs.Facts
