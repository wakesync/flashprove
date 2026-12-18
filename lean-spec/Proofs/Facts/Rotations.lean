-- Copyright 2026 Anthropic PBC. Parts adapted from Mathlib (Copyright (c) 2017 Kevin Buzzard; Apache-2.0), modified by Anthropic, December 2026.
-- SPDX-License-Identifier: Apache-2.0
import KL.MenuTurnsNear
import KL.SeatBits
import Proofs.Goals.EvalStructure

open Statements KL.Eval

theorem Proved.anglesAreRotations : delta% Statements.Goal.anglesAreRotations := by
  intro m few T
  refine ⟨fun z a ⟨u, v, _⟩ => ?_, (0, 2 ^ 46), 2 ^ 40, ?_⟩
  · by_cases o : z = 0
    · exact .inl fun t _ => by simp [T, angles_eq, o]
    obtain ⟨b, c⟩ := v.resolve_left o
    obtain ⟨θ, k⟩ := KL.Menu.turnAt_near (a := a) (z := z) ⟨b, u.2⟩ (abs_le.2 ⟨by simpa using c.1, by simpa using c.2.le⟩)
    refine .inr ⟨a / 2 ^ 31, θ, ?_, fun t lt => ?_⟩
    · rw [le_div_iff₀ (by positivity)]; exact_mod_cast b
    · have := k t (by omega); simp only [T, angles_eq, if_neg o]; push_cast; exact this
  have A (s) : walk ((2 ^ 40, 0) : ℤ × ℤ) (fun _ a => roundedProduct 46 a (2 ^ 46, 0)) s = (2 ^ 40, 0) := by
    induction s with | zero => rfl | succ s ih => rw [walk, ih]; decide
  let q (u : ℕ) : ℤ × ℤ := [(512, 0), (0, 512), (-512, 0), (0, -512)].getD (u % 4) 0
  have B : ∀ u < 32, roundedProduct 77 (2 ^ 40, 0) (walk ((2 ^ 46, 0) : ℤ × ℤ) (fun _ b => roundedProduct 46 b (0, 2 ^ 46)) u) = q u := by decide +kernel
  have C : walk ((2 ^ 46, 0) : ℤ × ℤ) (fun _ b => roundedProduct 46 b (0, 2 ^ 46)) 32 = (2 ^ 46, 0) := by decide +kernel
  have e (t) : angles m (0, 2 ^ 46) (2 ^ 40) t = q t := by
    have n : ((0, 2 ^ 46) : ℤ × ℤ) ≠ 0 := by decide
    simp only [angles, vec, scan, if_neg n, C, A, B _ (Nat.mod_lt t (by decide)), q, Nat.mod_mod_of_dvd t (show 4 ∣ 32 by decide)]
  have four (t) : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  refine ⟨⟨by unfold IsUnsigned; decide, .inr (by unfold IsSigned; decide), fun t _ => ?_⟩, fun t _ => ?_⟩
  · rw [e]; rcases four t with h | h | h | h <;> simp [q, h, IsSigned]
  · simp only [T, e]; rw [show Complex.I ^ t = Complex.I ^ (t % 4) by conv_lhs => rw [← Nat.div_add_mod t 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]]
    rcases four t with h | h | h | h <;> simp [q, h, pow_succ]
