-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/Moment.lean: two lemmas for the first moment over supports.
The proof of egf is in Theory/Cube/TkpEgf.lean; helpers of inj_law are in Theory/Cube/TkmMoment.lean.
-/
import Theory.Cube.TkpEgf
import Theory.Cube.TkmMoment

set_option autoImplicit false

namespace Cube
open Finset HZ
open scoped Classical

/-- The sum over all ways to put s places into M cubes is s! times a coefficient of the series' M-th power. -/
theorem egf {M s : ℕ} (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) {y : ℝ} (hy : 0 ≤ y) :
    (∑ β : Fin s → Fin M, ∏ b, w #{j | β j = b}) * y ^ s ≤
      s.factorial * (∑ k ∈ range (s + 1), w k * y ^ k / k.factorial) ^ M :=
  Tkp.egf' w hw hy

/-- A uniform bijection, read on s places, is a uniform injection. -/
theorem inj_law {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (hne : Nonempty (ι ≃ C)) {s : ℕ}
    (u : Fin s → ι) (hu : Function.Injective u) (g : (Fin s → C) → ℝ) :
    (avg fun e : ι ≃ C => g fun j => e (u j)) * (Fintype.card ι).descFactorial s =
      ∑ a : Fin s → C, if Function.Injective a then g a else 0 := by
  exact Tkm.inj_law_aux hne u hu g

end Cube
