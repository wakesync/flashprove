-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Defs.lean: the numbers of the first-moment bound of the check matrix: the
union runs over the exact set Z of non-zero first sums. Definitions only.
-/
import Theory.Cube.Defs

set_option autoImplicit false

namespace Cube2
open Finset HZ Cube
open scoped Classical

/-- No number from 1 to 2^16 vanishes in the field. -/
def BigP (F : Type) [Field F] : Prop := ∀ n : ℕ, 0 < n → n ≤ 2 ^ 16 → (n : F) ≠ 0

/-! ## A block's sums -/

/-- ρ j bounds the chance that j non-zero items, weighed by independent letters, add up to a given value (j from 1 on). -/
def Rho {F : Type} [Field F] {Λ : Type} [Fintype Λ] (φ : Λ → F) (ρ : ℕ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → ∀ z : Fin j → F, (∀ i, z i ≠ 0) → ∀ a : F, share (fun l : Fin j → Λ => ∑ i, φ (l i) * z i = a) ≤ ρ j

/-- h j pays the v sums of a block with j non-zero items. -/
def Pays (θ q : ℝ) (ρ : ℕ → ℝ) (v s : ℕ) (h : ℕ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → 0 ≤ h j ∧ ∀ m, 1 ≤ m → m ≤ s → walk θ (fun m => min (ρ j) (q ^ m)) v m ≤ h j

/-- The series of a block of c items: Q(z) = Σ_(j from 1 to c) C(c, j) h_j z^j. -/
noncomputable def serQ (c : ℕ) (h : ℕ → ℝ) (z : ℝ) : ℝ := ∑ j ∈ Icc 1 c, (c.choose j : ℝ) * h j * z ^ j

/-! ## A cube -/

/-- The largest share of idle rows on m dimensions of k places. -/
noncomputable def lo (k m : ℕ) : ℝ := min ((1 / 2) ^ m) ((k.choose (k / 2) : ℝ) / 2 ^ k)

/-- One label bit more on k places: a value at m + 1 dimensions from those at m + 1 and m. A is worth what it is after a sum of
Z was met, X before. -/
noncomputable def bitStep (k : ℕ) (td u : ℝ) (A X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (1 / 2) ^ k * X (m + 1) + u * k * (1 / 2) ^ k * A (m + 1) + (1 - (k + 1) * (1 / 2) ^ k) * (u * A (m + 1) + td * X m) +
      (lo k (m + 1) - (1 / 2) ^ k) * max (X (m + 1) - (u * A (m + 1) + td * X m)) 0

/-- The total on k places. -/
noncomputable def totStep (k : ℕ) (td u : ℝ) (A X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (u * A (m + 1) + td * X m) + (if m + 1 < k then lo k (m + 1) else 0) * max (X (m + 1) - (u * A (m + 1) + td * X m)) 0

/-- After i label bits, whatever came before. -/
noncomputable def bitsA (k : ℕ) (td tm u : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun m => if m = 0 then 0 else tm⁻¹ ^ m
  | i + 1 => bitStep k td u (bitsA k td tm u i) (bitsA k td tm u i)

/-- The same where a sum of Z must still be met. -/
noncomputable def bitsZ (k : ℕ) (td tm u : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | i + 1 => bitStep k td u (bitsA k td tm u i) (bitsZ k td tm u i)

/-- The sum over maps of s places into M cubes of the product of the cubes' weights, over s!. -/
noncomputable def coef (M s : ℕ) (w : ℕ → ℝ) : ℝ := (∑ β : Fin s → Fin M, ∏ b, w #{j | β j = b}) / s.factorial

end Cube2
