-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/Defs.lean: labels and sums of a cube, and the walk on the dimension for the first-moment bound.
Definitions only.
-/
import Theory.Hl1.HzSort
import Theory.Thin.HzPaid

set_option autoImplicit false

namespace Cube
open Finset HZ
open scoped Classical

/-! ## The matrix -/

/-- A label: a vertex of the cube of dimension r. -/
abbrev Lab (r : ℕ) := Fin r → Bool
/-- A sum of a cube: none is the total, some q the places whose label has bit q. -/
abbrev Row (r : ℕ) := Option (Fin r)

/-- Whether a label stands in a row. -/
def inRow {r : ℕ} (l : Lab r) : Row r → Bool
  | none => true
  | some q => l q

/-- 1 - 2 b. -/
def sgn (F : Type) [Field F] (b : Bool) : F := if b then -1 else 1

/-! ## The walk on the dimension -/

/-- θ^(-dim K) while K holds a good word, else 0. -/
noncomputable def pot {F V : Type} [Field F] [AddCommGroup V] [Module F V] (θ : ℝ) (good : V → Prop) (K : Submodule F V) : ℝ :=
  if ∃ x ∈ K, good x then θ⁻¹ ^ Module.finrank F K else 0

/-- One more sum: at m dimensions it leaves the space whole with chance at most π m, else pays θ. -/
noncomputable def step (θ : ℝ) (π G : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => max (θ * G m) (π (m + 1) * G (m + 1) + (1 - π (m + 1)) * (θ * G m))

/-- t sums, from m dimensions. -/
noncomputable def walk (θ : ℝ) (π : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun m => if m = 0 then 0 else 1
  | t + 1 => step θ π (walk θ π t)

/-- The chance that a sum of a cube with k places of the support leaves m dimensions whole. It is used for
k up to 64 only. -/
noncomputable def stay (k m : ℕ) : ℝ := min ((1 / 2) ^ m) ((k.choose (k / 2) : ℝ) / 2 ^ k)

/-- The field's characteristic is 0 or above 256. -/
def BigChar (F : Type) [Field F] : Prop := ∀ n : ℕ, 0 < n → n ≤ 256 → (n : F) ≠ 0

end Cube
