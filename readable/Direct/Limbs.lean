-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Committed tensors by limbs. -/
import Direct.World
import Direct.Cell
noncomputable section
namespace Readable.Direct
open Finset
/-- Entry n of a tensor, or the sum of its limbs under weights. -/
def limbed (onLimb : Option ArrV) (T : Values) (part n : ℕ) : F := onLimb.elim (T [part, n]) fun w => ∑ l ∈ range 4, w [l] * T [part, n, l]
@[simp] theorem limbed_none {T part n} : limbed none T part n = T [part, n] := rfl
/-- The limbs that the matrix w holds, where each card has a run of columns. -/
def limbsIn (k : Kept) (shapes : List Model.Shape) (cards run : ℕ) (w : Values) (part n l : ℕ) : F :=
  w ((k.entry cards run part (volume shapes[part]!.columns) n).modifyHead (· + run / 4 * l))
theorem limbsIn_zero {k shapes cards run w part n} :
    limbsIn k shapes cards run w part n 0 = w (k.entry cards run part (volume shapes[part]!.columns) n) := rfl
/-- The number with these limbs, in units of 2 ^ -unit. -/
def inUnitsOf (unit : ℕ) (x : ℕ → F) : F := ∑ l ∈ range 4, (fraction (2 ^ (64 * l + unit)) (2 ^ 133) : ℤ) * x l
/-- T has the limbs x(part, n, l), and from part count on the numbers in units. -/
def Units (count : ℕ) (T : Values) (x : ℕ → ℕ → ℕ → F) : Prop := (∀ part n l, T [part, n, l] = x part n l) ∧
  ∀ part, count ≤ part → ∀ n, T [part, n] = inUnitsOf (part / 2 ^ 32 - 1) (x (part % 2 ^ 32) n)
/-- All readings of count tensors. -/
def held (count : ℕ) (x : ℕ → ℕ → ℕ → F) : Values := fun l => if l.length = 3 then x l[0]! l[1]! l[2]!
  else if l[0]! < count then x l[0]! l[1]! 0 else inUnitsOf (l[0]! / 2 ^ 32 - 1) (x (l[0]! % 2 ^ 32) l[1]!)
variable {count part : ℕ} {T : Values} {x : ℕ → ℕ → ℕ → F}
theorem held_units : Units count (held count x) x := ⟨fun _ _ _ => rfl, fun _ h _ => by simp [held, h.not_gt]⟩
theorem held_first (h : part < count) (n) : held count x [part, n] = x part n 0 := by simp [held, h]
theorem limbed_held {w n} (first : ∀ part < count, ∀ n, T [part, n] = x part n 0) (h : Units count T x ∨ w = none ∧ part < count) :
    limbed w (held count x) part n = limbed w T part n := by
  obtain h | ⟨rfl, h⟩ := h; swap; · simp [held_first h, first _ h]
  cases w; swap; · simp only [limbed, Option.elim, h.1, held_units.1]
  by_cases u : part < count; exacts [by simp [held_first u, first _ u], (held_units.2 _ (by omega) _).trans (h.2 _ (by omega) _).symm]
theorem Units.counted (h : Units count T x) (few : count ≤ 2 ^ 32) (lt : part < 2 ^ 32) (unit n) :
    T [2 ^ 32 * (unit + 1) + part, n] = inUnitsOf unit (T [part, n, ·]) := by
  rw [h.2 _ (by omega), Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]; simp only [h.1]; rfl
end Readable.Direct
