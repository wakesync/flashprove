-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemCut.lean: two lemmas for a cut's rules. -/
import KL.NemGadget
namespace KL.Nemotron
open Finset Function Spec
variable {W : World} {B : Batch} {a s n : ℕ} {S : Stream} {u : Ex}

theorem near_eq {x q r : ℤ} {k} (h : x + 2 ^ k / 2 = r + 2 ^ k * q) (h0 : 0 ≤ r) (h1 : r < 2 ^ k) : near x k = q := (floor_eq h h0 h1).1
theorem root_eq {x g d : ℤ} (hg : 0 < g) (hd : 0 < d) (h0 : g * ((d - 1) * (d - 1)) ≤ x) (h1 : x < g * (d * d)) : Int.sqrt (x / g) + 1 = d := by
  have p := Int.le_ediv_of_mul_le hg (mul_comm g _ ▸ h0); have q := Int.ediv_lt_of_lt_mul hg (mul_comm g _ ▸ h1)
  rw [sqrt_eq (r := d - 1) (s := x / g - (d - 1) * (d - 1)) (by ring) (by omega) (by omega) (by nlinarith)]; ring
/-- The stream's tensors hold these rows. -/
structure Carries (S : Stream) (B : Batch) (W : World) (a s n : ℕ) (r : ℕ → Row) : Prop where
  x : ∀ t < n, ∀ c ≤ S.stage.axis.top, W (S.name "out") [a, s, t, c] = (r t).x c ∧ |(r t).x c| ≤ 2 ^ 15
  step : ∀ e, In B a s n e → S.stage.cut.steps.Lay ((S.words B "root").bits W e) 0 (r (row B e)).step ∧ Bits ((S.words B "root").bits W e) 100
def Cut.squares (C : Cut) (V : ℕ → ℤ) : ℤ := ∑ c ∈ range C.width, near (V c) C.drop * near (V c) C.drop
end KL.Nemotron
