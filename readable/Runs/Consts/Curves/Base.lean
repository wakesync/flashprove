-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Swift
open KL KL.Ints Lean
#copy Curve.scan Cells.tried Cells.weights
namespace Consts
deriving instance DecidableEq for Plane, Curve, Cells
theorem all_parts {n k : ℕ} {p : ℕ → Bool} (h : ∀ j < k, (List.range' (n * j) n).all p) : (List.range (n * k)).all p :=
  List.all_eq_true.2 fun y m => have m := List.mem_range.1 m; have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
    List.all_eq_true.1 (h (y / n) (Nat.div_lt_of_lt_mul m)) y (List.mem_range'_1.2 ⟨Nat.mul_div_le .., Nat.lt_mul_div_succ y pos⟩)
def bare (c : Cells) : Cells := { c with cell := 0, direct := false }
run_cmd Elab.Command.liftCoreM do
  let some c := ((Eval.Int.ExpTable.exp18 14).soft 0).cells | throwError "cells"
  quoted `Consts.exp18 (bare c); quoted `Consts.weights18 c.weights
  for s in [0:64] do
    let q := (Eval.Int.SigmoidTable.sigmoid10 s).curve
    if q.1.low ∈ [29, 30, 31, 32, 33] then quoted (.str `Consts s!"sigmoid{q.1.low}") q
def triedAt (c : Cells) (y : ℕ) : Bool := let a := c.base y; let s := c.slopes y; let i := c.index y
  (List.range (2 ^ c.pins)).all fun P => let q := a + Spec.weigh (Cells.test P) 0 s; |q| ≤ 2 ^ 60 ∧ (q = 0 → y = 0 ∨ 0 ≤ i + P ∧ c.units[(i + P).toNat]? = some (y, P))
#copy triedAt
end Consts
