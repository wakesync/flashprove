-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsRange.lean: finer curves, and the length of a norm's output. -/
import KL.IntsFillCurve
import KL.Wide
namespace KL.Ints
open Finset Function Spec
variable {c : Curve} {k : ℕ} {x : ℤ}
theorem Form.val_finer (f : Form) (g) : (f.finer k).val ((c.finer k).plane x g) = f.val (c.plane (x / 2 ^ k) g) := by
  have : x / 2 ^ (c.low + k) = x / 2 ^ k / 2 ^ c.low := by rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, add_comm]
  simp only [Form.finer, Form.val, List.map_map]
  refine congrArg (_ + List.sum ·) (List.map_congr_left fun ⟨p, _⟩ _ => ?_)
  cases p <;> simp [Curve.plane, Curve.finer, this, bit_div, add_comm k]
theorem Curve.getD_finer (n) : (c.finer k).gates.getD n default = (c.gates.getD n default).finer k := List.getD_map c.gates default (Form.finer k)
theorem Curve.gate_finer : ∀ n, (c.finer k).gate x n = c.gate (x / 2 ^ k) n
  | 0 => rfl
  | n + 1 => by rw [Curve.gate, Curve.gate, getD_finer, Form.val_finer, gate_finer n]
theorem Form.at_finer (f : Form) : (f.finer k).val ((c.finer k).at x) = f.val (c.at (x / 2 ^ k)) := by
  rw [Curve.at, val_finer, Curve.gate_finer, show (c.finer k).gates.length = c.gates.length from List.length_map _]
theorem Curve.Gated.finer (h : c.Gated (x / 2 ^ k)) : (c.finer k).Gated x := fun n m => by
  rw [Curve.getD_finer, Form.at_finer]; exact h n (by simpa [Curve.finer] using m)
theorem finer_sigmoid (x : ℤ) : (sigmoid.finer 8).Gated (x + 2 ^ 39) ∧ (sigmoid.finer 8).value (share.finer 8) x = sigmoid.value share (x / 256) :=
  have e : (x + 2 ^ 39) / 2 ^ 8 = x / 256 + 2147483648 := by omega
  ⟨.finer (by rw [e]; exact (sigmoid_range _).1), by rw [Curve.value, show (sigmoid.finer 8).offset = 2 ^ 39 by decide, Form.at_finer, e, Curve.value, show sigmoid.offset = 2147483648 from rfl]⟩
theorem finer_exp (f : Form) (x : ℤ) : (exp.finer 18).value (f.finer 18) x = exp.value f ((x + -1) / 2 ^ 18 + 1) := by
  rw [Curve.value, show (exp.finer 18).offset = -1 by decide, Form.at_finer, Curve.value, show exp.offset = -1 from rfl, add_neg_cancel_right]
theorem finer_share (x : ℤ) : 0 ≤ (sigmoid.finer 8).value (share.finer 8) x ∧ (sigmoid.finer 8).value (share.finer 8) x ≤ 2048 := (finer_sigmoid x).2 ▸ (sigmoid_range _).2
theorem finer_sigmoid_ok : (sigmoid.finer 8).ok := by decide +kernel
theorem finer_exp_ok : (exp.finer 18).ok := by decide +kernel
end KL.Ints
