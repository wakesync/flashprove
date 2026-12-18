-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalGeneralFast.lean: the table by which exp of int_general runs. -/
import KL.EvalGeneralScalars
namespace KL.Eval.General
def reads (a b : ℕ) (f : Ints.Form) : Bool := f.2.all fun p => match p.1 with | .low i => a ≤ i ∧ i < b | _ => true
theorem curve_congr {C : Ints.Curve} {f x x' a b} (r : reads a b f ∧ C.gates.all (reads a b)) (bits : ∀ i, a ≤ i → i < b → bitOf (x + C.offset) i = bitOf (x' + C.offset) i)
    (up : 2 ^ C.low ≤ x + C.offset ↔ 2 ^ C.low ≤ x' + C.offset) (down : x + C.offset < 0 ↔ x' + C.offset < 0) : curveAt C f x = curveAt C f x' := by
  unfold curveAt; extract_lets y sum y' sum'
  have e (g f) (h : reads a b f) : sum g f = sum' g f := congrArg (_ + List.sum ·) (List.map_congr_left fun ⟨p, c⟩ m => by
    have := List.all_eq_true.1 h _ m; cases p <;> simp only [y, y', up, down]; rw [bits _ (of_decide_eq_true this).1 (of_decide_eq_true this).2])
  rw [e _ _ r.1, List.foldl_ext _ _ _ fun g f m => by rw [e g f (List.all_eq_true.1 r.2 f m)]]
@[noinline] def powers : Vec ℤ := vec 4096 fun k => exp (2048 * k + 1)
def expStored (x : ℤ) : ℤ := if x ≤ 0 then exp x else let k := (x - 1).toNat / 2048; powers (if k < 2048 then k else 2048 + k % 2048)
@[csimp] theorem exp_stored : @exp = @expStored := by
  funext x; unfold expStored; split; · rfl
  extract_lets k; generalize e : (if k < 2048 then k else 2048 + k % 2048) = n
  have h {f} (r : reads 11 22 f ∧ Ints.exp.gates.all (reads 11 22)) : curveAt Ints.exp f x = curveAt Ints.exp f (2048 * n + 1) := by
    have o : Ints.exp.offset = -1 ∧ Ints.exp.low = 22 := ⟨rfl, rfl⟩
    refine curve_congr r (fun i a b => ?_) ?_ ?_ <;> simp only [o, bitOf] <;> split_ifs at e
    iterate 2 interval_cases i <;> omega
    all_goals omega
  exact congrArg₂ _ (h (by decide)) (h (by decide))
end KL.Eval.General
