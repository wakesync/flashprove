-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The safeguard's rules with one probe, in plain sums. -/
import Dyadic.Fit
namespace Readable.Direct.Dy
open KL KL.Spec Finset Function
open Ends.Model (cell power)
def liveEx (E : Ends.Model) (p : ℕ := 40) : Spec.Ex := .total ((List.range (E.heeded + 1)).map (E.mark · p))
def foundEx (E : Ends.Model) (i : ℕ) : Spec.Ex := E.overRows fun p =>
  (if i = 0 then E.mark 0 p - E.back 1 (E.judged ·) p else E.back 1 (E.judged ·) p) * (E.after p).plane 6 + E.ended i p
variable [M : Bfloat] {E : Ends.Model} [X : Fit E] [Mannered] {L : Starts} {W : Spec.World} {e : Env}
theorem which_zero (o : Ok e) : e E.which = 0 := by have := o E.which; simp only [X.facts.2.2.1] at this ⊢; omega
theorem number_eq (j) : E.numberEx j = E.figureEx j := by rw [Ends.Model.numberEx, Ends.Model.shelf, X.test]; rfl
theorem heeded_eq : E.heeded = E.question := by rw [Ends.Model.heeded, X.test]; rfl
theorem excess_val (o : Ok e) (p : 0 < E.patterns) : (E.excess 100 100 0).val W e =
    (Ends.Model.is E.flag 0 * (E.overRows (fun p => E.closing p * (E.rowCell "safeguard/hits" p).plane 100) - E.figureEx 1) +
      Ends.Model.is E.flag 1 * (E.overRows (fun p => E.closing p * E.beaten p 100) - 1) +
      Ends.Model.is E.flag 2 * (0 - 1) +
      (.sum E.pattern (.tie (var E.flag) ⟨3, [(2, E.pattern)]⟩ * (foundEx E 0 - 1)) +
        .sum E.pattern (.tie (var E.flag) ⟨4, [(2, E.pattern)]⟩ * (foundEx E 1 - 1))) +
      Ends.Model.is E.flag (E.flags - 1) * (E.overRows (E.branded ·) - 1)).val W e := by
  obtain ⟨-, ⟨a, -, b, -⟩, c, -, -⟩ := X.facts
  have w (f) : E.watched E.pool f = fun p => E.closing p * f p := funext fun _ => if_pos b
  have z (f : ℕ → Spec.Ex) : (E.overRows fun p => f p * 0).val W e = 0 := by unfold Ends.Model.overRows; split <;> simp
  simp only [z, Ex.val_zero, Ends.Model.excess, if_false, Ex.val_add, Ex.val_sub, w, number_eq, c, a, if_true, Ends.Model.matched, p.ne',
    Ends.Model.enough, foundEx, Ex.val_mul, Ends.Model.alarm, liveEx, Ex.val_num, Ex.val_one, one_ne_zero]
  ring
end Readable.Direct.Dy
