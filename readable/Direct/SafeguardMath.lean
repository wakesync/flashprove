-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The safeguard's rules with one probe, in plain sums. -/
import Direct.Fit
namespace Readable.Direct
open KL KL.Spec Finset Function
open Ends.Model (cell power)
def liveEx (E : Ends.Model) (p : ℕ := 40) : Spec.Ex := .total ((List.range (E.heeded + 1)).map (E.mark · p))
def foundEx (E : Ends.Model) (i : ℕ) : Spec.Ex := E.overRows fun p =>
  (if i = 0 then E.mark 0 p - E.back 1 (E.judged ·) p else E.back 1 (E.judged ·) p) * (E.after p).plane 6 + E.ended i p
/-- What clamps add to the excess. -/
def actedEx (E : Ends.Model) : Spec.Ex := Ends.Model.is E.flag 2 * E.overRows fun p => liveEx E p * E.acting p
variable [M : Outline] {E : Ends.Model} [X : EndsFit E] [Mannered] {L : Starts} {W : Spec.World} {e : Env}
theorem which_zero (o : Ok e) : e E.which = 0 := by have := o E.which; simp only [X.facts.2.2.1] at this ⊢; omega
theorem number_eq (j) : E.numberEx j = E.figureEx j := by rw [Ends.Model.numberEx, Ends.Model.shelf, X.test]; rfl
theorem heeded_eq : E.heeded = E.question := by rw [Ends.Model.heeded, X.test]; rfl
theorem excess_val (P : Rowed E L W) (o : Ok e) (p : 0 < E.patterns) : (E.excess - actedEx E).val W e =
    (Ends.Model.is E.flag 0 * (E.overRows (fun p => E.closing p * (E.rowCell "safeguard/hits" p
      [.num 0]).plane E.hitBits) - E.figureEx 1) +
      Ends.Model.is E.flag 1 * (E.overRows (fun p => E.closing p * E.beaten p) - 1) +
      Ends.Model.is E.flag 2 * (E.overRows (fun p => liveEx E p * E.caps (E.rowCell "" p [.num 0]).ixs E.body.probes) - 1) +
      (.sum E.pattern (.tie (var E.flag) ⟨3, [(2, E.pattern)]⟩ * (foundEx E 0 - 1)) +
        .sum E.pattern (.tie (var E.flag) ⟨4, [(2, E.pattern)]⟩ * (foundEx E 1 - 1))) +
      Ends.Model.is E.flag (E.flags - 1) * (E.overRows (E.branded ·) - 1)).val W e := by
  obtain ⟨-, ⟨a, -, b, -⟩, c, -, -⟩ := X.facts
  have w := which_zero (E := E) o; have t : E.which.top = 0 := by simp [c]
  have u : update e E.which 0 = e := by rw [← w, update_eq_self]
  have polled : E.polled.val W e = (Ends.Model.is E.flag 0 *
      (E.overRows (fun p => E.closing p * (E.rowCell "safeguard/hits" p [.num 0]).plane E.hitBits) - E.figureEx 1)).val W e := by
    rw [Ends.Model.polled, Ex.val_add, Ex.val_sum, t, sum_range_one, u, Ex.val_mul, Ends.Model.byKind_val o, w,
      show E.test.bounds = [] by rw [X.test], show (E.probeAt 0).pool = 0 from b]
    simp [Ends.Model.pooling, Ends.Model.figures, c, P.overRows o, Ends.Model.watched, eq_comm (a := 0)] at w ⊢
    simp [w, eq_comm (a := 0)]
  simp only [Ends.Model.excess, X.probes, Nat.succ_ne_zero, if_false, Ex.val_add, Ex.val_sub, polled, c, a, if_true,
    Ends.Model.matched, p.ne',
    Ends.Model.enough, actedEx, foundEx, Ex.val_mul, P.overRows o, Ends.Model.alarm, liveEx,
    mul_add, ite_add_zero, sum_add_distrib,
    Ex.val_num, Ex.val_one, one_ne_zero]
  ring
end Readable.Direct
