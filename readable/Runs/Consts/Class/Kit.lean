-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Swift
/- The one-time rules by parts. -/
open KL KL.Bridge KL.Spec KL.Menu KL.Ends
namespace Consts.Class
theorem halves {α} {l : List α} {L : List (List α)} (n k) (a : l.take n = (L.take k).flatten) (b : l.drop n = (L.drop k).flatten) : l = L.flatten := by
  rw [← List.take_append_drop n l, a, b, ← List.flatten_append, List.take_append_drop]
theorem filtered {α} {p : α → Bool} {l t : List α} (n k) (a : (l.take n).filter p = t.take k) (b : (l.drop n).filter p = t.drop k) : l.filter p = t := by
  rw [← List.take_append_drop n l, List.filter_append, a, b, List.take_append_drop]
theorem appended {α} {a b t : List α} (k) (x : a = t.take k) (y : b = t.drop k) : a ++ b = t := by rw [x, y, List.take_append_drop]
def firstZero (a : Ex) : Bool := a.names.all fun n => starts (chars% "wide/first_") n.key || starts (chars% "mask/wide") n.key
def firstWithin (q : Nm × List Spec.Ix × ℤ × ℤ) : Bool := starts (chars% "wide/first_") q.1.key || decide (q.1.kind = .weight ∧ q.1.layer ≠ 0 ∧ String.ofList (q.1.key.toList.drop 5) ∈ ["q", "k", "v", "o", "second_o", "gate", "up", "down", "second_down", "router", "routed_gate", "routed_up", "routed_down"])
theorem drop_eq (s : String) (n) : String.ofList (s.toList.drop n) = (s.drop n).toString := String.toList_inj.1 (by simp)
variable [Depth] (b : Family) (D : Llama.Dial) (l : List Narrow.Line)
noncomputable def partsOf : List Rules := common (families D) :: (families D).map (·.once) ++ [(Narrow.more (levers D) l).rules, (budgeting Depth.budgets D).rules]
noncomputable def partOf (k : ℕ) : Rules := (partsOf D l).getD k {}
theorem absent_zero : (Reach.absentOf b).once.zero = (Reach.absentOf { b with once := {} }).once.zero ++ b.once.zero.filter firstZero := by
  unfold firstZero; simp only [Reach.absentOf, starts_eq, List.filter_nil, List.append_nil, Bool.decide_or, Bool.decide_eq_true]; rfl
theorem absent_within : (Reach.absentOf b).once.within = (Reach.absentOf { b with once := {} }).once.within ++ b.once.within.filter firstWithin := by
  unfold firstWithin; simp only [Reach.absentOf, starts_eq, drop_eq, List.filter_nil, List.append_nil, Bool.decide_or, Bool.decide_eq_true]
#raise firstZero firstWithin
variable {D l}
theorem once_parts (e : narrowing D = some l) (k : Depth.kinds = []) (n : (families D).length = 3) : ((body (families D)).narrowed (more D)).once = .all ((List.range 6).map (partOf D l)) := by
  have c : (more D).cut = {} := if_pos k
  have r : (more D).rules = { zero := (more D).cut.zeros } ++ ((Narrow.more (levers D) ((narrowing D).getD [])).rules ++ (budgeting Depth.budgets D).rules) := rfl
  have t : (more D).cutting = {} := by unfold Narrow.More.cutting; rw [c, ite_self]
  show (more D).cutting.once _ (.all (common _ :: (families D).map (·.once)) ++ (more D).rules) = _
  rw [t, r, c, e, Cut.once, if_neg (by simp [Cut.takes])]; unfold partOf partsOf
  obtain ⟨x, y, z, f⟩ := List.length_eq_three.1 n; rw [f]
  show Rules.mk _ _ _ = Rules.mk _ _ _; simp [Rules.all, List.range_succ, Cut.zeros]; exact ⟨rfl, rfl, rfl⟩
end Consts.Class
set_option maxHeartbeats 0 in
#raise Consts.Class.partOf
