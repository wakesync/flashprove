-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Plain
/- The same test, without walks past the end of a list. -/
open KL KL.Spec KL.Menu
namespace Consts.Sketch
variable (S : Sketch)
def seen : World := fun m l => ((S.level m).map fun q => bif Nat.ble q.2.2.length (l.headD 0) then q.2.1 else q.2.2.getD (l.headD 0) q.2.1).getD 0
theorem seen_eq : S.seen = headed S.level := funext₂ fun m l => congrArg (Option.getD · 0) <| congrArg (Option.map · _) <| funext fun q => by
  cases h : Nat.ble ..; · rfl
  exact (List.getD_eq_default _ _ (Nat.le_of_ble_eq_true h)).symm
def keeps' (a : Ex) (lo hi : ℤ) : Bool := (a.eased S.level).always S.last S.advice lo hi || a.names.any (·.key ∈ ["wide/words/last", "wide/words/rule"]) &&
  decide (a.listed S.level ∧ Spec.every (fun e => let x := a.val S.seen e; lo ≤ x ∧ x ≤ hi) a.free.dedup 0)
def zero' (a : Ex) : Bool := let b := pruned (S.off · ·) a; b = .num 0 || S.keeps' b 0 0 || S.keeps' a 0 0
theorem zero_eq : S.zero = S.zero' := by unfold zero' keeps'; rw [seen_eq]; rfl
end Consts.Sketch
