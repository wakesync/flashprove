-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Iop.Symbols

/-! The page's schedules carry the work and the leaf rules that the implementation keeps in a layout. -/

noncomputable section
namespace Proofs.Iop
open Statements Check
open HashCore.F128 (p128)
open FlashProve.Iop (Layout TreeRule)

def treeRule : LeafRule → TreeRule
  | .salted t => (.salted t false, false)
  | .whole fours => (.whole, fours)
  | .parts n => (.parts n, false)

theorem treeRule_leafRuleOf (n) : KL.treeOf n = treeRule (leafRuleOf n) := by
  unfold leafRuleOf
  split <;> try rfl
  next a b c d e => exact Prod.ext (KL.ruleOf.eq_6 n a c d e b) (beq_false_of_ne b)

/-- From its `i`-th oracle and `j`-th toss on, the verifier's rules and work are the layout's. -/
def Laid {α} (L : Layout) : Verifier α → ℕ → ℕ → Prop
  | .accept _, _, _ | .reject, _, _ => True
  | .message _ next, i, j | .query _ _ next, i, j => ∀ x, Laid L (next x) i j
  | .oracle _ f next, i, j => L.tree i = treeRule f.rule ∧ Laid L next (i + 1) j
  | .toss work _ next, i, j => L.work j = work ∧ ∀ x, Laid L (next x) i (j + 1)

theorem laid_steps (cfg gen rule) (L : Layout) (R : Schedule) (tree : ∀ i, L.tree i = treeRule (rule i)) (ms : List KL.Move) :
    ∀ z i j t held, (∀ n, L.work (j + n) = ((KL.tosses cfg ms z).map (·.1)).getD n 0) →
      Laid L (R.run (Before.stepsOf cfg gen rule ms z i) t held) i j := by
  have last (i j t held) : Laid L (R.run [] t held) i j := by unfold Schedule.run; split <;> trivial
  induction ms with
  | nil => exact fun _ _ _ _ _ _ => last ..
  | cons m ms ih =>
    intro z i j t held work
    cases s : KL.step cfg z m with
    | none => simp only [Before.stepsOf, s]; exact last ..
    | some z' =>
      cases m <;> simp only [Before.stepsOf, KL.tosses, s, List.nil_append] at work ⊢ <;> try exact ih _ _ _ _ _ work
      case draw => exact ⟨work 0, fun x => ih _ _ _ _ _ fun n => by rw [Nat.add_right_comm]; exact work (n + 1)⟩
      case send => exact fun x => ih _ _ _ _ _ work
      case commit => exact ⟨tree i, ih _ _ _ _ _ work⟩
      case query => exact fun x => ih _ _ _ _ _ work
      all_goals split <;> exact ih _ _ _ _ _ work

theorem laid_schedule (cfg gen rule) (L : Layout) (tree : ∀ i, L.tree i = treeRule (rule i)) (ms z t held)
    (work : ∀ n, L.work n = ((KL.tosses cfg ms z).map (·.1)).getD n 0) :
    let R := Before.scheduleOf cfg gen rule ms z; Laid L (R.run R.steps t held) 0 0 := by
  intro R
  have : R.steps = [] ∨ R.steps = Before.stepsOf cfg gen rule ms z 0 := by
    simp only [R, Before.scheduleOf]; split; exacts [.inl rfl, .inr rfl]
  obtain h | h := this <;> rw [h]
  · unfold Schedule.run; split <;> trivial
  · exact laid_steps cfg gen rule L R tree ms z 0 0 t held fun n => by rw [Nat.zero_add]; exact work n

end Proofs.Iop
