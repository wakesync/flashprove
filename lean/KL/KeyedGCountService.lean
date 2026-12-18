-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGCountService.lean: the budgets of KL/KeyedNotion and KL/KeyedGByKey are those of the service, with a bound on the turns. -/
import KL.KeyedGByKey
import KL.KeyedSystem
namespace KL.Keyed.Counting.Proof
open VerifiableInference
open CommitAndProve.Preprocessing (renewing byGroup)
open scoped Classical
theorem declines {Key Kit : Type} (turns : ℕ) (served : List (Key × Option Request)) (x : Key × Option Request) : let moves := List.map fun y : Key × Option Request => if y.2.isSome then Served.batch else .link
    (∀ budget : LinkBudget, renewing budget.links budget.batches turns served x ↔ served.length < turns ∧ budget.Allows (moves served) x.2) ∧
    ∀ (kit : Key → Kit) (budget : Kit → LinkBudget), byGroup kit turns (fun k => renewing (budget k).links (budget k).batches turns) served x ↔
      served.length < turns ∧ (budget (kit x.1)).Allows (moves (served.filter (kit ·.1 = kit x.1))) x.2 := by
  intro moves
  have links : ∀ l, (moves l).count .link = l.countP (·.2.isNone) := fun l => by
    induction l with
    | nil => rfl
    | cons y l ih => obtain ⟨_, _ | _⟩ := y <;> simpa [moves] using ih
  have batches : ∀ l, ((moves l).takeWhile (· ≠ .link)).count .batch = (l.takeWhile (·.2.isSome)).length := fun l => by
    induction l with
    | nil => rfl
    | cons y l ih => obtain ⟨_, _ | _⟩ := y <;> simp [moves] at ih ⊢; exact ih
  have one (served : List (Key × Option Request)) (budget : LinkBudget) : renewing budget.links budget.batches turns served x ↔ served.length < turns ∧ budget.Allows (moves served) x.2 := by
    obtain ⟨_, _ | _⟩ := x
    · exact and_congr .rfl (by rw [LinkBudget.Allows, links])
    · exact and_congr .rfl (by rw [LinkBudget.Allows, ← List.map_reverse]; exact iff_of_eq (congrArg (· < _) (batches _).symm))
  exact ⟨one served, fun kit budget => and_congr_right fun few => (one ..).trans (and_iff_right ((List.length_filter_le ..).trans_lt few))⟩
end KL.Keyed.Counting.Proof
