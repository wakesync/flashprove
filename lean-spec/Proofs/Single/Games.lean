-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Single.Library
import Proofs.Standard.Oracle

/-! Small facts on runs. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Single
open Statements

theorem prob_map {α β : Type} {a : RandomizedAlgorithm α} {b : RandomizedAlgorithm β} (f : α → β) (e : ∀ h, b.run h = (a.run h).map f) :
    Prob b = fun T => Prob a (f ⁻¹' T) := by
  funext T; simp only [Prob, e, PMF.toOuterMeasure_map_apply]

theorem run_log {α : Type} (h : Hash) (a : RandomizedAlgorithm α) : (a.withTrace.run h).map (·.1) = a.run h := by
  induction a with
  | done => exact PMF.pure_map ..
  | query q next ih =>
    simp only [RandomizedAlgorithm.withTrace, RandomizedAlgorithm.run, RandomizedAlgorithm.bind_eq, RandomizedAlgorithm.run_bind, PMF.map_bind, PMF.pure_map]
    exact ih _
  | sample b next ih => simp only [RandomizedAlgorithm.withTrace, RandomizedAlgorithm.run, PMF.map_bind, ih]

theorem bound_map {α β : Type} (f : α → β) (a : RandomizedAlgorithm α) (n) : (a.bind fun x => .done (f x)).QueryBound n ↔ a.QueryBound n := by
  induction a generalizing n <;> cases n <;> simp only [RandomizedAlgorithm.bind, RandomizedAlgorithm.QueryBound, *]

end Proofs.Single
