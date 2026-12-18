-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLinkedTop.lean: one copy of the weights under the keys of several safeguards hides all, with links. -/
import KL.KeysModelLinked
import KL.KeysGuardL
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
variable {V Report : Type} {h : Hash}
variable {K : Keys V Report} {R : K.Links} {budget : LinkBudget} {x : K.Secrets} {bounds : HidingBounds} {sizes once : ProverSizes} {asks opens : ℕ}
/-- One step for the weights and two for each safeguard; each change of names pays for statements that are asked before they show. -/
def errorLinked (K : Keys V Report) (budget : LinkBudget) (bounds : HidingBounds) (sizes once : ProverSizes) (asks b q : ℕ) : ℝ≥0∞ :=
  (2 * K.n + 1) * linkedError bounds sizes once budget b (q + (K.firstCost budget once + b * turnCost sizes asks)) + 2 * (K.n + 1) * K.lateError budget sizes once asks b q
/-- **With links**: one budget counts renewals, and the batches under all keys since the last one. -/
theorem hidesLinked (g : R.Good budget x bounds sizes once asks opens) (some : Nonempty (Fin K.n)) (b q p) :
    (R.service budget x).world.SimulatedBy (R.simulator budget) (fun y => PMF.pure (K.tells x y)) ⟨K.takes, b, q, p⟩ (K.errorLinked budget bounds sizes once asks b q) := fun run => by
  let z (j : ℕ) : K.Secrets := (K.model.blank, fun k => if k.1 < j then (K.guard k).blank else x.2 k)
  let e := linkedError bounds sizes once budget b (q + (K.firstCost budget once + b * turnCost sizes asks)); let l := K.lateError budget sizes once asks b q
  have hops : ∀ j ≤ K.n, Below (R.service budget x).world (K.made budget x (z j) (K.begin (z j)) fun y _ => R.relink (z j) y) ⟨K.takes, b, q, p⟩ ((2 * j + 1) * e + 2 * (j + 1) * l) := fun j => by
    induction j with
    | zero =>
      have := (R.worlds budget x x _).1.1.trans (linked_model g some b q p)
      have e₀ : z 0 = (K.model.blank, x.2) := by simp [z]
      intro _ run E; rw [e₀]; exact (this run E).trans_eq (by push_cast; ring)
    | succ j ih =>
      intro lt
      have := (ih (Nat.le_of_lt lt)).trans (GuardL.step (z := z j) (k := ⟨j, lt⟩) g rfl (if_neg (lt_irrefl j)) b q p)
      rw [show ((z j).1, update (z j).2 ⟨j, lt⟩ (K.guard _).blank) = z (j + 1) from Prod.ext rfl (funext fun k => by
        by_cases c : k = ⟨j, lt⟩; · subst c; simp [z]
        have : k.1 ≠ j := fun u => c (Fin.ext u)
        exact (update_of_ne c ..).trans (if_congr (by omega) rfl rfl))] at this
      exact fun run E => (this run E).trans_eq (by push_cast; ring)
  have := ((hops K.n le_rfl).trans (R.worlds budget x (z K.n) _).2.2).near run
  rw [show z K.n = K.blank from Prod.ext rfl (funext fun k => if_pos k.2), Program.lazy, zero_add] at this
  exact this
end FlashProve.Compiler.Keys
