-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSlots.lean: KL/FinalKeyedSlots‡ and FinalKeyedOneSlot‡ under keys for batch and one-time files. -/
import KL.FinalOnceRooms
import KL.FinalOnce
import KL.OnceSlots
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
theorem Once.Proof.fromLe {I : Interface} {A B n sim s leak limits ε ε'} (k : Sealed.FromTables (I := I) (A := A) (B := B) n sim s leak limits ε) (le : ε ≤ ε') : Sealed.FromTables n sim s leak limits ε' := fun l m run => (k l m run).imp_left (·.trans le)
namespace Provider
variable {setup : Setup} (provider : Provider setup)
abbrev renewingAt {safeguard weights} (routine : Routine setup provider.plans safeguard weights) (budget : LinkBudget) (made : Stamps) := let bytes := setup.stamped setup.own made
  ((provider.taggedUnder bytes routine.tables provider.trees).linkingService (provider.renewingUnder bytes routine.tables provider.trees) (weights, safeguard)).within budget
end Provider
namespace Once
open Final.Proof Keyed.Proof
variable {setup : Setup} (formed : setup.FormedOnce) (provider standIn : Provider setup) (same : standIn.plans = provider.plans) {safeguard : setup.Safeguard} {weights : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
include formed same
attribute [local irreducible] Sealed.FromTables in
theorem Proof.renewedFrom [Lifetime] {budget} (renews : provider.Renews budget) (made q bitChecks) : let bytes := setup.stamped setup.own made
    Sealed.FromTables (I := turnsAt (setup.kernel.Mode × Tag)) (2 ^ 42) (fun T => ((standIn.taggedUnder bytes standIn.tables standIn.trees).linkingSimulator (standIn.renewingUnder bytes standIn.tables standIn.trees) T).within budget) (provider.renewingAt routine budget made)
      (leakWithLinks fun batch => setup.kernel.tells provider.tables (weights, safeguard) ⟨batch.mode.1, batch.members⟩) (Limits.withLinks ⟨(provider.tables.admits ·.1), Lifetime.turns, q, bitChecks⟩) (linkBound budget.links Lifetime.turns (q + 2 ^ 42) (tier setup.schedules.pair)) := by
  intro bytes
  rw [← ownTells provider routine, show provider.tables.admits = standIn.tables.admits from funext₂ fun _ _ => propext ((provider.admits ..).trans (standIn.admits ..).symm)]
  cases provider with | mk _ _ _ _ _ _ _ places => ?_
  cases same
  obtain ⟨⟨-, links, hopes, -, rare⟩, small⟩ := links_plain (S := setup.kernel) (planned standIn) renews.1 rfl rfl rfl renews.2.2.2 Lifetime.turns (q + 2 ^ 42)
  exact Proof.fromLe (Spun.linkedFrom (places, someTag) (setup.names bytes) bytes.batch.length (standIn.somePlaces, someTag) (checked setup.accepted).1 (plannedAll standIn).1 (ownMeets standIn routine) formed.1 (plansFree standIn) links hopes rare renews.2.1 (2 ^ 42) Lifetime.turns q bitChecks) small
end Once
end KL.Final
