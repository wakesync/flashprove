-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnRide.lean: definitions and steps under 5 with roots, where the model, twin and bond fill their tables by rules of their own and the roots' rows are secret. -/
import KL.GlueRideServe
import KL.GlueBound
import KL.FinalOwn
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
variable {setup : Setup} (provider : Provider setup) (shown : ∀ guard, Option (Tied provider guard))
abbrev Provider.tie (i : {g // g ∈ provider.kinds shown}) := (shown i.1).get (List.mem_filter.1 i.2).2
/-- **What is kept beside weights and safeguard**: end tokens, a routine, and for each twin or bond the root's rows with any tables that meet its rules. -/
structure OwnRoots (safeguard : setup.Safeguard) (weights : setup.Weights) where
  endTokens : ClientRequest → List Token
  routine : Routine setup provider.plans safeguard weights
  hand : ∀ i, (provider.tie shown i).bound.Hand (routine.tables, weights, safeguard)
variable {provider shown} {safeguard : setup.Safeguard} {weights : setup.Weights} (own : OwnRoots provider shown safeguard weights) (budget : LinkBudget)
namespace OwnRoots
abbrev riding (i : {g // g ∈ provider.kinds shown}) : Ridden p128 setup.kernel.Secrets (setup.kernel.Both provider.planned) := (provider.tie shown i).bound.wide.pull fun _ => ⟨_, own.hand i⟩
end OwnRoots
namespace Proof
theorem riding_eq : provider.riding shown = fun i => (provider.tie shown i).bound.wide.pull fun x => ⟨_, (provider.tie shown i).hand x⟩ := funext fun _ => Tied.ridden_eq _
end Proof
/-- Each routine and all rows that match have such tables. -/
theorem ownRoots_exist (routine : Routine setup provider.plans safeguard weights) {guard} (t : Bound setup provider.plans guard) (rows : Rows)
    (equal : clip (t.root.half guard).shape rows = rows ∧ if guard then Bond.Equal t.root.pairs rows safeguard.1 else Bond.Equal t.root.pairs weights.1 rows) : ∃ hand : t.Hand (routine.tables, weights, safeguard), hand.rows = rows :=
  let W := routine.tables.mend provider.tables (fun _ _ => False) (weights, safeguard)
  let ⟨V, a, b⟩ := witnesses' (M := setup.meaning) (Proof.owed setup) t.accepted t.planned ⟨W.model, W.safe, W.index, W.carries, W.blank, 0, fun _ _ => False, 0⟩ (routine.meets.1.mend provider.meets.totals fun _ _ => False)
  ⟨⟨rows, equal, V, a, fun g s z e => b g s z safeguard e⟩, rfl⟩
end KL.Final
