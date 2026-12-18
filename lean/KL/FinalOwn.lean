-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwn.lean: statements 4 to 6 where each model has its own routine to fill the prover's tables. One simulator, named by setup and plans, serves all routines. -/
import KL.FinalRenewed
import KL.FinalRestored
import KL.FinalShapes
import KL.GlueRuns
import KL.GlueDrawn
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
noncomputable section
/-- **A routine** that fills the prover's tables for one safeguard and one model. It meets the rules and gives the verdicts there, and owes nothing elsewhere. -/
structure Routine (setup : Setup) (plans : Scrolls) (safeguard : setup.Safeguard) (weights : setup.Weights) where
  tables : setup.kernel.Witnesses
  meets : setup.kernel.MeetsAt (plans.plans setup.schedules.pair) setup.Admitted tables (weights, safeguard)
  verdicts : ∀ places texts slot, tables.verdict places (weights, safeguard) texts slot = setup.shownAt slot (setup.wholeVerdict places weights safeguard texts slot)
/-- **The simulators' provider**: chosen by setup and plans alone. -/
def Setup.standIn (setup : Setup) (plans : Scrolls) (served : ∃ provider : Provider setup, provider.plans = plans) : Provider setup := served.choose
namespace Provider
variable {setup : Setup} (provider : Provider setup)
abbrev standIn : Provider setup := setup.standIn provider.plans ⟨provider, rfl⟩
/-- The provider's own rule, at given secrets. -/
def routine (safeguard : setup.Safeguard) (weights : setup.Weights) : Routine setup provider.plans safeguard weights :=
  ⟨provider.tables, (provider.meets.at _).less fun _ _ => (provider.admits ..).2, (provider.verdicts · weights safeguard)⟩
variable {safeguard : setup.Safeguard} {weights : setup.Weights}
section
variable (routine : Routine setup provider.plans safeguard weights)
def unruledBy : Service setup.interface := (setup.kernel.scoredService provider.planned routine.tables provider.batchLimit (2 ^ 64) (2 ^ 64) provider.firstClass).service safeguard weights
/-- **The service with a routine.** Of the provider it reads plans and end tokens. -/
def serviceBy : Service setup.interface := (provider.unruledBy routine).underRule endRule
def renewingBy (budget : LinkBudget) : Service setup.interfaceWithLinks := ((setup.kernel.dressed provider.planned routine.tables provider.somePlaces provider.trees).linkingService
  (setup.kernel.later provider.planned routine.tables (provider.plans.links setup.schedules.pair) provider.somePlaces provider.trees) (weights, safeguard)).within budget
def serviceWithLinksBy (budget : LinkBudget) : Service setup.interfaceWithLinks := ((provider.renewingBy routine budget).underRule endRule).grading (setup.kernel.scores provider.firstClass weights)
end
variable {count : ℕ} (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights)
/-- For each index a safeguard and a routine. -/
abbrev Routines : Type := ∀ weights : setup.Weights, Σ safeguard, Routine setup provider.plans safeguard weights
def argumentAtPlacesBy (routines : provider.Routines) (weights : setup.Weights) : Argument 256 setup.Weights (List Token × List Token) Unit Commitment (setup.Weights × setup.kernel.Both provider.planned × Salts) ProofFiles :=
  (Single.system setup.kernel provider.planned (routines weights).2.tables (routines weights).1 provider.somePlaces).asArgument
/-- **The argument whose safeguard and routine follow the index.** -/
def argumentBy (routines : provider.Routines) : Argument 256 setup.Weights (List Token × List Token) Unit Commitment (setup.Weights × setup.kernel.Both provider.planned × Salts) setup.Proof where
  C weights := (provider.argumentAtPlacesBy routines weights).C weights
  P key text witness := ((provider.argumentAtPlacesBy routines key.1).P key text witness).bind fun files => .pure (provider.somePlaces, files, none, none)
  V commitment text proof := (setup.verify commitment text.1 text.2 proof).asExperimentStep.toCommitAndProve
end Provider
end
variable {setup : Setup} (provider standIn : Provider setup) (same : standIn.plans = provider.plans) {safeguard : setup.Safeguard} {weights : setup.Weights}
  (routine : Routine setup provider.plans safeguard weights)
namespace Proof
theorem ready : let S := setup.kernel; (S.passes ∧ S.Settled ∧ S.Rights ∧ 0 < S.classes) ∧ S.Planned provider.planned provider.tables provider.plans.certs provider.plans.tails := by
  have c := (checked setup.accepted).1; obtain ⟨⟨a, b, d, e⟩, -⟩ := Klv.honest_plain (S := setup.kernel) (planned provider) rfl rfl rfl
  exact ⟨⟨c.passes, Spun.settled c, ⟨fun s => (c.forces s).2.2, c.blind⟩, (by decide : 0 < 42).trans_eq (facts setup).1.symm⟩, a, b, ⟨(of_decide_eq_true (Bool.and_eq_true_iff.1 (planned provider)).2).1.1, d⟩, provider.meets, e⟩
theorem ownMeets : setup.kernel.MeetsAt provider.planned provider.tables.admits routine.tables (weights, safeguard) := routine.meets.less fun _ _ => (provider.admits ..).1
theorem ownReports : setup.kernel.reports routine.tables (weights, safeguard) = setup.kernel.reports provider.tables (weights, safeguard) :=
  funext₂ fun m _ => congrArg (List.map · _) (funext fun _ => (routine.verdicts ..).trans (provider.verdicts m weights safeguard ..).symm)
theorem ownTells : setup.kernel.tells routine.tables (weights, safeguard) = setup.kernel.tells provider.tables (weights, safeguard) := by unfold Spun.tells; rw [ownReports]
end Proof

/-! ## The statements -/

/-- With the provider's own rule these are the services of 4 to 6. The simulators' provider has the plans, and is one for all providers on them. -/
theorem ownRoutine_isTheService (safeguard weights) : provider.serviceBy (provider.routine safeguard weights) = provider.service safeguard weights ∧
    (∀ budget, provider.serviceWithLinksBy (provider.routine safeguard weights) budget = provider.serviceWithLinks budget safeguard weights) ∧
    (provider.argumentBy fun weights => ⟨safeguard, provider.routine safeguard weights⟩) = provider.argument safeguard ∧
    provider.standIn.plans = provider.plans ∧ ∀ other : Provider setup, other.plans = provider.plans → other.standIn = provider.standIn :=
  ⟨rfl, fun _ => rfl, rfl, Exists.choose_spec (p := fun x : Provider setup => x.plans = provider.plans) _, fun _ e => by simp only [Provider.standIn, e]⟩
include provider in
/-- A routine's tables have a type that speaks of all secrets. Any tables for one pair of secrets extend to it. -/
theorem ownTables_extend (branch once) (guardBranch : List Bytes → ℕ) (guardOnce : List Bytes → _) (index : List Bytes → _) (batch : List Bytes → _) (verdict)
    (carries : ∀ string, (setup.kernel.at string).Shaped (setup.kernel.full safeguard.1 (index string))) : ∃ tables : setup.kernel.Witnesses, let x := (weights, safeguard)
    tables.model.branch weights = branch ∧ tables.model.once weights = once ∧ (tables.verdict · x) = verdict ∧ ∀ string, tables.index string x = index string ∧ (tables.batch string · x) = batch string ∧
      ∀ rows, (tables.safe string).branch rows = guardBranch string ∧ (tables.safe string).once rows = guardOnce string :=
  let W := provider.tables
  ⟨⟨⟨fun _ => branch, fun _ => once, nofun, nofun, weights, nofun, nofun⟩, fun s => ⟨fun _ => guardBranch s, fun _ => guardOnce s, nofun, nofun, (W.safe s).blank, nofun, nofun⟩,
    fun s y => if y.2 = safeguard then index s else W.index s y, fun s y => by split; exacts [‹y.2 = _› ▸ carries s, W.carries s y], safeguard, fun s m _ => batch s m, W.admits, fun m _ => verdict m⟩,
    rfl, rfl, rfl, fun _ => ⟨if_pos rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
end KL.Final
