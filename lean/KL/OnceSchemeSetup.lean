-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeSetup.lean: the single theorem for one setup, with a key for each commitment. Inputs, planner, rules and relation are those of KL/KeyedSetup. -/
import KL.OnceSchemeSpun
noncomputable section
namespace KL.Keyed.Once
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve.Preprocessing
open Lifetime (turns)
open scoped ENNReal Classical
namespace OneSetup
open Keyed.OneSetup (Planner PublicParameters Rules claims)
variable [Lifetime]
/-- **The indexer's check**: that of KL/KeyedSetup and the form that keys ask of the batch's and the one-time programs. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes where
  formed : pp.files.FormedOnce
variable {pp : PublicParameters}
/-- **The provider** at these one-time indexes, before pasting. -/
def provider {passes : pp.Passes} (rule : Keyed.OneSetup.Rule passes) : Stamps → Keyed.Provider (pp.files.Places × Tag) pp.files.Weights pp.files.Safeguard pp.files.tagged.model.Randomness pp.files.safeguardPart.Randomness :=
  providerAt pp.files.kernel pp.planned pp.files.kernel.ownNames (pp.plans.links pp.files.schedules.pair) pp.trees pp.files.schedules.describe.length (passes.first, someTag) (fun w s => (rule.routine w s).tables) rule.model
/-- The service's simulator, named by the public parameters alone. -/
def inner (passes : pp.Passes) : LinkingSimulator (face (pp.files.Places × Tag)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  if served : ∃ provider : Final.Provider passes.setup, provider.plans = pp.plans then let standIn := passes.setup.standIn pp.plans served
    innerAt pp.files.kernel pp.planned pp.files.kernel.ownNames (pp.plans.links pp.files.schedules.pair) pp.trees pp.files.schedules.describe.length (standIn.somePlaces, someTag) pp.files.onceFrame standIn.tables
  else Keyed.OneSetup.idle
def keyed {passes : pp.Passes} (rule : Keyed.OneSetup.Rule passes) : Named 256 pp.Key pp.files.Weights pp.files.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired pp.files.tagged id) := pp.files.outer; let part := pp.files.safeguardPart; let Fits (_ : pp.files.Places × Tag) := pp.files.WellFormed
  let index := Indexed.OneSetup.index passes; let P := serving Y part (provider rule)
  (ahead Y part Fits (provider rule) pp.key index).named (Indexed.extractor Y.inner part Fits P pp.key index pp.files.extractor pp.files.safeguardExtractor)
    (Indexed.simulator Y.inner part Fits P pp.key index (Keyed.simulator pp.files.tagged part Fits P _ (inner passes) turns))
def named (rules : Rules) (pp : PublicParameters) : Named 256 pp.Key pp.files.Weights pp.files.Safeguard Request Unit := .ifPasses (Passes pp) fun passes => keyed (rules pp passes.toPasses)
/-- **The scheme**, for any planner and any rules. -/
def scheme (planner : Planner) (rules : Rules) : Scheme.WithLinks 256 claims :=
  Named.scheme (fun spec par => ⟨planner spec par, spec, par⟩) (named rules) Keyed.OneSetup.Par.requests Keyed.OneSetup.Par.links fun _ => turns
open Keyed.OneSetup.Proof Final.Proof
namespace Proof
open Indexed.OneSetup.Proof (takes)
section
variable {setup : Setup} (formed : setup.FormedOnce) (P : Final.Provider setup) {plans : Scrolls} (same : P.plans = plans) (routine : ∀ w s, Final.Routine setup plans s w) {model first budget} (renews : P.Renews budget) (w s)
include formed same renews
theorem servesBy (made count) : let S := setup.kernel; let T := setup.schedules; let D := setup.outer.direct made
    HoldsInEveryRun (running (providerAt S (plans.plans T.pair) S.ownNames (plans.links T.pair) (max S.forest S.atLink.forest) T.describe.length first (fun w s => (routine w s).tables) model made) budget w s) (limits (setup.Admitted ·.1) count) fun hash =>
      Serves (Paths.held setup.tagged D) (Paths.Direct.part (D true) setup.safeguardPart) (fun _ => setup.ValidOutput) (fun _ => setup.IsVerdict) budget w s (endRule.on hash) := by
  subst same
  obtain ⟨⟨-, links, -, light, -⟩, -⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 0 0
  have := Once.Proof.servesAt (x := setup.kernel.ownNames) (n := setup.schedules.describe.length) (trees := P.trees) (first := first) (model := model) (tables := fun w s => (routine w s).tables) made (checked setup.accepted).1 (plannedAll P).1 (ownMeets P (routine w s)) formed.1
    (Final.Keyed.Proof.plansFree P) links light budget count (Valid := fun _ => setup.ValidOutput) (IsVerdict := fun _ => setup.IsVerdict) (fun m p o valid => (relation_iff setup w m.1 p o).2 valid) fun _ p o v right => (right_iff _ w s p o v).1 right
  rw [show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
  exact this
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesBy (q) : let S := setup.kernel; let T := setup.schedules; let H := plans.plans T.pair; let L := plans.links T.pair; let trees := max S.forest S.atLink.forest
    ZeroKnowledgeBy ((innerAt S H S.ownNames L trees T.describe.length (P.somePlaces, someTag) setup.onceFrame P.tables).within budget)
      ((running (.behind setup.outer.make (providerAt S H S.ownNames L trees T.describe.length first (fun w s => (routine w s).tables) model)) budget w s).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun batch => S.tells (routine w s).tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(setup.Admitted ·.1), turns, q, q⟩)
      (linkBound budget.links turns (q + 2 ^ 42) (tier T.pair) + 1 / 2 ^ 250 + q * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  subst same
  obtain ⟨⟨-, u, v, -, y⟩, le⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 turns (q + 2 ^ 42)
  have := Once.Proof.hidesAt (x := setup.kernel.ownNames) (n := setup.schedules.describe.length) (first := first) (model := model) (tables := fun w s => (routine w s).tables) (checked setup.accepted).1 (plannedAll P).1 (ownMeets P (routine w s)) formed.1 (Final.Keyed.Proof.plansFree P) u v y renews.2.1 formed.2.1
    (Klv.honest_plain (S := setup.kernel) (planned P) rfl rfl rfl).2.2.2.2.1 setup.onceFrame (P.somePlaces, someTag) turns q
  rw [show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
  exact ZeroKnowledgeBy.mono' this (add_le_add (add_le_add le le_rfl) le_rfl)
end
variable {passes : pp.Passes} (rule : Keyed.OneSetup.Rule passes) (made : Stamps)
theorem starts : Starts (provider rule made) := Once.Proof.startsAt made rule.weightsAlone
theorem opens : Opens (modes := pp.files.tagged) (part := pp.files.safeguardPart) (provider rule made) := Once.Proof.opensAt (x := pp.files.kernel.ownNames) made
variable (formed : pp.files.FormedOnce)
include formed
theorem complete : CommitAndProve.Preprocessing.Completeness (tagged pp.key (fun _ : _ × Tag => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) (pp.files.Admitted ·.1) id)
    (heldLinks (modes := pp.files.tagged) pp.files.outer pp.files.safeguardPart (fun _ => pp.files.WellFormed) (provider rule) pp.key id made).argument (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most
  refine Keyed.completeness (modes := Paths.held pp.files.tagged (pp.files.outer.direct made)) (part := Paths.Direct.part (pp.files.outer.direct made true) pp.files.safeguardPart) (provider := provider rule made) (budget := budget pp) (admits := fun _ _ => (pp.files.Admitted ·.1)) ⟨rfl, id, fun _ _ => rfl⟩ (starts rule made) (opens rule made) (Once.Proof.slotAt made) ⟨passes.requests.1, by omega, by omega⟩
    (fun w _ => takes w) (fun _ _ => ⟨(passes.first, someTag), Keyed.OneSetup.Proof.idle _⟩) (fun _ _ _ _ valid => valid.1) (fun _ w s _ _ _ _ valid => (oneVerdict passes.setup w s valid.1).unique) fun w s => ?_
  obtain ⟨P, same⟩ := served passes w
  exact servesBy (setup := passes.setup) formed P same rule.routine (renews same) w s made _
omit made
theorem hidden : CommitAndProve.Preprocessing.ZeroKnowledge (tagged pp.key (fun _ : _ × Tag => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) (pp.files.Admitted ·.1) id)
    (Keyed.linking pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) (.behind pp.files.outer.make (provider rule)) (Indexed.OneSetup.Proof.names pp)).argument
    (renewing pp.par.links pp.par.requests turns) (Keyed.simulator pp.files.tagged _ _ (.behind pp.files.outer.make (provider rule)) _ (inner passes) turns).linked
    fun q => if q ≤ Indexed.Proof.most then linkBound pp.par.links turns (Indexed.Proof.most + 2 ^ 42) (tier pp.files.schedules.pair) + 1 / 2 ^ 250 + Indexed.Proof.most * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) else 1 := by
  refine Indexed.Proof.hiddenUpTo (budget := budget pp) (tells := fun w s batch => pp.files.kernel.tells (rule.routine w s).tables (w, s) ⟨batch.mode.1, batch.members⟩) (Once.Proof.starts (starts rule)) (by unfold Indexed.Proof.most; omega) (fun w _ => takes w)
    (fun w s name => told rule w s name.1) fun w s => ?_
  have some := served passes w
  rw [inner, dif_pos some]
  exact hidesBy (setup := passes.setup) formed _ some.choose_spec rule.routine (renews some.choose_spec) w s _
omit formed rule
theorem secure (passes : Passes pp) (rule : Keyed.OneSetup.Rule passes.toPasses) : (keyed rule).Secure pp.relation pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  have formed := passes.formed; have once := Final.Keyed.Proof.opensOnce passes.toPasses.setup; have counted := Indexed.OneSetup.Proof.counted (passes := passes.toPasses) formed.1; have few := Once.Proof.fewOnce formed.2.1 pp.files.onceFrame; have c := checked passes.accepted
  refine secureAhead (modes := pp.files.tagged) (place := id) (Y := pp.files.outer) (part := pp.files.safeguardPart) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict) (Admits := pp.files.Admitted) (model := pp.files.extractor) (safeguard := pp.files.safeguardExtractor)
    (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (Once.Proof.honestAt formed.2.1 _ _ _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) passes.requests.2.2 few (Once.Proof.fewPastesBy (x := pp.files.kernel.ownNames) · c.1.passes c.2.1 formed.2.1) (opens rule) (complete rule · formed)
    ⟨oneModel (modes := pp.files.tagged) (model := pp.files.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done ((passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))), oneSafeguard (modes := pp.files.tagged) once.2⟩
    (hidden rule formed) counted (fun x => Indexed.Proof.fewPasted (modes := Paths.held pp.files.tagged (pp.files.outer.direct x)) (place := id) (X := pp.files.sealing.held _) (Once.Proof.fewHeld (x := pp.files.kernel.ownNames) x c.1.passes c.2.1 formed.1 _))
    (Credit.Only.ruled (Q := Any) ((Final.Keyed.Proof.plainIndex formed.1 _).seq fun _ _ => trivial)) (Indexed.OneSetup.Proof.honest formed.1) (Final.Keyed.Proof.opensWithin (by norm_num))
    (Final.Once.Proof.afterOne passes.toPasses.setup formed (made := [passes.toPasses.first]) (by simp) ((Once.Proof.few_both counted.1 few.1).mono (fun _ => id) (by norm_num))
      fun h => (Once.Proof.asks_both ..).trans (congrArg (· ++ _) ((asks_bind ..).trans (by simp [Compiler.asks])))) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact Once.Proof.sums passes.links.2.2 (Lifetime.tiers _)
theorem givesKeys {passes : pp.Passes} {rule : Keyed.OneSetup.Rule passes} : (keyed rule).argument.GivesKeys := CommitKeys.givesKeys fun f => ⟨_, by simp only [Indexed.argumentBy, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl⟩
end Proof
/-- **The single theorem with a key for each commitment**, for one setup. -/
theorem isPreprocessingArgument (planner : Planner) (rules : Rules) :
    (scheme planner rules).IsSecure (fun spec par => Passes ((scheme planner rules).derive spec par)) (fun pp => (named rules pp).extractor) (fun pp => (named rules pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Named.scheme_isSecure (fun _ _ => Named.ifPasses_secure fun passes => Proof.secure passes _) fun _ _ passes => ⟨(Named.ifPasses_givesKeys fun _ => Proof.givesKeys).2 passes, ⟨(passes.first, 0)⟩, passes.requests.1⟩
end OneSetup
end KL.Keyed.Once
