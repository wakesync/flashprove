-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetup.lean: the scheme for one setup whose step 2 hashes programs, tapes and texts by the oracle. Inputs, planner, rules and relation are those of KL/KeyedSetup. -/
import KL.PickedUnder
import KL.OnceSchemeSetup
noncomputable section
namespace KL.Picked
open KL.Klv hiding turns
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve CommitAndProve.Preprocessing
open Lifetime (turns)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
namespace OneSetup
open Keyed.OneSetup (Planner PublicParameters Rules claims)
variable [Lifetime]
/-- The check of KL/OnceSchemeSetup, and the index reads no list of places. -/
structure Checked (pp : PublicParameters) : Prop extends pp.Passes where
  formed : pp.files.FormedOnce
  unlisted : pp.files.Unlisted
variable {pp : PublicParameters}
/-- The files with these bytes where digests stand. -/
def picked (passes : pp.Passes) (bytes : Seal) : Final.Picked := { bytes with setup := passes.setup, texts := pp.texts, statement := some pp.statement, read := ⟨_, _, passes.read⟩ }
/-- **Any way to write the digests**, with so many queries. -/
abbrev Sealer (asks : ℕ) : Type := PublicParameters → {step : Det Seal // FewAlg step asks Any}
/-- **Step 2** writes the digests and tests them, as klv keep does. -/
def digests {asks} (sealer : Sealer asks) (pp : PublicParameters) : Det (Seal × Bool) :=
  if passes : pp.Passes then (sealer pp).1.bind fun bytes => (Final.Once.tie (picked passes bytes)).bind fun tied => .done (bytes, tied) else .done (noBytes, false)
/-- **The indexer's check.** -/
def Takes (pp : PublicParameters) (d : Seal × Bool) : Prop := Checked pp ∧ d.2 = true ∧ (pp.files.sealed d.1).FormedOnce
variable {passes : pp.Passes} (bytes : Seal)
variable (passes) in
def index : Det (pp.Key → Paths.Indexed Tag) := ((pp.files.sealingUnder bytes).make passes.first).bind fun made => .done fun _ => made
def provider (rule : Keyed.OneSetup.Rule passes) : Stamps → Keyed.Provider (pp.files.Places × Tag) pp.files.Weights pp.files.Safeguard (pp.files.modesUnder bytes).model.Randomness (pp.files.partUnder bytes).Randomness :=
  Once.providerAt pp.files.kernel pp.planned (pp.files.names bytes) (pp.plans.links pp.files.schedules.pair) pp.trees bytes.batch.length (passes.first, someTag) (fun w s => (rule.routine w s).tables) rule.model
/-- The simulator of the service after each list of queries. It reads no rule. -/
abbrev Inner : Type 1 := ∀ (pp : PublicParameters), pp.Passes → Seal → Trace 256 → LinkingSimulator (Keyed.face (pp.files.Places × Tag)) (List ProofFiles) (List Bool × List ℕ) (List ℕ)
variable (inner : Inner)
/-- Keyed.Once.OneSetup.keyed, under these bytes. -/
def keyed (rule : Keyed.OneSetup.Rule passes) : NamedAfter 256 pp.Key pp.files.Weights pp.files.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired (pp.files.modesUnder bytes) id) := pp.files.outerUnder bytes; let part := pp.files.partUnder bytes; let Fits (_ : pp.files.Places × Tag) := pp.files.WellFormed
  madeAhead Y part Fits (provider bytes rule) pp.key (index passes bytes) (pp.files.extractorUnder bytes) (pp.files.safeguardExtractorUnder bytes)
    fun asked => Keyed.simulator (pp.files.modesUnder bytes) part Fits (Once.serving Y part (provider bytes rule)) _ (inner pp passes bytes asked) turns
def named (rules : Rules) (pp : PublicParameters) (d : Seal × Bool) : NamedAfter 256 pp.Key pp.files.Weights pp.files.Safeguard Request Unit :=
  .ifPasses (Takes pp d) fun takes => keyed d.1 inner (rules pp takes.1.toPasses)
/-- **The scheme**, for any planner, sealer and rules. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rules : Rules) : HashedScheme 256 claims :=
  NamedAfter.scheme (fun spec par => ⟨planner spec par, spec, par⟩) (fun pp => (digests sealer pp).asExperimentStep.toCommitAndProve) (named inner rules) Keyed.OneSetup.Par.requests Keyed.OneSetup.Par.links fun _ => turns
namespace Proof
open Picked.Proof Keyed.OneSetup.Proof Final.Proof Indexed.OneSetup.Proof
theorem tested {asks} (sealer : Sealer asks) (pp) : FewAlg (digests sealer pp) (asks + 138) Any := by
  unfold digests; split; swap; · trivial
  exact FewAlg.bind (sealer pp).2 (fun _ _ => FewAlg.bind (Final.Once.Brought.tie_few _) (fun _ _ => trivial) (by omega)) le_self_add
theorem tied {asks} {sealer : Sealer asks} {d hash} (takes : Takes pp d) (m : d ∈ ((digests sealer pp).asExperimentStep.toCommitAndProve.run hash).support) : (Final.Once.tie (picked takes.1.toPasses d.1)).evaluate hash = true := by
  rw [RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, PMF.mem_support_pure_iff, digests, dif_pos takes.1.toPasses, through_evaluate_bind, through_evaluate_bind] at m
  have e : d.1 = _ := congrArg Prod.fst m; have e' : d.2 = _ := congrArg Prod.snd m
  exact (congrArg (fun b => (Final.Once.tie (picked takes.1.toPasses b)).evaluate hash) e).trans (e'.symm.trans takes.2.1)
variable (checked : Checked pp)
include checked
theorem quiet : Quiet (Once.both (index checked.toPasses bytes) (pp.files.outerUnder bytes).make) 6 (2 ^ 49) :=
  (((Quiet.indexUnder checked.accepted bytes checked.formed.1 _).map _).both (Quiet.onceUnder bytes checked.formed.2.1)).mono le_rfl (by norm_num)
theorem indexed (h) (name : pp.Key) : (pp.files.sealingUnder bytes).Honest h ((index checked.toPasses bytes).evaluate h name) (pp.key name).1 := by
  rw [index, through_evaluate_bind]; exact Spun.honestAt _ _ checked.formed.1 ..
theorem honest (h) : let Y := pp.files.outerUnder bytes; Y.Honest h (Y.make.evaluate h) ∧ Check.at h (pp.files.takesUnder bytes (Y.make.evaluate h)) = some () :=
  Once.Proof.honestAt (Spun.formedOnceNamed _ checked.formed.2.1) _ _ _ _ h
omit checked
theorem falls {d} (takes : Takes pp d) (rule) {Ok : Hash → Prop} (ok : ∀ h, Ok h → (Final.Once.tie (picked takes.1.toPasses d.1)).evaluate h = true) :
    Falls (keyed d.1 inner (passes := takes.1.toPasses) rule) pp.relation 8 6 (2 ^ 49) Ok Wins (OpensOther model) (OpensOther guard) :=
  let x : Final.Once.Brings := ⟨picked takes.1.toPasses d.1, takes.2.2, Final.Once.Proof.unlistedAt takes.1.unlisted⟩
  fallsAhead (modes := pp.files.modesUnder d.1) (place := id) (Y := pp.files.outerUnder d.1) rfl (honest d.1 takes.1) (fun h name => (indexed d.1 takes.1 h name).taken) (quiet d.1 takes.1).pays (by decide)
    (fun c m => some ⟨x, c, Picked.Proof.moved d.1 m⟩) (fun h yes _ _ _ k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes⟩, wrong_moved k⟩)
    (fun w r => some ⟨x.1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel x.1 k⟩) (fun w (r : Picked.Proof.Coins) => some ⟨x.1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard x.1 k⟩
theorem servesBy {setup : Setup} (formed : setup.FormedOnce) (P : Final.Provider setup) {plans : Scrolls} (same : P.plans = plans) (routine : ∀ w s, Final.Routine setup plans s w) {model first budget} (renews : P.Renews budget) (w s made count) :
    let S := setup.kernel; let T := setup.schedules; let D := (setup.outerUnder bytes).direct made
    HoldsInEveryRun (running (Once.providerAt S (plans.plans T.pair) (setup.names bytes) (plans.links T.pair) (max S.forest S.atLink.forest) bytes.batch.length first (fun w s => (routine w s).tables) model made) budget w s) (limits (setup.Admitted ·.1) count) fun hash =>
      Keyed.Serves (Paths.held (setup.modesUnder bytes) D) (Paths.Direct.part (D true) (setup.partUnder bytes)) (fun _ => setup.ValidOutput) (fun _ => setup.IsVerdict) budget w s (endRule.on hash) := by
  subst same
  obtain ⟨⟨-, links, -, light, -⟩, -⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 0 0
  have := Once.Proof.servesAt (x := setup.names bytes) (n := bytes.batch.length) (trees := P.trees) (first := first) (model := model) (tables := fun w s => (routine w s).tables) made (Final.Proof.checked setup.accepted).1 (plannedAll P).1 (ownMeets P (routine w s)) formed.1
    (Final.Keyed.Proof.plansFree P) links light budget count (Valid := fun _ => setup.ValidOutput) (IsVerdict := fun _ => setup.IsVerdict) (fun m p o valid => (relation_iff setup w m.1 p o).2 valid) fun _ p o v right => (right_iff _ w s p o v).1 right
  rw [show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
  exact this
include checked
theorem pastes (made) (mode own model safeguard proof) : let Y := pp.files.outerUnder bytes
    FewAlg (Indexed.pasted (modes := Paths.held (pp.files.modesUnder bytes) (Y.direct made)) (place := id) (Y.inner.held (Y.direct made)) (Paths.Direct.part (Y.direct made true) (pp.files.partUnder bytes)) mode own model safeguard proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any :=
  have c := Final.Proof.checked checked.accepted
  Indexed.Proof.fewPasted (modes := Paths.held (pp.files.modesUnder bytes) ((pp.files.outerUnder bytes).direct made)) (place := id) (X := (pp.files.sealingUnder bytes).held _) (Once.Proof.fewHeld (x := pp.files.names bytes) made c.1.passes c.2.1 checked.formed.1 _) ..
/-- Under all bytes. -/
theorem complete (rule : Keyed.OneSetup.Rule checked.toPasses) : Preprocessing.Completeness pp.relation.withLinks (keyed bytes inner rule).linking.argument (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most; let passes := checked.toPasses; let Y := pp.files.outerUnder bytes
  have opens made : Opens (modes := pp.files.modesUnder bytes) (part := pp.files.partUnder bytes) (provider bytes rule made) := Once.Proof.opensAt (x := pp.files.names bytes) made
  refine Once.completeAhead (modes := pp.files.modesUnder bytes) (place := id) (Y := Y) (Valid' := fun _ => pp.files.ValidOutput) (IsVerdict' := fun _ => pp.files.IsVerdict) (Admits' := (pp.files.Admitted ·.1)) rfl (honest bytes checked) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => ⟨((Quiet.indexUnder checked.accepted bytes checked.formed.1 _).map _).few, pastes bytes checked x⟩) (indexed bytes checked) opens fun made => ?_
  refine Keyed.completeness (modes := Paths.held (pp.files.modesUnder bytes) (Y.direct made)) (part := Paths.Direct.part (Y.direct made true) (pp.files.partUnder bytes)) (provider := provider bytes rule made) (budget := budget pp) (admits := fun _ _ => (pp.files.Admitted ·.1))
    ⟨rfl, id, fun _ _ => rfl⟩ (Once.Proof.startsAt made rule.weightsAlone) (opens made) (Once.Proof.slotAt made) ⟨passes.requests.1, by omega, by omega⟩
    (fun w _ => takes w) (fun _ _ => ⟨(passes.first, someTag), Keyed.OneSetup.Proof.idle _⟩) (fun _ _ _ _ valid => valid.1) (fun _ w s _ _ _ _ valid => (oneVerdict passes.setup w s valid.1).unique) fun w s => ?_
  obtain ⟨P, same⟩ := served passes w
  exact servesBy bytes (setup := passes.setup) checked.formed P same rule.routine (renews same) w s made _
end Proof
/-- **Binding and soundness**, where the adversary picks public parameters and sealer from any family, after queries. -/
theorem soundForAnyInputs {Input : Type} (pp : Input → PublicParameters) {asks} (few : asks ≤ 2 ^ 32) (sealer : Input → Sealer asks) (rules : Rules) :
    let F : Family 256 (pp · |>.Key) (pp · |>.files.Weights) (pp · |>.files.Safeguard) fun _ => Request := ⟨fun _ => Seal × Bool, fun i => (digests (sealer i) (pp i)).asExperimentStep.toCommitAndProve, fun i d => (named inner rules (pp i) d).argument⟩
    let E i d := (named inner rules (pp i) d).extractor; let ε a b := pickedError (asks + 144) (a + b)
    F.Binding E ε ∧ F.Soundness (pp · |>.relation) E ε ∧ (F.linked fun i d => (named inner rules (pp i) d).linking).Soundness (pp · |>.relation.withLinks) (fun i d => (named inner rules (pp i) d).linking.extractor (E i d)) ε :=
  sound (broughtGame 0) (openGame Picked.Proof.model) (openGame Picked.Proof.guard) (fun i => .step (.of (Proof.tested (sealer i) (pp i)).queryBound))
    (fun _ _ => .ifPasses fun takes => Proof.falls inner takes _ fun _ => Proof.tied takes) (fun _ => (Picked.Proof.within (by omega) (by omega)).1) fun _ => (Picked.Proof.within (a := 0) (Nat.zero_le _) (by omega)).2
/-- **Binding and soundness with spec and parameters picked after queries**, for one setup. -/
theorem isSound (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rules : Rules) : let ε a b := pickedError (asks + 144) (a + b)
    (scheme inner planner sealer rules).IsSound (fun pp d => (named inner rules pp d).extractor) ε ε :=
  let ⟨a, b, c⟩ := soundForAnyInputs inner (fun i : _ × _ => ⟨planner i.1 i.2, i.1, i.2⟩) few (fun _ => sealer) rules; ⟨a, b, c⟩
/-- The check passes at the digests of each hash function. -/
def Admitted {asks} (sealer : Sealer asks) (pp : PublicParameters) : Prop := ∀ hash, Takes pp ((digests sealer pp).evaluate hash)
theorem givesKeys (planner : Planner) {asks} (sealer : Sealer asks) (rules : Rules) : let X := scheme inner planner sealer rules; X.GivesKeys fun spec par => Admitted sealer (X.derive spec par) := fun _ _ f =>
  ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
    ⟨(congrArg (fun X : NamedAfter .. => PrCoins f X.argument.index {none} = 0) (NamedAfter.ifPasses_pos takes)).mpr (keysAhead _ f),
    ⟨(takes.1.toPasses.first, 0)⟩, takes.1.requests.1⟩⟩
omit inner in
/-- **Some sealer serves all files that pass**, at each hash function, and under BLAKE2b it writes the files' own bytes. -/
theorem someSealer : ∃ sealer : Sealer 310, ∀ pp, Checked pp → Admitted sealer pp ∧ (digests sealer pp).evaluate blake2b = (pp.files.own, true) := by
  let anew {pp} (c : Checked pp) := (Final.Once.sealing c.toPasses.setup pp.texts (some pp.statement) ⟨_, _, c.read⟩).bind fun x => .done x.seal
  let step {pp} (c : Checked pp) : Det Seal := (Final.Once.tie (picked c.toPasses pp.files.own)).bind fun tied => bif tied then .done pp.files.own else anew c
  have few {pp} (c : Checked pp) : FewAlg (step c) 310 Any := FewAlg.bind (Final.Once.Brought.tie_few _) (fun b _ => by cases b; exacts [Indexed.Proof.few_map _ (few_back (Final.Once.sealing_few ..)), trivial]) (by decide)
  refine ⟨fun pp => if c : Checked pp then ⟨step c, few c⟩ else ⟨.done noBytes, trivial⟩, fun pp c => ?_⟩
  have runs h : ∃ b, (digests (fun pp => if c : Checked pp then ⟨step c, few c⟩ else ⟨.done noBytes, trivial⟩) pp).evaluate h = (b, (Final.Once.tie (picked c.toPasses b)).evaluate h) ∧ b = (step c).evaluate h :=
    ⟨_, by rw [digests, dif_pos c.toPasses, dif_pos c, through_evaluate_bind, through_evaluate_bind]; rfl, rfl⟩
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨b, e, is⟩ := runs h; rw [e]; rw [through_evaluate_bind] at is
    cases t : (Final.Once.tie (picked c.toPasses pp.files.own)).evaluate h <;> rw [t] at is
    · have k := Final.Once.sealing_passes c.toPasses.setup pp.texts (some pp.statement) ⟨_, _, c.read⟩ h ⟨c.formed, c.unlisted⟩
      have same : picked c.toPasses b = (Final.Once.sealing c.toPasses.setup pp.texts (some pp.statement) ⟨_, _, c.read⟩).evaluate h := by
        rw [is, cond_false, through_evaluate_bind]; simp only [Final.Once.sealing, evaluate_bind, evaluate_pure]; rfl
      dsimp only at k; rw [← same] at k; exact ⟨c, k.2.2, k.2.1.1⟩
    · obtain rfl : b = pp.files.own := is; exact ⟨c, t, c.formed⟩
  obtain ⟨x, same, u, ⟨v, w⟩, t⟩ := Final.Once.anyFiles_atTheProgram c.toPasses.setup c.read ⟨c.formed, c.unlisted⟩
  have t : (Final.Once.tie (picked c.toPasses pp.files.own)).evaluate blake2b = true := by
    rw [Final.Once.tie, Final.Picked.part, Final.Picked.modelPart, same, u, v, w] at t; exact t
  obtain ⟨b, e, is⟩ := runs blake2b; rw [through_evaluate_bind, t] at is
  obtain rfl : b = pp.files.own := is; rw [e, t]
/-- **Under the files' own bytes all steps are those of KL/OnceSchemeSetup**, whose verifier is the program's. -/
theorem atOwnBytes (rule : Keyed.OneSetup.Rule passes) : let X := keyed pp.files.own inner rule; let Y := Once.OneSetup.keyed rule
    X.argument = Y.argument ∧ X.linking ≍ Y.linking ∧ X.extractor ≍ Y.extractor := by
  let S := pp.files.kernel; let n := pp.files.schedules.describe.length
  let K (x : Names S.Mode) : NamedAfter 256 pp.Key pp.files.Weights pp.files.Safeguard Request Unit := madeAhead (modes := S.modesAt x n) (place := id) (S.outerAt x n pp.files.indexFrame pp.files.onceFrame) (Once.partAt S x n) (fun _ => pp.files.WellFormed)
    (Once.providerAt S pp.planned x (pp.plans.links pp.files.schedules.pair) pp.trees n (passes.first, someTag) (fun w s => (rule.routine w s).tables) rule.model) pp.key
    (((S.sealingAt x n pp.files.indexFrame).make passes.first).bind fun made => .done fun _ => made) pp.files.extractor pp.files.safeguardExtractor fun asked => Keyed.simulator _ _ _ _ _ (inner pp passes pp.files.own asked) turns
  have e : keyed pp.files.own inner rule = K S.ownNames := (show _ = K (pp.files.names pp.files.own) from rfl).trans (congrArg K pp.files.names_own)
  intro X Y; rw [show X = _ from e]; exact ⟨rfl, .rfl, .rfl⟩
end OneSetup
end KL.Picked
