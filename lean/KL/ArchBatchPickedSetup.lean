-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedSetup.lean: batches for one setup whose step 2 hashes by the oracle, with inputs, model and constraints picked after queries. The errors are those of KL/ArchPickedAll.
Limits. Those at the heads of KL/ArchBatchTop and KL/PickedSetupTop, but that inputs and secrets are fixed before the oracle. Tables follow one rule, with fresh draws. -/
import KL.ArchBatchPickedAhead
import KL.ArchBatchPickedFrom
import KL.ArchBatchTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve (BatchOf Trace)
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Keyed.Once (stamped providerAt later earlier plainError)
open KL.Picked (Quiet FallsByKey Wins)
open Lifetime (turns)
theorem slottedUnder (setup : Setup) (bytes mode) : Slotted ((setup.modesUnder bytes).at mode) := let k := slotted setup mode; ⟨k.form, k.slots, k.words⟩
theorem fewBatchUnder (setup : Setup) (formed : setup.Formed) (bytes mode sealed cs files kept) : Few (((setup.sealingUnder bytes).key mode sealed).batch cs files kept) (2 ^ 50) Any := by
  have c := Final.Proof.checked setup.accepted; have calls : setup.kernel.calls ≤ 2 ^ 48 := c.2.1
  obtain ⟨a, n, le, light, -, small, y⟩ := Guarded.Formed.few_parts (Spun.formedNamed (setup.names bytes) formed) bytes.batch.length bytes.indexFrame setup.kernel.bareKinds id (Pair.passes_named _ _ c.1.passes) mode sealed
  replace le : a + n ≤ 2 * setup.kernel.calls + 4 := le
  rw [Paths.Key.batch, map_eq_pure_bind]
  refine Counted.step (a := n + 2 ^ 47) (P := Any) (few_le (Paths.few_by light (c := 2 ^ 47) (fun s o d d' t roots k => ?_) ..) (Nat.add_le_add_right (Nat.sub_le ..) _)) (fun _ _ => done trivial) (by omega)
  obtain ⟨v, _, _, e, z⟩ := y s o d d'
  exact e ▸ Costs.few' z (List.forall_mem_append.2 ⟨k, List.forall_mem_singleton.2 small⟩)
section
open Indexed.Rooms (place)
open KL.Picked.Kits (modes)
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} (bytes : rooms.Seal)
theorem Rooms.slottedUnder (mode) : Slotted ((modes bytes).at (place rooms mode)) := let k := InBatches.slottedUnder (rooms.setup mode.1.1) (bytes.at mode.1.1) (mode.1.2, mode.2); ⟨k.form, k.slots, k.words⟩
theorem Rooms.fewBatchUnder (formed : rooms.Formed) (m sealed cs files kept) : Few (((rooms.sealingUnder bytes).key m sealed).batch cs files kept) (2 ^ 50) Any := by
  have := InBatches.fewBatchUnder (rooms.setup m.1.1) (formed m.1.1).1 (bytes.at m.1.1) (m.1.2, m.2) sealed cs files kept
  let S := rooms.roomUnder bytes m.1.1; let K := ((rooms.setup m.1.1).sealingUnder (bytes.at m.1.1)).key (m.1.2, m.2) sealed
  exact (Final.Rooms.Keyed.Proof.onceUnder bytes (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Few (Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs files kept) (2 ^ 50) Any) m.1.1).mp this
end
variable [Lifetime]
namespace OneSetup.Under
open Keyed.OneSetup (PublicParameters)
open Keyed.OneSetup.Proof Final.Proof AsRun.Proof
open KL.Picked.OneSetup (Checked provider)
variable {pp : PublicParameters} (passes : pp.Passes) (bytes : Seal)
/-- One index serves all places. -/
def index : DeterministicOracleAlgorithm (pp.files.Places → Paths.Indexed Tag) := ((pp.files.sealingUnder bytes).make passes.first).bind fun made => .done fun _ => made
/-- **The simulator of the service**, under these bytes and begun on given answers. It reads no rule. -/
def inner (l : Trace 256) : BySlot (pp.files.Places × Tag) :=
  if served : ∃ provider : Final.Provider passes.setup, provider.plans = pp.plans then
    let standIn := passes.setup.standIn pp.plans served; let S := pp.files.kernel; let x := pp.files.names bytes; let n := bytes.batch.length; let first := (standIn.somePlaces, someTag)
    slotsFrom (T := Spun.dressedTypes (S.tagged 0) pp.planned) ((S.named x).makeOnce (pp.files.sealed bytes).onceFrame) (fun made => S.dressedTagged pp.planned standIn.tables first pp.trees (stamped S x made) n)
      (fun made => S.laterTagged pp.planned standIn.tables (pp.plans.links pp.files.schedules.pair) first pp.trees (stamped S x made) n) ⟨pp.par.links, pp.par.requests⟩ l
  else idleBySlot
variable {passes}
def keyed (rule : Keyed.OneSetup.Rule passes) : BatchedAfter 256 pp.files.Places pp.files.Weights pp.files.Safeguard Asked Unit Unit :=
  madeAfter (modes := pp.files.modesUnder bytes) (place := id) (pp.files.outerUnder bytes) (pp.files.partUnder bytes) (fun _ => pp.files.WellFormed) (provider bytes rule) id (index passes bytes)
    (pp.files.extractorUnder bytes) (pp.files.safeguardExtractorUnder bytes) (inner passes bytes) turns
theorem begins (rule : Keyed.OneSetup.Rule passes) (made) : AsRun.Begins (provider bytes rule made) := let S := pp.files.kernel
  begins_ofHonest (fun _ _ => rfl) (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _) (fun _ _ => rfl) Nat.one_pos fun w s r =>
    (congrArg (fun t : Witness S.model => Keyed.Once.modelProver (S.under (stamped S (pp.files.names bytes) made) bytes.batch.length) pp.planned { t with } w r) (rule.weightsAlone w s) :)
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem hidesBy {l : QueryLog} {setup : Setup} (formed : setup.FormedOnce) (P : Final.Provider setup) {plans : Scrolls} (same : P.plans = plans) (routine : ∀ w s, Final.Routine setup plans s w) {model first budget} (renews : P.Renews budget) (w s x n frames)
    (le : l.length + 2 ^ 42 ≤ earlier) : let S := setup.kernel; let T := setup.schedules; let H := plans.plans T.pair; let L := plans.links T.pair; let trees := max S.forest S.atLink.forest; let one := (P.somePlaces, someTag)
    let p := providerAt S H x L trees n first (fun w s => (routine w s).tables) model
    (∀ y, AsRun.Begins (p y)) → Hidden l (slotsFrom (T := Spun.dressedTypes (S.tagged 0) H) ((S.named x).makeOnce frames) (fun made => S.dressedTagged H P.tables one trees (stamped S x made) n) (fun made => S.laterTagged H P.tables L one trees (stamped S x made) n) budget l).perAsk
      (bySlot (.behind ((S.named x).makeOnce frames) p) budget w s) (slotLeak (leakWithLinks fun batch => S.tells P.tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(setup.Admitted ·.1), turns, later, later⟩)
      (linkBound budget.links turns (later + earlier) (tier T.pair) + (later + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + stuckAt l) := by
  subst same
  intro S T H L trees one p begins
  obtain ⟨⟨-, u, v, -, y⟩, k⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 turns (later + earlier)
  refine slotsFrom_hides (T := Spun.dressedTypes (S.tagged 0) H) _ _ (fun _ _ => (Klv.honest_plain (S := setup.kernel) (planned P) rfl rfl rfl).2.2.2.2.1) ((Spun.formedOnceNamed x formed.2.1).few_make _).queryBound le (fun z => still_within (begins z w s).2.1 _) fun z => ?_
  have := fromLe (Spun.linkedFrom first (stamped S x z) n one (checked setup.accepted).1 (plannedAll P).1 (ownMeets P (routine w s)) formed.1 (Final.Keyed.Proof.plansFree P) u v y renews.2.1 earlier turns later (later + turns)) k
  rw [ownTells P, show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
  exact this
variable (checked : Checked pp) (rule : Keyed.OneSetup.Rule checked.toPasses)
theorem quiet : Quiet (index checked.toPasses bytes) 2 (2 ^ 48) := (Quiet.indexUnder checked.accepted bytes checked.formed.1 _).map _
theorem indexed (h name) : (pp.files.sealingUnder bytes).Honest h ((index checked.toPasses bytes).evaluate h name) name := by
  rw [index, through_evaluate_bind]; exact Spun.honestAt _ _ checked.formed.1 ..
theorem held (made) : let D := (pp.files.outerUnder bytes).direct made
    Completeness (withTags Tag (forBatches pp)).withLinks (directLinked (Paths.held (pp.files.modesUnder bytes) D) (Paths.Direct.part (D true) (pp.files.partUnder bytes)) (fun _ => pp.files.WellFormed) (provider bytes rule made) (tagged id id)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most; let passes := checked.toPasses
  intro D
  refine directServes (modes := Paths.held (pp.files.modesUnder bytes) D) (part := Paths.Direct.part (D true) (pp.files.partUnder bytes)) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict)
    (budget := budget pp) (admits := fun _ _ _ => (pp.files.Admitted ·.1)) (.same _) rfl (fun _ => Once.Proof.startsAt made rule.weightsAlone) (Once.Proof.opensAt (x := pp.files.names bytes) made) (fun _ => inOrder_ofHonest fun _ _ _ _ _ => rfl) ⟨passes.requests.1, by omega⟩
    (fun _ w s name => OneSetup.Proof.asks w s name.1) (fun _ _ _ => ⟨(passes.first, someTag), Keyed.OneSetup.Proof.idle _⟩) (fun _ _ _ _ valid => valid.1) (fun _ w s _ _ _ _ valid => (oneVerdict passes.setup w s valid.1).unique) fun _ w s => ?_
  obtain ⟨P, same⟩ := served passes w
  exact KL.Picked.OneSetup.Proof.servesBy bytes (setup := passes.setup) checked.formed P same rule.routine (renews same) w s made _
theorem hides : (keyed bytes rule).named.Hides (forBatches pp) (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) turns (2 ^ 56) (2 ^ 64) plainError 3 := by
  have formed := checked.formed; have c := Final.Proof.checked checked.accepted; let passes := checked.toPasses; let Y := pp.files.outerUnder bytes
  have one := quiet bytes checked; have once := Quiet.onceUnder bytes formed.2.1
  refine hidesAfter (modes := pp.files.modesUnder bytes) (place := id) (Y := Y) (each := 4 + (2 ^ 49 + 4 + 2 ^ 47)) (most := later) rfl (KL.Picked.OneSetup.Proof.honest bytes checked) ⟨once.few, once.plain⟩
    (Once.Proof.fewPastesBy (x := pp.files.names bytes) · c.1.passes c.2.1 formed.2.1)
    ⟨one.few, Indexed.Proof.fewPasted (modes := pp.files.modesUnder bytes) (place := id) (X := pp.files.sealingUnder bytes) (Once.Proof.fewPasteAt (x := pp.files.names bytes) c.1.passes c.2.1 formed.1 _)⟩
    (KL.Picked.OneSetup.Proof.pastes bytes checked) one.plain (indexed bytes checked) (Once.Proof.opensAt (x := pp.files.names bytes)) (held bytes checked rule) (by norm_num)
    (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); have := Lifetime.least; unfold later; omega) (fun l le => ?_) fun _ => sumsAt passes.links.2.2 (Lifetime.tiers pp.files.schedules.pair)
  refine directHidesAt (budget := budget pp) (Mirrors.plain (modes := pp.files.modesUnder bytes) (part := pp.files.partUnder bytes) (Keyed.Once.Proof.starts fun made => Once.Proof.startsAt made rule.weightsAlone) (Proof.stillBehind (begins bytes rule)) _)
    (admits := fun _ _ => (pp.files.Admitted ·.1)) slotsFit (fun w s name batch a b => let k := OneSetup.Proof.asks w s name.1 batch a b; let stand := passes.setup.standIn pp.plans (served passes w)
      ⟨⟨k.1, OneSetup.Proof.few stand k.1⟩, OneSetup.Proof.told stand k.1 k.2⟩) fun w s => ?_
  have some := served passes w
  rw [inner, dif_pos some]
  exact hidesBy (l := l) (setup := passes.setup) formed _ some.choose_spec rule.routine (renews some.choose_spec) w s _ _ _ (by have := Lifetime.least; unfold earlier; omega) (begins bytes rule)
omit bytes checked rule
open KL.Picked.Proof in
theorem falls {d} (takes : KL.Picked.OneSetup.Takes pp d) (rule) {Ok : Hash → Prop} (ok : ∀ h, Ok h → (Final.Once.tie (KL.Picked.OneSetup.picked takes.1.toPasses d.1)).evaluate h = true) :
    FallsByKey (keyed d.1 (passes := takes.1.toPasses) rule).named (forBatches pp) (fun _ => ()) (8 + 0) 6 (2 ^ 49) Ok Wins (OpensOther model) (OpensOther guard) Wins :=
  let x : Final.Once.Brings := ⟨KL.Picked.OneSetup.picked takes.1.toPasses d.1, takes.2.2, Final.Once.Proof.unlistedAt takes.1.unlisted⟩
  fallsAfter (modes := pp.files.modesUnder d.1) (place := id) (Y := pp.files.outerUnder d.1) rfl (KL.Picked.OneSetup.Proof.honest d.1 takes.1) (fun h name => (indexed d.1 takes.1 h name).taken)
    (((quiet d.1 takes.1).both (Quiet.onceUnder d.1 takes.1.formed.2.1)).mono le_rfl (by norm_num)).pays (by decide)
    (fun c m => some ⟨x, c, KL.Picked.Proof.moved d.1 m⟩) (fun h yes _ _ _ k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes⟩, wrong_moved k⟩)
    (fun w r => some ⟨x.1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel x.1 k⟩) (fun w (r : KL.Picked.Proof.Coins) => some ⟨x.1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard x.1 k⟩
end OneSetup.Under
end KL.Keyed.InBatches
namespace KL.Arch.InBatches.Picked.OneSetup
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open CommitAndProve.Architecture.FromKeyed (hashedInBatches hashedInBatches_isSecure)
open KL.Picked (broughtGame openGame pickedError FallsByKey)
open Keyed.OneSetup (Planner PublicParameters Rules)
open KL.Picked.OneSetup (Sealer digests Admitted)
open InBatches.OneSetup (Placings onBatches)
open Keyed.InBatches.OneSetup
open Lifetime (turns)
variable [Lifetime] {pp : PublicParameters} {passes : pp.Passes}
def roomKeys (bytes : Seal) (rule : Keyed.OneSetup.Rule passes) : RoomKeys (Under.keyed bytes rule).argument fun _ => () := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun _ => passes.first) id (.refl _) (.refl _)
def keyed (bytes : Seal) (rule : Keyed.OneSetup.Rule passes) (placing : Placing fun _ : pp.files.Places => ()) : BatchedAfter 256 Unit pp.files.Weights pp.files.Safeguard Request (List (pp.files.Places × Unit)) Unit :=
  (Under.keyed bytes rule).moved (placing.seats fun _ => pp.files.allows) (roomKeys bytes rule)
def named (rules : Rules) (placings : Placings) (pp : PublicParameters) (d : Seal × Bool) : BatchedAfter 256 Unit pp.files.Weights pp.files.Safeguard Request (List (pp.files.Places × Unit)) Unit :=
  .ifPasses (KL.Picked.OneSetup.Takes pp d) fun takes => keyed d.1 (rules pp takes.1.toPasses) (placings pp takes.1.toPasses)
/-- **The scheme**, for any planner, sealer, rules and law of the places. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rules : Rules) (placings : Placings) : Architecture.HashedBatches 256 (onBatches placings) :=
  hashedInBatches _ (fun spec par => ⟨planner spec par, spec, par⟩) (fun pp => (digests sealer pp).asExperimentStep.toCommitAndProve) (fun _ _ => ()) (named rules placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
theorem faithful (bytes : Seal) (rule : Keyed.OneSetup.Rule passes) : (roomKeys bytes rule).Faithful :=
  InBatches.Proof.faithful (modes := pp.files.modesUnder bytes) (place := id) (model := pp.files.extractorUnder bytes) (safeguard := pp.files.safeguardExtractorUnder bytes) (inner := Under.inner passes bytes []) (count := turns) fun _ _ => by rw [Under.index, through_evaluate_bind]; rfl
/-- **Batches for one setup, with all picks after queries.** -/
theorem isSecure (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rules : Rules) (placings : Placings) : let ε a b := pickedError (asks + 144) (a + b)
    (scheme planner sealer rules placings).IsSecure (fun spec par => Admitted sealer ⟨planner spec par, spec, par⟩) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  refine hashedInBatches_isSecure (t := 0) (loud := 6) (all := 2 ^ 49) (v := 2 ^ 51) (n := 2 ^ 56) (β := pickedError (asks + 144)) (ε := pickedError (asks + 144)) (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (broughtGame 0)
    (fun pp => .step (.of (KL.Picked.OneSetup.Proof.tested sealer pp).queryBound)) (by omega) (fun q => ?_) Keyed.Once.plainError_le (fun pp d => ?_) fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : BatchedAfter .. => X.argument.GivesKeys) (BatchedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 Keyed.InBatches.keysAfter), ⟨⟨()⟩, fun _ => ⟨(), rfl⟩⟩, InBatches.Proof.some, fun _ => takes.1.requests.1⟩⟩
  · have a := (KL.Picked.Proof.within (paid := asks + 144) (q := q) (a := asks + 138 + 6) (n := asks + 138 + 2 ^ 49) (by omega) (by omega))
    have b := (KL.Picked.Proof.within (paid := asks + 144) (q := q) (a := 0) (n := asks + 138 + 2 ^ 49 + 7 * 2 ^ 48) (by omega) (by omega)).2
    exact ⟨⟨a.1, a.2, a.2⟩, a.1, by rwa [show q + (asks + 138 + 2 ^ 49 + 7 * 2 ^ 48) + 2 ^ 48 = q + (asks + 138 + 2 ^ 49) + 2 ^ 51 by omega] at b⟩
  refine BatchedAfter.ifPasses_cases (fun X => FallsByKey X.named _ _ _ _ _ _ _ _ _ _ ∧ X.named.Hides _ _ _ _ _ _ _ _ _ ∧ X.Blind ∧ X.Apart _ _) (fun takes => ?_) ⟨BatchedAfter.refusing_falls, BatchedAfter.refusing_hides, BatchedAfter.refusing_blind, BatchedAfter.refusing_apart⟩
  have passes := takes.1.toPasses
  simp only [Architecture.FromKeyed.below, onBatches, dif_pos passes, exists_prop_of_true passes]
  exact movedAfter (R := Keyed.InBatches.relation id (fun _ => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) pp.files.Admitted) (R' := Arch.OneSetup.relation Arch.OneSetup.alone pp) (placing := placings pp passes) (allows := fun _ => pp.files.allows) (group := fun _ => ())
    (faithful d.1 _) (fun _ _ _ _ => Arch.Proof.holds_iff) ⟨Under.falls takes _ fun _ => KL.Picked.OneSetup.Proof.tied takes, Under.hides d.1 takes.1 _, Keyed.InBatches.blindAfter,
      Keyed.InBatches.apartAfter (modes := pp.files.modesUnder d.1) (place := id) (Y := pp.files.outerUnder d.1) (Keyed.InBatches.slottedUnder passes.setup d.1) (Keyed.InBatches.fewBatchUnder passes.setup takes.1.formed.1 d.1) le_rfl⟩
end KL.Arch.InBatches.Picked.OneSetup
