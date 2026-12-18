-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedRooms.lean: batches for rooms whose step 2 hashes by the oracle, with inputs, model and constraints picked after queries. The errors are those of KL/ArchPickedAll.
Limits. Those at the heads of KL/ArchBatchTop and KL/PickedRoomsTop, but that inputs and secrets are fixed before the oracle. Tables follow one rule, with fresh draws. -/
import KL.ArchBatchPickedSetup
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Rooms.Under
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve (BatchOf Trace)
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Keyed.Once (later earlier plainError)
open KL.Picked (Quiet FallsByKey Wins)
open KL.Picked.Kits (modes part weightsOf safeguardOf)
open KL.Picked.Rooms (Checked serving provider)
open Keyed.Rooms (PublicParameters)
open Indexed.Rooms (Tagged place)
open AsRun.Proof
open AsRun.Rooms.Proof (own fit fitTagged)
open Lifetime (turns)
variable [Lifetime]
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds}
/-- The simulator of the rooms' service, at any first step and names. -/
def innerBelow (staff : rooms.Staff) (first : DeterministicOracleAlgorithm Stamps) (N : Stamps → Names staff.tagged.Mode) (budget : LinkBudget) (l : Trace 256) : BySlot (Tagged rooms) :=
  slotsFrom (T := staff.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (protocol := fun made => (staff.tagged.best.named (N made)).firstAt) first
    (fun made => Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (N made)) (fun made => Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (N made)) budget l
theorem across (formed : rooms.FormedOnce) {w : rooms.Weights} {s : rooms.Safeguard} (C standIn : rooms.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) (N more q u) :
    Sealed.FromTables (I := turnsAt C.tagged.Mode) more (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget N) (Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget N (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, q, u⟩) (linkBound budget.links turns (q + more) (2 ^ 51)) := by
  obtain ⟨-, a, b⟩ := Final.Rooms.Proof.steady C; have r := Final.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keyed.Proof.steady formed.1 standIn; have e := Final.Keyed.Proof.idle formed.1 standIn
  generalize standIn.blank = z at e ⊢
  obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
  exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns q u (w, s) _
omit [Lifetime] in
theorem beginsBy (bytes : rooms.Seal) {staff : rooms.Staff} (routines : Keyed.Rooms.Routines staff) (made) : AsRun.Begins (provider bytes routines made) :=
  begins_ofHonest (fun _ _ => rfl) (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _) (fun _ _ => rfl) Nat.one_pos fun w s r => let C := staff.tagged.named (rooms.namesTagged (rooms.stamped bytes made))
    (congrArg (fun t : Witness (rooms.setup 0).kernel.model => Keyed.Once.modelProver C.S C.H { t with } w r) (routines.weightsAlone w s) :)
end
variable {pp : PublicParameters} (passes : pp.Passes) (bytes : passes.rooms.Seal)
/-- **The simulator of the service**, under these bytes and begun on given answers. It reads no rule. -/
def inner (l : Trace 256) : BySlot (Tagged passes.rooms) := let rooms := passes.rooms
  if some : Nonempty pp.Weights then innerBelow (passes.staff some) (rooms.outerUnder bytes).make (fun made => rooms.namesTagged (rooms.stamped bytes made)) ⟨pp.par.links, pp.par.requests⟩ l else idleBySlot
abbrev index := KL.Picked.Rooms.index bytes fun name : pp.Mode => name.1
variable (rule : passes.Rule)
def keyed : BatchedAfter 256 pp.Mode pp.Weights pp.Safeguard Asked Unit Unit :=
  madeAfter (modes := modes bytes) (place := place _) (passes.rooms.outerUnder bytes) (part bytes) (fun m => (pp.room m.1).WellFormed) (serving passes bytes rule) id (index passes bytes) (weightsOf bytes) (safeguardOf bytes) (inner passes bytes) turns
theorem serving_eq (made some) : serving passes bytes rule made = provider bytes (rule some) made := dif_pos some
theorem starts (made) : Starts (serving passes bytes rule made) := fun w => (serving_eq passes bytes rule made ⟨w⟩ ▸ KL.Picked.Rooms.Proof.starts bytes (rule ⟨w⟩) made : Starts (serving passes bytes rule made)) w
theorem begins (made) : AsRun.Begins (serving passes bytes rule made) := fun w => (serving_eq passes bytes rule made ⟨w⟩ ▸ beginsBy bytes (rule ⟨w⟩) made : AsRun.Begins (serving passes bytes rule made)) w
theorem inOrder (made) : InOrder (serving passes bytes rule made) := fun w => (serving_eq passes bytes rule made ⟨w⟩ ▸ inOrder_ofHonest fun _ _ _ _ _ => rfl : InOrder (serving passes bytes rule made)) w
theorem service (made budget w s) : ((serving passes bytes rule made).service w s).within budget = (own rule w s).bareUnder (passes.rooms.stamped bytes made) budget (w, s) := by
  rw [serving_eq passes bytes rule made ⟨w⟩]; exact KL.Picked.Rooms.Proof.service bytes (rule ⟨w⟩) made w s budget
omit passes bytes rule
variable (checked : Checked pp) (bytes : checked.toPasses.rooms.Seal) (rule : checked.toPasses.Rule)
theorem held (made) : let passes := checked.toPasses; let D := (passes.rooms.outerUnder bytes).direct made
    Completeness (withTags Tag (forBatches pp)).withLinks (directLinked (Paths.held (modes bytes) D) (Paths.Direct.part (D true) (part bytes)) (fun m => (pp.room m.1).WellFormed) (serving passes bytes rule made) (tagged (place passes.rooms) id)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most; have formed := checked.formed
  intro passes D; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; let flat := KL.Picked.Rooms.Proof.flat passes
  refine directServes (modes := Paths.held (modes bytes) D) (part := Paths.Direct.part (D true) (part bytes)) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget)
    (admits := fun _ w s => (own rule w s).tagged.Fits (w, s)) (.same _) rfl (fun _ => starts passes bytes rule made) (KL.Picked.Rooms.Proof.opened passes bytes rule made) (fun _ => inOrder passes bytes rule made) ⟨passes.requests.1, by omega⟩
    (fun _ w s name batch a b => ⟨(Final.Keyed.Proof.fits formed.1 ..).2 (fit rule w s name.1 _ b), a⟩)
    (fun _ w s => ⟨place rooms (passes.first, someTag), fitTagged rule formed w s _ _ ⟨(Final.Rooms.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun _ w s => ?_
  rw [running, service, show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreRooms)]
  exact KL.Picked.Kits.serves bytes made formed (own rule w s) budget (turns + 1)
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem hides : (keyed checked.toPasses bytes rule).named.Hides (forBatches pp) (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) turns (2 ^ 56) (2 ^ 64) plainError 3 := by
  let passes := checked.toPasses; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed
  let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := rooms.outerUnder bytes; let A := rooms.setup 0
  have one := KL.Picked.Rooms.Proof.quietIndex bytes formed fun name : pp.Mode => name.1; have once := KL.Picked.Kits.quietMake bytes formed
  have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1
  refine hidesAfter (modes := modes bytes) (place := place rooms) (Y := Y) (each := 4 + (2 ^ 49 + 4 + 2 ^ 47)) (most := later) rfl (KL.Picked.Kits.honestOnce bytes formed) ⟨once.few, once.plain⟩
    (Once.Proof.fewPastesBy (x := A.names (bytes.at 0)) (n := (bytes.batch 0).length) · c.1.passes c.2.1 F) ⟨one.few, Indexed.Proof.fewPasted (modes := modes bytes) (place := place rooms) (X := Y.inner) (KL.Picked.Kits.fewPaste bytes formed)⟩
    (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes bytes) (Y.direct x)) (place := place rooms) (X := Y.inner.held _) (KL.Picked.Kits.fewHeld bytes formed x)) one.plain
    (fun h name => KL.Picked.Rooms.Proof.indexed bytes formed (fun name : pp.Mode => name.1) h name name.2) (KL.Picked.Rooms.Proof.opened passes bytes rule) (held checked bytes rule) (by norm_num)
    (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); have := Lifetime.least; unfold later; omega) (fun l le => ?_) fun _ => sumsAt passes.links.2 (.inr rfl)
  refine directHidesAt (budget := budget) (Mirrors.plain (modes := modes bytes) (part := part bytes) (Keyed.Once.Proof.starts (starts passes bytes rule)) (Proof.stillBehind (begins passes bytes rule)) _)
    (admits := fun w s => (own rule w s).tagged.Fits (w, s)) (tells := fun w s => (own rule w s).tagged.best.tells (w, s)) slotsFit (fun w s name batch a b => let k := fit rule w s name.1 _ b
      ⟨⟨(Final.Keyed.Proof.fits formed.1 ..).2 k, Rooms.Proof.few _ _ k⟩, Rooms.Proof.told (own rule w s) name.1 name.2 k fun m y => ⟨(a m y).1.2, fun b is => ((a m y).2 b is).2⟩⟩) fun w s => ?_
  let B := passes.staff ⟨w⟩
  have renews : B.Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [inner, dif_pos ⟨w⟩]
  refine slotsFrom_hides (T := B.tagged.best.dressedTypes) (more := earlier) _ _ (fun _ m => (Keyed.Rooms.Proof.slots B ⟨m.1, m.2.1⟩).2) once.few.queryBound (by have := Lifetime.least; unfold earlier; omega)
    (fun x => still_within (begins passes bytes rule x w s).2.1 _) fun x => ?_
  erw [service]; exact across formed (own rule w s) B rfl renews _ _ _ _
omit checked bytes rule
open KL.Picked.Proof KL.Picked.Rooms.Proof in
theorem falls {d} (takes : KL.Picked.Rooms.Takes pp d) (rule) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ room, (Final.Once.tie (KL.Picked.Rooms.picked takes.toPasses (d.1 takes.toAreRooms) room)).evaluate h = true) :
    FallsByKey (keyed takes.toPasses (d.1 takes.toAreRooms) rule).named (forBatches pp) (fun _ => ()) (8 + 0) 68 (2 ^ 53 + 2 ^ 42) Ok Wins (OpensOther model) (OpensOther guard) Wins := by
  let rooms := takes.toPasses.rooms; let bytes := d.1 takes.toAreRooms
  let x (i) : Final.Once.Brings := ⟨KL.Picked.Rooms.picked takes.toPasses bytes i, takes.sealed i, Final.Once.Proof.unlistedAt (takes.unlisted i)⟩
  refine fallsAfter (modes := modes bytes) (place := place rooms) (Y := rooms.outerUnder bytes) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) rfl (KL.Picked.Kits.honestOnce bytes takes.formed) (fun h name => (indexed bytes takes.formed (fun name : pp.Mode => name.1) h name name.2).taken) (quiet bytes takes.formed _).pays (by decide)
    (fun c m => some ⟨x (inRoom m).1, c, KL.Picked.Proof.moved _ (inRoom m).2⟩) (fun h yes _ _ m k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes _⟩, wrong_moved (wrong_inRoom takes.formed ?_)⟩)
    (fun w r => some ⟨(x 0).1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel (x 0).1 k⟩) (fun w (r : KL.Picked.Proof.Coins) => some ⟨(x 0).1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard (x 0).1 k⟩
  rwa [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true takes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true takes.toAreRooms)] at k
end KL.Keyed.InBatches.Rooms.Under
namespace KL.Arch.InBatches.Picked.Rooms
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open CommitAndProve.Architecture.FromKeyed (hashedInBatches hashedInBatches_isSecure)
open KL.Picked (broughtGame openGame pickedError FallsByKey)
open Keyed.Rooms (Planner PublicParameters)
open KL.Picked.Rooms (Sealer Digests digests Admitted)
open InBatches.Rooms (Placings onBatches)
open Keyed.InBatches.Rooms
open Lifetime (turns)
variable [Lifetime] {pp : PublicParameters} {passes : pp.Passes}
def roomKeys (bytes : passes.rooms.Seal) (rule : passes.Rule) : RoomKeys (Under.keyed passes bytes rule).argument (·.1) := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (Arch.Rooms.home passes) id (.refl _) (.refl _)
def keyed (bytes : passes.rooms.Seal) (rule : passes.Rule) (placing : Placing fun mode : pp.Mode => mode.1) : BatchedAfter 256 pp.Room pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  (Under.keyed passes bytes rule).moved (placing.seats fun ρ => (pp.room ρ).allows) (roomKeys bytes rule)
def named (rule : Keyed.Rooms.Rule) (placings : Placings) (pp : PublicParameters) (d : Digests pp) : BatchedAfter 256 pp.Room pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  .ifPasses (KL.Picked.Rooms.Takes pp d) fun takes => keyed (d.1 takes.toAreRooms) (rule pp takes.toPasses) (placings pp takes.toPasses)
/-- **The scheme**, for any planner, sealer, rule and law of the places. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) (placings : Placings) : Architecture.HashedBatches 256 (onBatches placings) :=
  hashedInBatches _ planner.derive (fun pp => (digests sealer pp).asExperimentStep.toCommitAndProve) (fun _ _ => ()) (named rule placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
theorem faithful (bytes : passes.rooms.Seal) (rule : passes.Rule) : (roomKeys bytes rule).Faithful :=
  InBatches.Proof.faithful (modes := KL.Picked.Kits.modes bytes) (place := Keyed.Indexed.Rooms.place _) (model := KL.Picked.Kits.weightsOf bytes) (safeguard := KL.Picked.Kits.safeguardOf bytes) (inner := Under.inner passes bytes []) (count := turns)
    fun _ _ => by unfold Under.index KL.Picked.Rooms.index; erw [through_evaluate_bind]; rfl
/-- **Batches for rooms, with all picks after queries.** -/
theorem isSecure (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) (placings : Placings) : let ε a b := pickedError (asks + 4484) (a + b)
    (scheme planner sealer rule placings).IsSecure (fun spec par => Admitted sealer (planner.derive spec par)) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  refine hashedInBatches_isSecure (t := 0) (loud := 68) (all := 2 ^ 53 + 2 ^ 42) (v := 2 ^ 51) (n := 2 ^ 56) (β := pickedError (asks + 4484)) (ε := pickedError (asks + 4484)) (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (broughtGame 0)
    (fun pp => .step (.of (KL.Picked.Rooms.Proof.tested sealer pp).queryBound)) (by omega) (fun q => ?_) Keyed.Once.plainError_le (fun pp d => ?_) fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : BatchedAfter .. => X.argument.GivesKeys) (BatchedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 Keyed.InBatches.keysAfter), ⟨⟨(0 : Fin _)⟩, fun _ => ⟨(0 : Fin _), rfl⟩⟩, InBatches.Proof.some, fun _ => takes.requests.1⟩⟩
  · have a := (KL.Picked.Proof.within (paid := asks + 4484) (q := q) (a := asks + 4416 + 68) (n := asks + 4416 + (2 ^ 53 + 2 ^ 42)) (by omega) (by omega))
    have b := (KL.Picked.Proof.within (paid := asks + 4484) (q := q) (a := 0) (n := asks + 4416 + (2 ^ 53 + 2 ^ 42) + 7 * 2 ^ 48) (by omega) (by omega)).2
    exact ⟨⟨a.1, a.2, a.2⟩, a.1, by rwa [show q + (asks + 4416 + (2 ^ 53 + 2 ^ 42) + 7 * 2 ^ 48) + 2 ^ 48 = q + (asks + 4416 + (2 ^ 53 + 2 ^ 42)) + 2 ^ 51 by omega] at b⟩
  refine BatchedAfter.ifPasses_cases (fun X => FallsByKey X.named _ _ _ _ _ _ _ _ _ _ ∧ X.named.Hides _ _ _ _ _ _ _ _ _ ∧ X.Blind ∧ X.Apart _ _) (fun takes => ?_) ⟨BatchedAfter.refusing_falls, BatchedAfter.refusing_hides, BatchedAfter.refusing_blind, BatchedAfter.refusing_apart⟩
  have passes := takes.toPasses; let bytes := d.1 takes.toAreRooms
  simp only [Architecture.FromKeyed.below, onBatches, dif_pos passes, exists_prop_of_true passes]
  exact movedAfter (R := Keyed.InBatches.relation id pp.Valid pp.IsVerdict pp.Admitted) (R' := Arch.Rooms.relation Arch.Rooms.alone pp) (placing := placings pp passes) (allows := fun ρ => (pp.room ρ).allows) (group := fun _ => ())
    (faithful bytes _) (fun _ _ _ _ => Arch.Proof.holds_iff) ⟨Under.falls takes _ fun _ => KL.Picked.Rooms.Proof.tied takes, Under.hides takes.toChecked bytes _, Keyed.InBatches.blindAfter,
      Keyed.InBatches.apartAfter (modes := KL.Picked.Kits.modes bytes) (place := Keyed.Indexed.Rooms.place _) (Y := passes.rooms.outerUnder bytes) (slottedUnder bytes) (fewBatchUnder bytes takes.formed.1) le_rfl⟩
end KL.Arch.InBatches.Picked.Rooms
