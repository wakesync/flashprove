-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedAny.lean: batches with no bound of 32 keys, where step 2 hashes by the oracle, with inputs, model and constraints picked after queries. The errors are those of KL/ArchPickedMore.
Limits. Those at the heads of KL/ArchBatchAnyTop and KL/PickedKeys, but that inputs and secrets are fixed before the oracle. Tables follow one rule, with fresh draws. -/
import KL.ArchBatchPickedLate
import KL.ArchBatchPickedSetup
import KL.ArchBatchAnyTop
import KL.ArchPickedMore
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Any.Under
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given HashCore.F128
open CommitAndProve (BatchOf Trace)
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Keyed.Any (PublicParameters)
open Keyed.Any.Proof (slots)
open Keyed.Late.Any (Tagged place)
open Keyed.Once (later earlier plainError)
open Final.Keys.Under
open KL.Picked (FallsByKey Wins)
open KL.Picked.Any (Checked serving provider weightsOf safeguardOf)
open KL.Picked.Any.Proof (opened)
open AsRun.Proof
open AsRun.Any.Proof (own fitTagged)
open Lifetime (turns)
section
variable {Name : Type} {keys : Final.Keys Name} (bytes : keys.Seal)
theorem slotted (mode) : Slotted ((modes bytes).at (place keys mode)) := let k := slottedUnder (keys.setup mode.1.1) (bytes.at mode.1.1) (mode.1.2, mode.2); ⟨k.form, k.slots, k.words⟩
theorem fewBatch (formed : keys.FormedOnce) (m sealed cs files kept) : Few (((keys.sealingUnder bytes).key m sealed).batch cs files kept) (2 ^ 50) Any := by
  have := fewBatchUnder (keys.setup m.1.1) (formed.1 m.1.1).1 (bytes.at m.1.1) (m.1.2, m.2) sealed cs files kept
  let S := keys.roomUnder bytes m.1.1; let K := ((keys.setup m.1.1).sealingUnder (bytes.at m.1.1)).key (m.1.2, m.2) sealed
  exact (onceUnder bytes (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Few (Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs files kept) (2 ^ 50) Any) m.1.1).mp this
theorem beginsBy {staff : keys.Staff} (routines : Keyed.Any.Routines staff) (made) : AsRun.Begins (provider bytes routines made) :=
  begins_ofHonest (fun _ _ => rfl) (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _) (fun _ _ => rfl) Nat.one_pos fun w s r => let C := staff.tagged.named (keys.namesTagged (keys.stamped bytes made))
    (congrArg (fun t : Witness (keys.setup keys.base).kernel.model => Keyed.Once.modelProver C.S C.H { t with } w r) (routines.weightsAlone w s) :)
theorem across [Lifetime] (formed : keys.FormedOnce) {w : keys.Weights} {s : keys.Safeguard} (C standIn : keys.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) (more q u) :
    Sealed.FromTables (I := turnsAt C.tagged.Mode) more (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (keys.namesTagged bytes)) (C.bareUnder bytes budget (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, q, u⟩) (linkBound budget.links turns (q + more) (2 ^ 51)) := by
  obtain ⟨-, a, b⟩ := Final.Keys.Proof.steady C; have r := Final.Keys.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keys.Keyed.Proof.steady formed.1 standIn; have e := Final.Keys.Keyed.Proof.idle formed.1 standIn
  generalize standIn.blank = z at e ⊢
  obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
  exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns q u (w, s) _
end
variable [Lifetime] {most : ℕ} {pp : PublicParameters}
section
variable (passes : pp.Passes) (bytes : passes.keys.Seal)
/-- **The simulator of the service**, under these bytes and begun on given answers. It reads no rule. -/
def inner (l : Trace 256) : BySlot (Tagged passes.keys) :=
  if some : Nonempty pp.Weights then let staff := passes.staff some; let keys := passes.keys; let N made := keys.namesTagged (keys.stamped bytes made)
    slotsFrom (T := staff.tagged.best.dressedTypes) (G := keys.Safeguard) (Z := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (protocol := fun made => (staff.tagged.best.named (N made)).firstAt) (keys.outerUnder bytes).make
      (fun made => Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (N made)) (fun made => Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (N made)) ⟨pp.par.links, pp.par.requests⟩ l
  else idleBySlot
variable (rule : passes.Rule)
def keyed : BatchedAfter 256 pp.Mode pp.Weights pp.Safeguard Asked Unit Unit :=
  Late.madeAfter (modes := modes bytes) (place := place _) (passes.keys.outerUnder bytes) (part bytes) (fun m => (pp.publicFiles m.1).WellFormed) (serving passes bytes rule) id (weightsOf bytes) (safeguardOf bytes) (inner passes bytes) turns
theorem serving_eq (made some) : serving passes bytes rule made = provider bytes (rule some) made := dif_pos some
theorem starts (made) : Starts (serving passes bytes rule made) := fun w => (serving_eq passes bytes rule made ⟨w⟩ ▸ KL.Picked.Any.Proof.starts bytes (rule ⟨w⟩) made : Starts (serving passes bytes rule made)) w
theorem begins (made) : AsRun.Begins (serving passes bytes rule made) := fun w => (serving_eq passes bytes rule made ⟨w⟩ ▸ beginsBy bytes (rule ⟨w⟩) made : AsRun.Begins (serving passes bytes rule made)) w
theorem inOrder (made) : InOrder (serving passes bytes rule made) := fun w => (serving_eq passes bytes rule made ⟨w⟩ ▸ inOrder_ofHonest fun _ _ _ _ _ => rfl : InOrder (serving passes bytes rule made)) w
theorem service (made budget w s) : ((serving passes bytes rule made).service w s).within budget = (own rule w s).bareUnder (passes.keys.stamped bytes made) budget (w, s) := by
  rw [serving_eq passes bytes rule made ⟨w⟩]; exact KL.Picked.Any.Proof.service bytes (rule ⟨w⟩) made w s budget
end
variable (checked : Checked most pp) (bytes : checked.toPasses.keys.Seal) (rule : checked.toPasses.Rule)
theorem held (made) : let keys := checked.toPasses.keys; let D := (keys.outerUnder bytes).direct made
    Completeness (withTags Tag (forBatches pp)).withLinks (directLinked (Paths.held (modes bytes) D) (Paths.Direct.part (D true) (part bytes)) (fun m => (pp.publicFiles m.1).WellFormed) (serving checked.toPasses bytes rule made) (tagged (place keys) id)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most; have formed := checked.formed; let passes := checked.toPasses
  intro keys D; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; let flat := KL.Picked.Any.Proof.flat passes
  refine directServes (modes := Paths.held (modes bytes) D) (part := Paths.Direct.part (D true) (part bytes)) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget)
    (admits := fun _ w s => (own rule w s).tagged.Fits (w, s)) (.same _) rfl (fun _ => starts passes bytes rule made) (opened passes bytes rule made) (fun _ => inOrder passes bytes rule made) ⟨passes.requests.1, by omega⟩
    (fun _ w s name batch a b => (Any.Proof.asks (key := id) (fun _ : Unit => rule) w s name.1 batch a b).imp_left fun k => (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (k ()))
    (fun _ w s => ⟨place keys (passes.first, someTag), fitTagged rule formed w s _ _ ⟨(Final.Keys.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (keys.setup m.1) _ _ v.2.1).unique x.2 y.2) fun _ w s => ?_
  rw [running, service, show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreKeys)]
  exact serves bytes made formed (own rule w s) budget (turns + 1)
attribute [local irreducible] ZeroKnowledgeAtValuesBy Sealed.FromTables in
theorem hides : (keyed checked.toPasses bytes rule).named.Hides (forBatches pp) (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) turns (2 ^ 56) (2 ^ 64) plainError 3 := by
  let passes := checked.toPasses; let keys := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; have := Lifetime.least
  let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := keys.outerUnder bytes; let A := keys.setup keys.base
  have once := quietMake bytes formed; have c := Final.Proof.checked A.accepted; have F := (formed.2 keys.base).1.2.1
  refine Late.hidesAfter (modes := modes bytes) (place := place keys) (Y := Y) (most := later) rfl (honestOnce bytes formed) someTag ⟨once.few, once.plain⟩ (Once.Proof.fewPastesBy (x := A.names (bytes.at keys.base)) (n := (bytes.batch keys.base).length) · c.1.passes c.2.1 F)
    (KL.Picked.Any.Proof.pasting checked bytes) (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes bytes) (Y.direct x)) (place := place keys) (X := Y.inner.held _) (fewHeld bytes formed x)) (honest bytes formed) (opened passes bytes rule) (held checked bytes rule) (by norm_num)
    (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega) (fun l le => ?_) fun _ => sumsAt passes.links.2 (.inr rfl)
  refine directHidesAt (budget := budget) (Mirrors.plain (modes := modes bytes) (part := part bytes) (Keyed.Once.Proof.starts (starts passes bytes rule)) (InBatches.Proof.stillBehind (begins passes bytes rule)) _)
    (admits := fun w s => (own rule w s).tagged.Fits (w, s)) (tells := fun w s => (own rule w s).tagged.best.tells (w, s)) slotsFit (fun w s name batch a b => let k := Any.Proof.asks (key := id) (fun _ : Unit => rule) w s name.1 batch a b
      ⟨⟨(Final.Keys.Keyed.Proof.fits formed.1 ..).2 (k.1 ()), Any.Proof.few _ _ (k.1 ())⟩, Any.Proof.told (own rule w s) name.1 name.2 (k.1 ()) fun m y => ⟨(k.2 m y).1.2, fun b is => ((k.2 m y).2 b is).2⟩⟩) fun w s => ?_
  let B := passes.staff ⟨w⟩
  have renews : B.Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [inner, dif_pos ⟨w⟩]
  refine slotsFrom_hides (T := B.tagged.best.dressedTypes) _ _ (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) once.few.queryBound (more := earlier) (by unfold earlier; omega) (fun x => still_within (begins passes bytes rule x w s).2.1 _) fun x => ?_
  erw [service]; exact across _ formed (own rule w s) B rfl renews ..
omit checked bytes rule
open KL.Picked.Proof KL.Picked.Any.Proof in
theorem falls {d} (takes : KL.Picked.Any.Takes most pp d) (rule) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ room, (Final.Once.tie (KL.Picked.Any.picked takes.toPasses (d.1 takes.toAreKeys) room)).evaluate h = true) :
    FallsByKey (keyed takes.toPasses (d.1 takes.toAreKeys) rule).named (forBatches pp) (fun _ => ()) (8 + 0) 4 (2 ^ 42) Ok Wins (OpensOther model) (OpensOther guard) Wins := by
  let keys := takes.toPasses.keys; let bytes := d.1 takes.toAreKeys
  let x (i) : Final.Once.Brings := ⟨KL.Picked.Any.picked takes.toPasses bytes i, takes.sealed i, Final.Once.Proof.unlistedAt (takes.unlisted i)⟩
  refine Late.fallsAfter (modes := modes bytes) (place := place keys) (Y := keys.outerUnder bytes) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) rfl (honestOnce bytes takes.formed) (quietMake bytes takes.formed).pays (by decide)
    (fun c m => some ⟨x (inRoom m).1, c, KL.Picked.Proof.moved _ (inRoom m).2⟩) (fun h yes _ _ m k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes _⟩, wrong_moved (wrong_inRoom takes.formed ?_)⟩)
    (fun w r => some ⟨(x keys.base).1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel (x keys.base).1 k⟩) (fun w (r : KL.Picked.Proof.Coins) => some ⟨(x keys.base).1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard (x keys.base).1 k⟩
  rwa [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true takes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true takes.toAreKeys)] at k
end KL.Keyed.InBatches.Any.Under
namespace KL.Arch.InBatches.Picked.Any
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open CommitAndProve.Architecture.FromKeyed (hashedInBatches hashedInBatches_isSecure)
open KL.Picked (broughtGame openGame pickedError FallsByKey)
open Keyed.Any (Planner PublicParameters)
open KL.Picked.Any (Sealer Digests digests Admitted)
open InBatches.Any (Placings onBatches)
open Keyed.InBatches.Any
open Lifetime (turns)
variable [Lifetime] (most : ℕ) {pp : PublicParameters} (passes : pp.Passes) (bytes : passes.keys.Seal)
/-- Prover and verifier key are the number of the setup alone. -/
def roomKeys (rule : passes.Rule) : RoomKeys (Under.keyed passes bytes rule).argument (·.1) := ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => name, fun name _ => name⟩
def keyed (rule : passes.Rule) (placing : Placing fun mode : pp.Mode => mode.1) : BatchedAfter 256 pp.Name pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  (Under.keyed passes bytes rule).moved (placing.seats fun ρ => (pp.publicFiles ρ).allows) (roomKeys passes bytes rule)
omit passes bytes
def named (rule : Keyed.Any.Rule) (placings : Placings) (pp : PublicParameters) (d : Digests pp) : BatchedAfter 256 pp.Name pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  .ifPasses (KL.Picked.Any.Takes most pp d) fun takes => keyed takes.toPasses (d.1 takes.toAreKeys) (rule pp takes.toPasses) (placings pp takes.toPasses)
/-- **The scheme**, for any planner, sealer, rule and law of the places. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rule : Keyed.Any.Rule) (placings : Placings) : Architecture.HashedBatches 256 (onBatches placings) :=
  hashedInBatches _ planner.derive (fun pp => (digests most sealer pp).asExperimentStep.toCommitAndProve) (fun _ _ => ()) (named most rule placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
variable {most}
/-- **Batches for any keys whose numbers lie below a bound, with all picks after queries.** -/
theorem isSecure (planner : Planner) {asks} (few : asks + 138 * most ≤ 2 ^ 40) (sealer : Sealer asks) (rule : Keyed.Any.Rule) (placings : Placings) : let ε a b := pickedError (asks + 138 * most + 4) (a + b)
    (scheme most planner sealer rule placings).IsSecure (fun spec par => Admitted most sealer (planner.derive spec par)) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  let paid := asks + 138 * most + 4
  refine hashedInBatches_isSecure (t := 0) (loud := 4) (all := 2 ^ 42) (v := 2 ^ 51) (n := 2 ^ 56) (β := pickedError paid) (ε := pickedError paid) (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (broughtGame 0)
    (fun pp => .step (.of (KL.Picked.Any.Proof.tested sealer pp).queryBound)) (by omega) (fun q => ?_) Keyed.Once.plainError_le (fun pp d => ?_) fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : BatchedAfter .. => X.argument.GivesKeys) (BatchedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 Keyed.InBatches.Late.keysAfter),
        ⟨⟨Keyed.Any.PublicParameters.base _⟩, fun _ => ⟨Keyed.Any.PublicParameters.base _, rfl⟩⟩, InBatches.Proof.some, fun _ => takes.requests.1⟩⟩
  · have a := KL.Picked.Proof.within (paid := paid) (q := q) (a := asks + 138 * most + 4) (n := asks + 138 * most + 2 ^ 42) le_rfl (by omega)
    have b := (KL.Picked.Proof.within (paid := paid) (q := q) (a := 0) (n := asks + 138 * most + 2 ^ 42 + 7 * 2 ^ 48) (by omega) (by omega)).2
    exact ⟨⟨a.1, a.2, a.2⟩, a.1, by rwa [show q + (asks + 138 * most + 2 ^ 42 + 7 * 2 ^ 48) + 2 ^ 48 = q + (asks + 138 * most + 2 ^ 42) + 2 ^ 51 by omega] at b⟩
  refine BatchedAfter.ifPasses_cases (fun X => FallsByKey X.named _ _ _ _ _ _ _ _ _ _ ∧ X.named.Hides _ _ _ _ _ _ _ _ _ ∧ X.Blind ∧ X.Apart _ _) (fun takes => ?_) ⟨BatchedAfter.refusing_falls, BatchedAfter.refusing_hides, BatchedAfter.refusing_blind, BatchedAfter.refusing_apart⟩
  have passes := takes.toPasses; let bytes := d.1 takes.toAreKeys
  simp only [Architecture.FromKeyed.below, onBatches, dif_pos passes, exists_prop_of_true passes]
  exact movedAfter (R := Keyed.InBatches.relation id pp.Valid pp.IsVerdict pp.Admitted) (R' := Arch.Any.relation Arch.Any.alone pp) (placing := placings pp passes) (allows := fun ρ => (pp.publicFiles ρ).allows) (group := fun _ => ()) (P := roomKeys passes bytes (rule pp passes))
    (Arch.Proof.faithful_of fun _ => ⟨_, Keyed.CommitKeys.index_run rfl, fun _ => rfl⟩) (fun _ _ _ _ => Arch.Proof.holds_iff) ⟨Under.falls takes _ fun _ => KL.Picked.Any.Proof.tied takes, Under.hides takes.toChecked bytes _, Keyed.InBatches.Late.blindAfter,
      Keyed.InBatches.Late.apartAfter (modes := Final.Keys.Under.modes bytes) (place := Keyed.Late.Any.place _) (Y := passes.keys.outerUnder bytes) (Under.slotted bytes) (Under.fewBatch bytes takes.formed) le_rfl⟩
end KL.Arch.InBatches.Picked.Any
