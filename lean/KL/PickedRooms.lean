-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRooms.lean: the scheme for rooms whose step 2 hashes programs, tapes and texts by the oracle. Inputs, planner, rules and relation are those of KL/KeyedRooms. -/
import KL.PickedKitsRoom
noncomputable section
namespace KL.Picked.Rooms
open KL.Klv hiding turns
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve CommitAndProve.Preprocessing
open Keyed.Rooms (Planner PublicParameters Routines claims)
open Indexed.Rooms (Tagged place)
open Picked.Kits (modes part weightsOf safeguardOf takes)
open Lifetime (turns)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} (bytes : rooms.Seal) {staff : rooms.Staff}
/-- **The indexer** makes one index for each room. -/
def index {Key : Type} (room : Key → rooms.Room) : Det (Key → Paths.Indexed Tag) := (Kits.roomsIndex bytes).bind fun made => .done fun name => made.getD (room name) ⟨someTag, [], fun _ => [], default⟩
/-- Keyed.Once.Rooms.provider, at any names. -/
def providerAt (routines : Routines staff) (N : Names (Tagged rooms)) : Keyed.Provider (Tagged rooms) rooms.Weights rooms.Safeguard ((List ℕ → ZMod p128) × Salts) (((List ℕ → ZMod p128) × (List Bytes → List ℕ → ZMod p128)) × Salts) :=
  let C := staff.tagged.named N
  .ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts)
    (fun weights safeguard => Cards.Rooms.sideUnder (routines.routine weights safeguard).tagged staff.someTagged (weights, safeguard) N)
    (fun weights safeguard => Cards.Rooms.renewalsUnder (routines.routine weights safeguard).tagged staff.links staff.someTagged (weights, safeguard) N) Prod.mk
    (withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) staff.someTagged (fun weights => Once.modelProver C.S C.H { routines.model weights with } weights) ((C.firstAt staff.someTagged).safeguard.get rfl) rfl
def provider (routines : Routines staff) (made : Stamps) := providerAt routines (rooms.namesTagged (rooms.stamped bytes made))
end
variable [Lifetime]
/-- The check of KL/OnceSchemeRooms, and no index reads a list of places. -/
structure Checked (pp : PublicParameters) : Prop extends pp.Passes where
  formed : toAreRooms.rooms.FormedOnce
  unlisted : ∀ room, (pp.room room).Unlisted
variable {pp : PublicParameters}
/-- The files of a room with these bytes where digests stand. -/
def picked (passes : pp.Passes) (bytes : passes.rooms.Seal) (room : pp.Room) : Final.Picked :=
  { bytes.at room with setup := passes.rooms.setup room, texts := (pp.pinned room).texts, statement := some (pp.pinned room).statement, read := ⟨_, _, (passes.stated room).read⟩ }
/-- **Any way to write the digests**, with so many queries. -/
abbrev Sealer (asks : ℕ) : Type := ∀ (pp : PublicParameters) (are : pp.AreRooms), {step : Det are.rooms.Seal // FewAlg step asks Any}
abbrev Digests (pp : PublicParameters) : Type := (∀ are : pp.AreRooms, are.rooms.Seal) × Bool
/-- **Step 2** writes the digests and tests those of each room, as klv keep does. -/
def digests {asks} (sealer : Sealer asks) (pp : PublicParameters) : Det (Digests pp) :=
  if passes : pp.Passes then (sealer pp passes.toAreRooms).1.bind fun bytes => ((List.finRange _).mapM fun room => Final.Once.tie (picked passes bytes room)).bind fun tied => .done (fun _ => bytes, tied.all id)
  else .done (fun are => are.rooms.noBytes, false)
/-- **The indexer's check.** -/
structure Takes (pp : PublicParameters) (d : Digests pp) : Prop extends Checked pp where
  tied : d.2 = true
  sealed : ∀ room, (toAreRooms.rooms.sealed (d.1 toAreRooms) room).FormedOnce
variable (passes : pp.Passes) (bytes : passes.rooms.Seal)
def serving (rule : passes.Rule) (made : Stamps) : Keyed.Provider (Tagged passes.rooms) pp.Weights pp.Safeguard (modes bytes).model.Randomness (part bytes).Randomness :=
  if some : Nonempty pp.Weights then provider bytes (rule some) made else Keyed.Rooms.nobody some
/-- The simulator of the service after each list of queries. It reads no rule. -/
abbrev Inner : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes), passes.rooms.Seal → Trace 256 → LinkingSimulator (Keyed.face (Tagged passes.rooms)) (List ProofFiles) (List Bool × List ℕ) (List ℕ)
variable (inner : Inner)
/-- Keyed.Once.Rooms.keyed, under these bytes. -/
def keyed (rule : passes.Rule) : NamedAfter 256 pp.Key pp.Weights pp.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := passes.rooms.outerUnder bytes; let Fits (m : Tagged passes.rooms) := (pp.room m.1).WellFormed
  madeAhead Y (part bytes) Fits (serving passes bytes rule) pp.key (index bytes fun name : pp.Key => name.1.1) (weightsOf bytes) (safeguardOf bytes)
    fun asked => Keyed.simulator (modes bytes) (part bytes) Fits (Once.serving Y (part bytes) (serving passes bytes rule)) _ (inner pp passes bytes asked) turns
def named (rule : Keyed.Rooms.Rule) (pp : PublicParameters) (d : Digests pp) : NamedAfter 256 pp.Key pp.Weights pp.Safeguard Request Unit :=
  .ifPasses (Takes pp d) fun takes => keyed takes.toPasses (d.1 takes.toAreRooms) inner (rule pp takes.toPasses)
/-- **The scheme**, for any planner, sealer and rule. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) : HashedScheme 256 claims :=
  NamedAfter.scheme planner.derive (fun pp => (digests sealer pp).asExperimentStep.toCommitAndProve) (named inner rule) Keyed.OneSetup.Par.requests Keyed.OneSetup.Par.links fun _ => turns
namespace Proof
open Picked.Proof
section
omit [Lifetime]
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} (bytes : rooms.Seal)
theorem finds (i c log) : (rooms.setup i).extractorUnder (bytes.at i) c log = (weightsOf bytes c log).map (·.at i) ∧ (rooms.setup i).safeguardExtractorUnder (bytes.at i) c log = (safeguardOf bytes c log).map (·.at i) := by
  have k (files : PublicFiles) (y) : let O := (files.sealedKernel y).oneTime.finds c log; (files.extractorUnder y c log).map Subtype.val = O.1.map Subtype.val ∧ (files.safeguardExtractorUnder y c log).map Subtype.val = O.2.map Subtype.val := by
    rw [files.sealedKernel_eq]; exact ⟨rfl, rfl⟩
  exact ⟨Option.map_injective Subtype.val_injective ((((k ..).1.trans (Rooms.Keyed.Proof.onceUnder bytes (fun O => (O.finds c log).1.map Subtype.val) i)).trans (k ..).1.symm).trans (Option.map_map Subtype.val (Rooms.Weights.at · i) _).symm),
    Option.map_injective Subtype.val_injective ((((k ..).2.trans (Rooms.Keyed.Proof.onceUnder bytes (fun O => (O.finds c log).2.map Subtype.val) i)).trans (k ..).2.symm).trans (Option.map_map Subtype.val (Rooms.Safeguard.at · i) _).symm)⟩
/-- One-time files go to room 0, a request to the room of its places. -/
def inRoom (m : (Stamps × Option Bytes × Option Bytes) ⊕ List Token × List Token × rooms.KeyedProof × List Bytes) : Σ i, (Stamps × Option Bytes × Option Bytes) ⊕ List Token × List Token × (rooms.setup i).KeyedProof × List Bytes :=
  m.elim (fun x => ⟨0, .inl x⟩) fun x => ⟨x.2.2.1.1.1.1, .inr (x.1, x.2.1, ((x.2.2.1.1.1.2, x.2.2.1.1.2), x.2.2.1.2), x.2.2.2)⟩
variable {bytes} (formed : rooms.FormedOnce)
include formed
theorem wrong_inRoom {h c log m} : let Y : Paths.Outer (Indexed.paired (modes bytes) (place rooms)) := rooms.outerUnder bytes; let s := rooms.setup (inRoom m).1; let y := bytes.at (inRoom m).1
    Y.Wrong (takes bytes) (part bytes) (weightsOf bytes) (safeguardOf bytes) (fun m w => (rooms.setup m.1).ValidOutput (w.at m.1)) (fun m w g => (rooms.setup m.1).IsVerdict (w.at m.1) (g.at m.1)) h c log m →
    (s.outerUnder y).Wrong (s.takesUnder y) (s.partUnder y) (s.extractorUnder y) (s.safeguardExtractorUnder y) (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log (inRoom m).2 := by
  obtain ⟨z, a, b⟩ | ⟨p, o, π, y⟩ := m <;> rintro _ _ _ ⟨yes, no⟩; · exact ⟨yes, no⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨yes, l, (congrArg (Check.at h <| · >>= _) (Rooms.Once.Proof.batchUnder formed bytes c π)).symm.trans pass, fun ⟨w, a, g, b, k⟩ => no ?_⟩
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((finds bytes _ c.1 log).1.symm.trans a)
  obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((finds bytes _ c.2 log).2.symm.trans b)
  exact ⟨w, a', g, b', k⟩
variable (bytes) {Key : Type} (room : Key → rooms.Room)
theorem quietIndex : Quiet (index bytes room) 64 (2 ^ 53) := have := rooms.few
  ((Quiet.each (fun i => Quiet.indexUnder (rooms.accepted i) (bytes.at i) (formed.1 i).1 _) _).map _).mono (by simp; omega) (by simp; omega)
theorem quiet : Quiet (Once.both (index bytes room) (rooms.outerUnder bytes).make) 68 (2 ^ 53 + 2 ^ 42) := (quietIndex bytes formed room).both (Quiet.onceUnder (bytes.at 0) (formed.2 0).1.2.1)
theorem indexed (h name places) : (rooms.sealingUnder bytes).Honest h ((index bytes room).evaluate h name) ⟨room name, places⟩ := by
  rw [index, through_evaluate_bind]; exact Rooms.Keyed.Proof.honestAll _ formed.1 h ⟨room name, places⟩
omit formed bytes in
theorem own_at (rooms : Final.Rooms kinds) (i) : rooms.own.at i = (rooms.setup i).own := by
  obtain ⟨u, v, -⟩ := (rooms.alike i).programs
  simp only [Final.Rooms.own, Final.Rooms.Seal.at, PublicFiles.own]; rw [← u, ← v]; rfl
omit formed
variable {staff : rooms.Staff} (routines : Routines staff) (made : Stamps)
theorem starts : Starts (provider bytes routines made) :=
  starts_ofHonest (fun _ _ => rfl) (fun _ _ => rfl) Nat.one_pos fun w s r => let C := staff.tagged.named (rooms.namesTagged (rooms.stamped bytes made)); (congrArg (fun t : Witness (rooms.setup 0).kernel.model => Once.modelProver C.S C.H { t with } w r) (routines.weightsAlone w s) :)
theorem opens : Opens (modes := modes bytes) (part := part bytes) (provider bytes routines made) := fun w s r h => by
  let y := rooms.stamped bytes made; let C := staff.tagged.named (rooms.namesTagged y); let P := provider bytes routines made; let S := (rooms.setup 0).kernel; let x := (rooms.setup 0).names (bytes.at 0); let n := (bytes.batch 0).length
  have k : Opens (modes := modes y) (part := part y) P := opens_ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (first := staff.someTagged) (fun _ _ => rfl) fun _ _ _ => rfl
  exact k w s r h
theorem firstSlot : FirstSlot (provider bytes routines made) := firstSlot_ofHonest fun _ _ _ _ => rfl
theorem service (w s budget) : ((provider bytes routines made).service w s).within budget = (Rooms.Proof.adopting (routines.routine w s)).bareUnder (rooms.stamped bytes made) budget (w, s) := by
  rw [← Final.Rooms.Keyed.Proof.adoptedUnder]; rfl
end
theorem tested {asks} (sealer : Sealer asks) (pp) : FewAlg (digests sealer pp) (asks + 4416) Any := by
  unfold digests; split; swap; · trivial
  rename_i passes; have := passes.few
  exact FewAlg.bind (sealer pp _).2 (fun _ _ => Indexed.Proof.few_map _ (FewAlg.mono (fun _ => id) (Indexed.Rooms.Proof.few_each (c := fun _ => 138) (fun _ => Final.Once.Brought.tie_few _) _) (by simp; omega))) le_self_add
theorem digests_eq {asks} (sealer : Sealer asks) (hash) : let bytes := (sealer pp passes.toAreRooms).1.evaluate hash
    (digests sealer pp).evaluate hash = (fun _ => bytes, decide (∀ room, (Final.Once.tie (picked passes bytes room)).evaluate hash = true)) := by
  rw [digests, dif_pos passes, through_evaluate_bind, through_evaluate_bind, evaluate_mapM]
  exact Prod.ext rfl (Bool.eq_iff_iff.2 (by simp [DeterministicOracleAlgorithm.evaluate]))
theorem tied {asks} {sealer : Sealer asks} {d hash} (takes : Takes pp d) (m : d ∈ ((digests sealer pp).asExperimentStep.toCommitAndProve.run hash).support) (room) : (Final.Once.tie (picked takes.toPasses (d.1 takes.toAreRooms) room)).evaluate hash = true := by
  rw [RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, PMF.mem_support_pure_iff, digests_eq takes.toPasses] at m
  have e := congrFun (congrArg Prod.fst m) takes.toAreRooms
  exact (congrArg (fun b => (Final.Once.tie (picked takes.toPasses b room)).evaluate hash) e).trans (of_decide_eq_true ((congrArg Prod.snd m).symm.trans takes.tied) room)
theorem falls {d} (takes : Takes pp d) (rule) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ room, (Final.Once.tie (picked takes.toPasses (d.1 takes.toAreRooms) room)).evaluate h = true) :
    Falls (keyed takes.toPasses (d.1 takes.toAreRooms) inner rule) pp.relation 8 68 (2 ^ 53 + 2 ^ 42) Ok Wins (OpensOther model) (OpensOther guard) := by
  let rooms := takes.toPasses.rooms; let bytes := d.1 takes.toAreRooms
  let x (i) : Final.Once.Brings := ⟨picked takes.toPasses bytes i, takes.sealed i, Final.Once.Proof.unlistedAt (takes.unlisted i)⟩
  refine fallsAhead (modes := modes bytes) (place := place rooms) (Y := rooms.outerUnder bytes) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) rfl (Kits.honestOnce bytes takes.formed) (fun h name => (indexed bytes takes.formed (fun name : pp.Key => name.1.1) h name name.1.2).taken) (quiet bytes takes.formed _).pays (by decide)
    (fun c m => some ⟨x (inRoom m).1, c, Picked.Proof.moved _ (inRoom m).2⟩) (fun h yes _ _ m k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes _⟩, wrong_moved (wrong_inRoom takes.formed ?_)⟩)
    (fun w r => some ⟨(x 0).1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel (x 0).1 k⟩) (fun w (r : Picked.Proof.Coins) => some ⟨(x 0).1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard (x 0).1 k⟩
  rwa [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true takes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true takes.toAreRooms)] at k
theorem opened (rule : passes.Rule) (x) : Opens (modes := modes bytes) (part := part bytes) (serving passes bytes rule x) := fun w =>
  (congrArg (Opens (modes := modes bytes) (part := part bytes)) (show serving passes bytes rule x = _ from dif_pos ⟨w⟩)).mpr (opens bytes (rule ⟨w⟩) x) w
abbrev flat (m : Tagged passes.rooms) : pp.Mode := ⟨m.1, m.2.1⟩
theorem held (checked : Checked pp) (bytes : checked.toPasses.rooms.Seal) (rule : checked.toPasses.Rule) (x) : let passes := checked.toPasses; let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := passes.rooms.outerUnder bytes
    Preprocessing.Completeness (Once.tagged pp.key (pp.Valid <| flat passes ·) (pp.IsVerdict <| flat passes ·) (pp.Admitted <| flat passes ·) (place passes.rooms))
      (Once.heldLinks Y (part bytes) (fun m => (pp.room m.1).WellFormed) (serving passes bytes rule) pp.key (place passes.rooms) x).argument (renewing pp.par.links pp.par.requests turns) 0 := by
  let passes := checked.toPasses; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes bytes rule; let Y := rooms.outerUnder bytes; let Fits (m : Tagged rooms) := (pp.room m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged rooms × ℕ := (place rooms ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat := flat passes; let Admitted := pp.Admitted
  have e some x : P x = provider bytes (rule some) x := dif_pos some
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ starts bytes (rule ⟨w⟩) x : Starts (P x)) w
  have first x : FirstSlot (P x) := fun w => (e ⟨w⟩ x ▸ firstSlot bytes (rule ⟨w⟩) x : FirstSlot (P x)) w
  have opened := opened passes bytes rule
  let own w s := Rooms.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareUnder (rooms.stamped bytes x) budget (w, s) := by rw [e ⟨w⟩]; exact service bytes (rule ⟨w⟩) x w s budget
  have fit w s (m : Tagged rooms) l (k : Admitted (flat m) l) := Rooms.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Keyed.Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  refine Keyed.completeness (modes := Paths.held (modes bytes) (Y.direct x)) (part := Paths.Direct.part (Y.direct x true) (part bytes)) (provider := P x) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) ⟨rfl, id, fun _ _ => rfl⟩
    (begins x) (opened x) (first x) ⟨passes.requests.1, by omega, by omega⟩ takes
    (fun w s => ⟨(names ((passes.first, 0), someTag)).1, (Final.Keyed.Proof.fits formed.1 ..).2 (fit w s (names ((passes.first, 0), someTag)).1 _ ⟨(Rooms.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩)⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun w s => ?_
  rw [running, service, show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreRooms)]
  exact Kits.serves bytes x formed (own w s) budget (turns + 1)
/-- Under all bytes. -/
theorem complete (checked : Checked pp) (bytes : checked.toPasses.rooms.Seal) (rule : checked.toPasses.Rule) : Preprocessing.Completeness pp.relation.withLinks (keyed checked.toPasses bytes inner rule).linking.argument (renewing pp.par.links pp.par.requests turns) 0 := by
  let passes := checked.toPasses; let rooms := passes.rooms; let Y := rooms.outerUnder bytes; let flat := flat passes; let Admitted := pp.Admitted; have formed := checked.formed
  exact Once.completeAhead (modes := modes bytes) (place := place rooms) (Y := Y) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·)) rfl (Kits.honestOnce bytes formed) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => ⟨(quietIndex bytes formed _).few, Indexed.Proof.fewPasted (modes := Paths.held (modes bytes) (Y.direct x)) (place := place rooms) (X := Y.inner.held _) (Kits.fewHeld bytes formed x)⟩) (fun h name => indexed bytes formed (fun name : pp.Key => name.1.1) h name name.1.2) (opened passes bytes rule) (held checked bytes rule)
end Proof
/-- **Binding and soundness**, where the adversary picks public parameters and sealer from any family, after queries. -/
theorem soundForAnyInputs {Input : Type} (pp : Input → PublicParameters) {asks} (few : asks ≤ 2 ^ 32) (sealer : Input → Sealer asks) (rule : Keyed.Rooms.Rule) :
    let F : Family 256 (pp · |>.Key) (pp · |>.Weights) (pp · |>.Safeguard) fun _ => Request := ⟨(Digests <| pp ·), fun i => (digests (sealer i) (pp i)).asExperimentStep.toCommitAndProve, fun i d => (named inner rule (pp i) d).argument⟩
    let E i d := (named inner rule (pp i) d).extractor; let ε a b := pickedError (asks + 4484) (a + b)
    F.Binding E ε ∧ F.Soundness (pp · |>.relation) E ε ∧ (F.linked fun i d => (named inner rule (pp i) d).linking).Soundness (pp · |>.relation.withLinks) (fun i d => (named inner rule (pp i) d).linking.extractor (E i d)) ε :=
  sound (broughtGame 0) (openGame Picked.Proof.model) (openGame Picked.Proof.guard) (fun i => .step (.of (Proof.tested (sealer i) (pp i)).queryBound))
    (fun _ _ => .ifPasses fun takes => Proof.falls inner takes _ fun _ => Proof.tied takes) (fun _ => (Picked.Proof.within (by omega) (by omega)).1) fun _ => (Picked.Proof.within (a := 0) (Nat.zero_le _) (by omega)).2
/-- **Binding and soundness with spec and parameters picked after queries**, for rooms. -/
theorem isSound (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) : let ε a b := pickedError (asks + 4484) (a + b)
    (scheme inner planner sealer rule).IsSound (fun pp d => (named inner rule pp d).extractor) ε ε :=
  let ⟨a, b, c⟩ := soundForAnyInputs inner (fun i : _ × _ => planner.derive i.1 i.2) few (fun _ => sealer) rule; ⟨a, b, c⟩
/-- The check passes at the digests of each hash function. -/
def Admitted {asks} (sealer : Sealer asks) (pp : PublicParameters) : Prop := ∀ hash, Takes pp ((digests sealer pp).evaluate hash)
theorem givesKeys (planner : Planner) {asks} (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) : (scheme inner planner sealer rule).GivesKeys fun spec par => Admitted sealer (planner.derive spec par) := fun _ _ f =>
  ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
    ⟨(congrArg (fun X : NamedAfter .. => PrCoins f X.argument.index {none} = 0) (NamedAfter.ifPasses_pos takes)).mpr (keysAhead _ f), ⟨(takes.toPasses.first, 0)⟩, takes.requests.1⟩⟩
/-- The rooms pin the same one-time texts, and state the same of model, safeguard and layout. -/
def OneText (pp : PublicParameters) : Prop := ∀ room, let own := pp.pinned room; let first := pp.pinned 0; let files := pp.files room
  (∀ part < 2, (Bridge.rolesOf part).map own.texts = (Bridge.rolesOf part).map first.texts) ∧ ((pp.room room).part (some own.statement) = (pp.room 0).part (some first.statement) ∧
    (pp.room room).modelPart (some own.statement) = (pp.room 0).modelPart (some first.statement)) ∧ Bridge.reading files.schedules files.layout = Bridge.reading (pp.files 0).schedules (pp.files 0).layout
omit inner passes bytes in
/-- **Some sealer serves all such rooms that pass**, at each hash function, and under BLAKE2b it writes the files' own bytes. -/
theorem someSealer : ∃ sealer : Sealer 6634, ∀ pp, Checked pp → OneText pp → Admitted sealer pp ∧ (digests sealer pp).evaluate blake2b = (fun are => are.rooms.own, true) := by
  let read {pp} (c : Checked pp ∧ OneText pp) : c.1.toAreRooms.rooms.Read := ⟨fun i => (pp.pinned i).texts, fun i => some (pp.pinned i).statement, fun i => ⟨_, _, (c.1.stated i).read⟩, c.2⟩
  let test {pp} (c : Checked pp) := (List.finRange _).mapM fun i => Final.Once.tie (picked c.toPasses c.toAreRooms.rooms.own i)
  let step {pp} (c : Checked pp ∧ OneText pp) : Det c.1.toAreRooms.rooms.Seal := (test c.1).bind fun tied => bif tied.all id then .done c.1.toAreRooms.rooms.own else (read c).onceSealing
  have few {pp} (c : Checked pp ∧ OneText pp) : FewAlg (step c) 6634 Any := have := c.1.few
    FewAlg.bind (a := 4416) (FewAlg.mono (fun _ => id) (Indexed.Rooms.Proof.few_each (c := fun _ => 138) (fun _ => Final.Once.Brought.tie_few _) _) (by simp; omega))
      (fun b _ => by cases b.all id; exacts [few_back (Final.Rooms.Once.sealing_ties (read c) c.1.unlisted).1, trivial]) (by decide)
  let sealer : Sealer 6634 := fun pp are => if c : Checked pp ∧ OneText pp then ⟨step c, few c⟩ else ⟨.done are.rooms.noBytes, trivial⟩
  refine ⟨sealer, fun pp c one => ?_⟩
  let rooms := c.toAreRooms.rooms
  have runs h : (sealer pp c.toAreRooms).1.evaluate h = if ∀ i, (Final.Once.tie (picked c.toPasses rooms.own i)).evaluate h = true then rooms.own else (read ⟨c, one⟩).onceSealing.evaluate h := by
    rw [show sealer pp c.toAreRooms = _ from dif_pos ⟨c, one⟩]; dsimp only [step, test]; rw [through_evaluate_bind, evaluate_mapM]
    split <;> rename_i t
    · rw [show List.all _ id = true by simpa using t]; rfl
    · rw [show List.all _ id = false by simpa using t]; rfl
  have own i := Proof.own_at rooms i
  refine ⟨fun h => ?_, ?_⟩
  · rw [Proof.digests_eq c.toPasses, runs]; split
    · exact ⟨c, decide_eq_true ‹_›, fun i => (congrArg (fun b => ((rooms.setup i).sealed b).FormedOnce) (own i)).mpr (c.formed.2 i).1⟩
    have t i := Final.Rooms.Once.Proof.sealing_tied (read ⟨c, one⟩) h i
    exact ⟨c, decide_eq_true fun i => (t i).1, fun i => (t i).2 (c.formed.2 i).1 (Picked.Kits.formed_sealed _ (c.formed.1 i).1)⟩
  have t i : (Final.Once.tie (picked c.toPasses rooms.own i)).evaluate blake2b = true := by
    obtain ⟨x, same, u, ⟨v, w⟩, t⟩ := Final.Once.anyFiles_atTheProgram (rooms.setup i) (c.stated i).read ⟨(c.formed.2 i).1, c.unlisted i⟩
    rw [Final.Once.tie, Final.Picked.part, Final.Picked.modelPart, same, u, v, w] at t
    have e : (picked c.toPasses rooms.own i).files = (rooms.setup i).toPublicFiles := congrArg (rooms.setup i).sealed (own i)
    rw [Final.Once.tie, e]; exact t
  rw [Proof.digests_eq c.toPasses, runs, if_pos t]; exact Prod.ext rfl (decide_eq_true t)
namespace Proof
variable (N : ∀ i, Names (passes.rooms.setup i).Places)
omit bytes inner
abbrev front (pp : PublicParameters) (i : pp.Room) : ℕ := (pp.files i).schedules.describe.length
def modesFor : Modes (Tagged passes.rooms) pp.Weights pp.Safeguard ℕ := let S i := (passes.rooms.setup i).kernel
  { (S 0).modesAt (N 0) (front pp 0) with Name := ℕ, Proof := ProofFiles, batch m := ((S m.1).modesAt (N m.1) (front pp m.1)).batch m.2 }
def outerFor : Paths.Outer (Indexed.paired (modesFor passes N) (place passes.rooms)) := passes.rooms.outerBy N (front pp) (fun i => (passes.rooms.setup i).indexFrame) (passes.rooms.setup 0).onceFrame
def partFor : Committed (modesFor passes N).Name pp.Safeguard := Once.partAt (passes.rooms.setup 0).kernel (N 0) (front pp 0)
def indexFor : Det (pp.Key → Paths.Indexed Tag) := let s := passes.rooms.setup
  ((List.finRange _).mapM fun i => ((s i).kernel.sealingAt (N i) (front pp i) (s i).indexFrame).make (Final.Proof.facts (s i)).2.1.some).bind fun made => .done fun name => made.getD name.1.1 ⟨someTag, [], fun _ => [], default⟩
def stepsFor (P : Stamps → Keyed.Provider (Tagged passes.rooms) pp.Weights pp.Safeguard ((List ℕ → ZMod p128) × Salts) Picked.Proof.Coins) : Σ A : Argument 256 pp.Key pp.Weights pp.Safeguard Request, Linking A × Extractor A :=
  let Fits (m : Tagged passes.rooms) := (pp.room m.1).WellFormed; let O := Once.ahead (outerFor passes N) (partFor passes N) Fits P pp.key (indexFor passes N)
  ⟨O.argument, O.linking, O.extractor (Indexed.extractor (outerFor passes N).inner (partFor passes N) Fits _ pp.key (indexFor passes N) passes.rooms.extractor passes.rooms.safeguardExtractor)⟩
theorem sameProvider (rule : passes.Rule) : serving passes passes.rooms.own rule = Once.Rooms.serving passes rule := by
  let rooms := passes.rooms
  have one (files : PublicFiles) (a b c d) : (files.kernel.under (files.names { files.own with frame := a, safeguardFrame := b, oneTime := c, safeguardOneTime := d }) files.schedules.describe.length).describe = files.taggedKernel.describe := by
    obtain ⟨_, _, _ | _⟩ := files <;> rfl
  have own (files : PublicFiles) : let S := files.kernel; let T := files.schedules; S.bound = T.model.bound ∧ S.guard.bound = T.guard.bound ∧ S.frame = T.model.frame ∧ S.guardFrame = T.guard.frame := by obtain ⟨_, _, _ | _⟩ := files <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have e made : rooms.namesAt made = rooms.namesTagged (rooms.stamping.bytes made) := by
    obtain ⟨a, b, c, d⟩ := own (rooms.setup 0)
    refine Eq.trans ?_ (congrArg (Names.mk _ _ _ _) (funext fun m => congrFun (one (rooms.setup m.1) ..).symm m.2))
    simp only [Final.Rooms.namesAt, Final.Rooms.stampedNames, Names.stamped, Spun.ownNames, a, b, c, d]; rfl
  funext made
  by_cases some : Nonempty pp.Weights
  · refine (show _ = provider rooms.own (rule some) made from dif_pos some).trans (.trans ?_ (show _ = Once.Rooms.provider (rule some) made from dif_pos some).symm)
    exact congrArg (providerAt (rule some)) (e made).symm
  · exact (dif_neg some).trans (dif_neg some).symm
end Proof
omit bytes in
/-- **Under the files' own bytes all steps are those of KL/OnceSchemeRooms**, whose verifier is the program's. -/
theorem atOwnBytes (rule : passes.Rule) : let X := keyed passes passes.rooms.own inner rule; let Y := Once.Rooms.keyed passes rule
    X.argument = Y.argument ∧ X.linking ≍ Y.linking ∧ X.extractor ≍ Y.extractor := by
  intro X Y; let rooms := passes.rooms
  have names : (fun i => (rooms.setup i).names (rooms.own.at i)) = fun i => (rooms.setup i).kernel.ownNames := funext fun i => (congrArg _ (Proof.own_at rooms i)).trans (rooms.setup i).names_own
  have a : (⟨X.argument, X.linking, X.extractor⟩ : Σ A, Linking A × Extractor A) = Proof.stepsFor passes (fun i => (rooms.setup i).names (rooms.own.at i)) (serving passes rooms.own rule) := by computes
  have b : Proof.stepsFor passes (fun i => (rooms.setup i).kernel.ownNames) (Once.Rooms.serving passes rule) = ⟨Y.argument, Y.linking, Y.extractor⟩ := by computes
  have k {A B : Argument 256 pp.Key pp.Weights pp.Safeguard Request} {L E L' E'} (e : (⟨A, L, E⟩ : Σ A, Linking A × Extractor A) = ⟨B, L', E'⟩) : A = B ∧ L ≍ L' ∧ E ≍ E' := by cases e; exact ⟨rfl, .rfl, .rfl⟩
  exact k ((a.trans (congrArg₂ (Proof.stepsFor passes) names (Proof.sameProvider passes rule))).trans b)
end KL.Picked.Rooms
