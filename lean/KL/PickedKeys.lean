-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKeys.lean: the single theorem for any setups on one pair of commitments, where step 2 hashes programs, tapes and texts by the oracle, and inputs and secrets are picked after queries. Inputs, planner, rules and relation are those of KL/KeyedAny.
Step 2 tests each key's digests, so the numbers in use have a bound, and the error grows by 138 / 2^128 a number. The text follows KL/PickedRooms and PickedRoomsTop. -/
import KL.PickedKeysSystem
import KL.PickedLater
import KL.PickedRoomsTop
noncomputable section
namespace KL.Picked.Any
open KL.Klv hiding turns
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128 Given
open CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Keyed.Any (Planner PublicParameters Routines claims)
open Late.Any (Tagged place)
open Final.Keys.Under
open Keyed.Once (later earlier plainError)
open Lifetime (turns)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
section
variable {Name : Type} {keys : Final.Keys Name} (bytes : keys.Seal) {staff : keys.Staff}
def weightsOf : Commitment → QueryLog → Option keys.Weights := (keys.setup keys.base).extractorUnder (bytes.at keys.base)
def safeguardOf : Commitment → QueryLog → Option keys.Safeguard := (keys.setup keys.base).safeguardExtractorUnder (bytes.at keys.base)
/-- Keyed.Once.Any.provider, at any names. -/
def providerAt (routines : Routines staff) (N : Names (Tagged keys)) : Keyed.Provider (Tagged keys) keys.Weights keys.Safeguard ((List ℕ → ZMod p128) × Salts) (((List ℕ → ZMod p128) × (List Bytes → List ℕ → ZMod p128)) × Salts) :=
  let C := staff.tagged.named N
  .ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts)
    (fun weights safeguard => Cards.Rooms.sideUnder (routines.routine weights safeguard).tagged staff.someTagged (weights, safeguard) N)
    (fun weights safeguard => Cards.Rooms.renewalsUnder (routines.routine weights safeguard).tagged staff.links staff.someTagged (weights, safeguard) N) Prod.mk
    (withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) staff.someTagged (fun weights => Once.modelProver C.S C.H { routines.model weights with } weights) ((C.firstAt staff.someTagged).safeguard.get rfl) rfl
def provider (routines : Routines staff) (made : Stamps) := providerAt routines (keys.namesTagged (keys.stamped bytes made))
end
variable [Lifetime] (most : ℕ)
/-- The check of KL/OnceSchemeKeys; the numbers in use are small, and no index reads a list of places. -/
structure Checked (pp : PublicParameters) : Prop extends pp.Passes where
  formed : toAreKeys.keys.FormedOnce
  unlisted : ∀ name, (pp.publicFiles name).Unlisted
  small : ∀ name : pp.Name, name.1 < most
/-- The small numbers in use. -/
def numbers (pp : PublicParameters) : List pp.Name := (List.range most).filterMap fun n => if h : n = 0 ∨ pp.used n then some ⟨n, h⟩ else none
variable {most}
variable {pp : PublicParameters}
/-- The files of a key with these bytes where digests stand. -/
def picked (passes : pp.Passes) (bytes : passes.keys.Seal) (room : pp.Name) : Final.Picked :=
  { bytes.at room with setup := passes.keys.setup room, texts := (pp.pinned room).texts, statement := some (pp.pinned room).statement, read := ⟨_, _, (passes.stated room).read⟩ }
/-- **Any way to write the digests**, with so many queries. -/
abbrev Sealer (asks : ℕ) : Type := ∀ (pp : PublicParameters) (are : pp.AreKeys), {step : Det are.keys.Seal // FewAlg step asks Any}
abbrev Digests (pp : PublicParameters) : Type := (∀ are : pp.AreKeys, are.keys.Seal) × Bool
variable (most) in
/-- **Step 2** writes the digests and tests those of each key, as klv keep does. -/
def digests {asks} (sealer : Sealer asks) (pp : PublicParameters) : Det (Digests pp) :=
  if passes : pp.Passes then (sealer pp passes.toAreKeys).1.bind fun bytes => ((numbers most pp).mapM fun room => Final.Once.tie (picked passes bytes room)).bind fun tied => .done (fun _ => bytes, tied.all id)
  else .done (fun are => ⟨[], [], [], [], fun _ => [], fun _ => [], fun _ => [], none⟩, false)
variable (most) in
/-- **The indexer's check.** -/
structure Takes (pp : PublicParameters) (d : Digests pp) : Prop extends Checked most pp where
  tied : d.2 = true
  sealed : ∀ room, (toAreKeys.keys.sealed (d.1 toAreKeys) room).FormedOnce
variable (passes : pp.Passes) (bytes : passes.keys.Seal)
def serving (rule : passes.Rule) (made : Stamps) : Keyed.Provider (Tagged passes.keys) pp.Weights pp.Safeguard (modes bytes).model.Randomness (part bytes).Randomness :=
  if some : Nonempty pp.Weights then provider bytes (rule some) made else Keyed.Rooms.nobody some
/-- The simulator of the service after each list of queries. It reads no rule. -/
abbrev Inner : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes), passes.keys.Seal → Trace 256 → LinkingSimulator (Keyed.face (Tagged passes.keys)) (List ProofFiles) (List Bool × List ℕ) (List ℕ)
variable (inner : Inner)
/-- Keyed.Once.Any.keyed, under these bytes. -/
def keyed (rule : passes.Rule) : NamedAfter 256 pp.Key pp.Weights pp.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := passes.keys.outerUnder bytes; let Fits (m : Tagged passes.keys) := (pp.publicFiles m.1).WellFormed
  madeLate Y (part bytes) Fits (serving passes bytes rule) pp.key (weightsOf bytes) (safeguardOf bytes)
    fun asked => Keyed.simulator (modes bytes) (part bytes) Fits (Once.serving Y (part bytes) (serving passes bytes rule)) _ (inner pp passes bytes asked) turns
namespace Proof
open Picked.Proof
section
omit [Lifetime]
variable {Name : Type} {keys : Final.Keys Name} (bytes : keys.Seal)
theorem finds (i c log) : (keys.setup i).extractorUnder (bytes.at i) c log = (weightsOf bytes c log).map (·.at i) ∧ (keys.setup i).safeguardExtractorUnder (bytes.at i) c log = (safeguardOf bytes c log).map (·.at i) := by
  have k (files : PublicFiles) (y) : let O := (files.sealedKernel y).oneTime.finds c log; (files.extractorUnder y c log).map Subtype.val = O.1.map Subtype.val ∧ (files.safeguardExtractorUnder y c log).map Subtype.val = O.2.map Subtype.val := by
    rw [files.sealedKernel_eq]; exact ⟨rfl, rfl⟩
  exact ⟨Option.map_injective Subtype.val_injective ((((k ..).1.trans (onceUnder bytes (fun O => (O.finds c log).1.map Subtype.val) i)).trans (k ..).1.symm).trans (Option.map_map Subtype.val (Keys.Weights.at · i) _).symm),
    Option.map_injective Subtype.val_injective ((((k ..).2.trans (onceUnder bytes (fun O => (O.finds c log).2.map Subtype.val) i)).trans (k ..).2.symm).trans (Option.map_map Subtype.val (Keys.Safeguard.at · i) _).symm)⟩
/-- One-time files go to the base, a request to the key of its places. -/
def inRoom (m : (Stamps × Option Bytes × Option Bytes) ⊕ List Token × List Token × keys.KeyedProof × List Bytes) : Σ i, (Stamps × Option Bytes × Option Bytes) ⊕ List Token × List Token × (keys.setup i).KeyedProof × List Bytes :=
  m.elim (fun x => ⟨keys.base, .inl x⟩) fun x => ⟨x.2.2.1.1.1.1, .inr (x.1, x.2.1, ((x.2.2.1.1.1.2, x.2.2.1.1.2), x.2.2.1.2), x.2.2.2)⟩
variable {bytes} (formed : keys.FormedOnce)
include formed
theorem wrong_inRoom {h c log m} : let Y : Paths.Outer (Indexed.paired (modes bytes) (place keys)) := keys.outerUnder bytes; let s := keys.setup (inRoom m).1; let y := bytes.at (inRoom m).1
    Y.Wrong (takes bytes) (part bytes) (weightsOf bytes) (safeguardOf bytes) (fun m w => (keys.setup m.1).ValidOutput (w.at m.1)) (fun m w g => (keys.setup m.1).IsVerdict (w.at m.1) (g.at m.1)) h c log m →
    (s.outerUnder y).Wrong (s.takesUnder y) (s.partUnder y) (s.extractorUnder y) (s.safeguardExtractorUnder y) (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log (inRoom m).2 := by
  obtain ⟨z, a, b⟩ | ⟨p, o, π, y⟩ := m <;> rintro _ _ _ ⟨yes, no⟩; · exact ⟨yes, no⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨yes, l, (congrArg (Check.at h <| · >>= _) (batchUnder bytes formed c π)).symm.trans pass, fun ⟨w, a, g, b, k⟩ => no ?_⟩
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((finds bytes _ c.1 log).1.symm.trans a)
  obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((finds bytes _ c.2 log).2.symm.trans b)
  exact ⟨w, a', g, b', k⟩
omit formed
variable (bytes)
variable {staff : keys.Staff} (routines : Routines staff) (made : Stamps)
theorem starts : Starts (provider bytes routines made) :=
  starts_ofHonest (fun _ _ => rfl) (fun _ _ => rfl) Nat.one_pos fun w s r => let C := staff.tagged.named (keys.namesTagged (keys.stamped bytes made)); (congrArg (fun t : Witness (keys.setup keys.base).kernel.model => Once.modelProver C.S C.H { t with } w r) (routines.weightsAlone w s) :)
theorem opens : Opens (modes := modes bytes) (part := part bytes) (provider bytes routines made) := fun w s r h => by
  let y := keys.stamped bytes made; let C := staff.tagged.named (keys.namesTagged y); let P := provider bytes routines made; let S := (keys.setup keys.base).kernel; let x := (keys.setup keys.base).names (bytes.at keys.base); let n := (bytes.batch keys.base).length
  have k : Opens (modes := modes y) (part := part y) P := opens_ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (first := staff.someTagged) (fun _ _ => rfl) fun _ _ _ => rfl
  exact k w s r h
theorem firstSlot : FirstSlot (provider bytes routines made) := firstSlot_ofHonest fun _ _ _ _ => rfl
theorem service (w s budget) : ((provider bytes routines made).service w s).within budget = (Keys.Proof.adopting (routines.routine w s)).bareUnder (keys.stamped bytes made) budget (w, s) := by
  rw [← adoptedUnder]; rfl
end
omit [Lifetime] in
theorem listed {name : pp.Name} (small : name.1 < most) : name ∈ numbers most pp := List.mem_filterMap.2 ⟨name.1, List.mem_range.2 small, dif_pos name.2⟩
omit [Lifetime] in
theorem fewNumbers : (numbers most pp).length ≤ most := (List.length_filterMap_le ..).trans_eq List.length_range
theorem tested {asks} (sealer : Sealer asks) (pp) : FewAlg (digests most sealer pp) (asks + 138 * most) Any := by
  unfold digests; split; swap; · trivial
  have := fewNumbers (most := most) (pp := pp)
  exact FewAlg.bind (sealer pp _).2 (fun _ _ => Indexed.Proof.few_map _ (FewAlg.mono (fun _ => id) (Indexed.Rooms.Proof.few_each (c := fun _ => 138) (fun _ => Final.Once.Brought.tie_few _) _) (by simp; omega))) le_self_add
theorem digests_eq {asks} (sealer : Sealer asks) (small : ∀ name : pp.Name, name.1 < most) (hash) : let bytes := (sealer pp passes.toAreKeys).1.evaluate hash
    (digests most sealer pp).evaluate hash = (fun _ => bytes, decide (∀ room, (Final.Once.tie (picked passes bytes room)).evaluate hash = true)) := by
  rw [digests, dif_pos passes, through_evaluate_bind, through_evaluate_bind, evaluate_mapM]
  exact Prod.ext rfl (Bool.eq_iff_iff.2 (by simpa [DeterministicOracleAlgorithm.evaluate] using ⟨fun k a b => k a b (listed (small _)), fun k a b _ => k a b⟩))
theorem tied {asks} {sealer : Sealer asks} {d hash} (takes : Takes most pp d) (m : d ∈ ((digests most sealer pp).asExperimentStep.toCommitAndProve.run hash).support) (room) : (Final.Once.tie (picked takes.toPasses (d.1 takes.toAreKeys) room)).evaluate hash = true := by
  rw [RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, PMF.mem_support_pure_iff, digests_eq takes.toPasses _ takes.small] at m
  have e := congrFun (congrArg Prod.fst m) takes.toAreKeys
  exact (congrArg (fun b => (Final.Once.tie (picked takes.toPasses b room)).evaluate hash) e).trans (of_decide_eq_true ((congrArg Prod.snd m).symm.trans takes.tied) room)
theorem falls {d} (takes : Takes most pp d) (rule) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ room, (Final.Once.tie (picked takes.toPasses (d.1 takes.toAreKeys) room)).evaluate h = true) :
    Falls (keyed takes.toPasses (d.1 takes.toAreKeys) inner rule) pp.relation 8 4 (2 ^ 42) Ok Wins (OpensOther model) (OpensOther guard) := by
  let keys := takes.toPasses.keys; let bytes := d.1 takes.toAreKeys
  let x (i) : Final.Once.Brings := ⟨picked takes.toPasses bytes i, takes.sealed i, Final.Once.Proof.unlistedAt (takes.unlisted i)⟩
  refine fallsLate (modes := modes bytes) (place := place keys) (Y := keys.outerUnder bytes) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) rfl (honestOnce bytes takes.formed) (quietMake bytes takes.formed).pays (by decide)
    (fun c m => some ⟨x (inRoom m).1, c, Picked.Proof.moved _ (inRoom m).2⟩) (fun h yes _ _ m k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes _⟩, wrong_moved (wrong_inRoom takes.formed ?_)⟩)
    (fun w r => some ⟨(x keys.base).1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel (x keys.base).1 k⟩) (fun w (r : Picked.Proof.Coins) => some ⟨(x keys.base).1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard (x keys.base).1 k⟩
  rwa [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true takes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true takes.toAreKeys)] at k
theorem opened (rule : passes.Rule) (x) : Opens (modes := modes bytes) (part := part bytes) (serving passes bytes rule x) := fun w =>
  (congrArg (Opens (modes := modes bytes) (part := part bytes)) (show serving passes bytes rule x = _ from dif_pos ⟨w⟩)).mpr (opens bytes (rule ⟨w⟩) x) w
abbrev flat (m : Tagged passes.keys) : pp.Mode := ⟨m.1, m.2.1⟩
theorem held (checked : Checked most pp) (bytes : checked.toPasses.keys.Seal) (rule : checked.toPasses.Rule) (x) : let passes := checked.toPasses; let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := passes.keys.outerUnder bytes
    Preprocessing.Completeness (Once.tagged pp.key (pp.Valid <| flat passes ·) (pp.IsVerdict <| flat passes ·) (pp.Admitted <| flat passes ·) (place passes.keys))
      (Once.heldLinks Y (part bytes) (fun m => (pp.publicFiles m.1).WellFormed) (serving passes bytes rule) pp.key (place passes.keys) x).argument (renewing pp.par.links pp.par.requests turns) 0 := by
  let passes := checked.toPasses; let keys := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes bytes rule; let Y := keys.outerUnder bytes; let Fits (m : Tagged keys) := (pp.publicFiles m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged keys × ℕ := (place keys ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat := flat passes; let Admitted := pp.Admitted
  have e some x : P x = provider bytes (rule some) x := dif_pos some
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ starts bytes (rule ⟨w⟩) x : Starts (P x)) w
  have first x : FirstSlot (P x) := fun w => (e ⟨w⟩ x ▸ firstSlot bytes (rule ⟨w⟩) x : FirstSlot (P x)) w
  have opened := opened passes bytes rule
  let own w s := Keys.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareUnder (keys.stamped bytes x) budget (w, s) := by rw [e ⟨w⟩]; exact service bytes (rule ⟨w⟩) x w s budget
  have fit w s (m : Tagged keys) l (k : Admitted (flat m) l) := Keys.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Keyed.Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  refine Keyed.completeness (modes := Paths.held (modes bytes) (Y.direct x)) (part := Paths.Direct.part (Y.direct x true) (part bytes)) (provider := P x) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) ⟨rfl, id, fun _ _ => rfl⟩
    (begins x) (opened x) (first x) ⟨passes.requests.1, by omega, by omega⟩ takes
    (fun w s => ⟨(names ((passes.first, 0), someTag)).1, (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit w s (names ((passes.first, 0), someTag)).1 _ ⟨(Keys.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩)⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (keys.setup m.1) _ _ v.2.1).unique x.2 y.2) fun w s => ?_
  rw [running, service, show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreKeys)]
  exact serves bytes x formed (own w s) budget (turns + 1)
theorem pasting (checked : Checked most pp) (bytes : checked.toPasses.keys.Seal) : let keys := checked.toPasses.keys; let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := keys.outerUnder bytes
    (∀ m, FewAlg (Y.inner.make m) (2 ^ 48) Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner (part bytes) mode made model safeguard proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any :=
  ⟨fewMake bytes checked.formed, Indexed.Proof.fewPasted (modes := modes bytes) (place := place _) (fewPaste bytes checked.formed)⟩
/-- Under all bytes. -/
theorem complete (checked : Checked most pp) (bytes : checked.toPasses.keys.Seal) (rule : checked.toPasses.Rule) : Preprocessing.Completeness pp.relation.withLinks (keyed checked.toPasses bytes inner rule).linking.argument (renewing pp.par.links pp.par.requests turns) 0 := by
  let passes := checked.toPasses; let keys := passes.keys; let Y := keys.outerUnder bytes; let flat := flat passes; let Admitted := pp.Admitted; have formed := checked.formed
  exact Once.completeLate (modes := modes bytes) (place := place keys) (Y := Y) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·)) rfl (honestOnce bytes formed) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    someTag (fun x => ⟨fewMake bytes formed, Indexed.Proof.fewPasted (modes := Paths.held (modes bytes) (Y.direct x)) (place := place keys) (X := Y.inner.held _) (fewHeld bytes formed x)⟩) (honest bytes formed) (opened passes bytes rule) (held checked bytes rule)
end Proof
variable (most) in
/-- The check passes at the digests of each hash function. -/
def Admitted {asks} (sealer : Sealer asks) (pp : PublicParameters) : Prop := ∀ hash, Takes most pp ((digests most sealer pp).evaluate hash)
omit inner passes bytes
/-- **The simulator of the service**, under these bytes and begun on given answers. -/
def below : Inner := fun pp passes bytes l => let keys := passes.keys
  if some : Nonempty pp.Weights then Once.Any.innerBelow (passes.staff some) (keys.outerUnder bytes).make (fun made => keys.namesTagged (keys.stamped bytes made)) l else Keyed.OneSetup.idle
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem Proof.hides (checked : Checked most pp) (bytes : checked.toPasses.keys.Seal) (rule : checked.toPasses.Rule) : (keyed checked.toPasses bytes below rule).Hides pp.relation pp.par.requests pp.par.links turns (2 ^ 56) (2 ^ 64) plainError 3 := by
  let passes := checked.toPasses; let keys := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes bytes rule; let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := keys.outerUnder bytes; let Fits (m : Tagged keys) := (pp.publicFiles m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged keys × ℕ := (place keys ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat := Proof.flat passes; let Admitted := pp.Admitted
  have once := quietMake bytes formed
  refine .of_linked (le_min_iff.1 passes.requests.2).2 (Once.Coinless.more (Once.latePlain (modes := modes bytes) (place := place keys) (Y := Y) ⟨once.few, once.plain⟩) (by norm_num)) (Proof.complete below checked bytes rule) fun l le => ?_
  have e some x : P x = provider bytes (rule some) x := dif_pos some
  have e' some : below pp passes bytes l = _ := dif_pos some
  have renews some : (passes.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ Proof.starts bytes (rule ⟨w⟩) x : Starts (P x)) w
  let own w s := Keys.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareUnder (keys.stamped bytes x) budget (w, s) := by rw [e ⟨w⟩]; exact Proof.service bytes (rule ⟨w⟩) x w s budget
  have fit w s (m : Tagged keys) l (k : Admitted (flat m) l) := Keys.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Keyed.Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  let A := keys.setup keys.base
  have c := Final.Proof.checked A.accepted; have F := (formed.2 keys.base).1.2.1
  have hidden := hiddenAt (l := l) (modes := modes bytes) (part := part bytes) (provider := .behind Y.make P) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) (most := later) (inner := below pp passes bytes l)
    (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold later; omega) takes
    (fun w s name request v ok => (Late.Any.Proof.told (own w s) name.1.1 name.2 (fit w s (names name).1 _ ok) v.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact Once.Any.hidesBy (l := l) formed (own w s) (passes.staff ⟨w⟩) rfl (renews ⟨w⟩) once.few.queryBound _ ((funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget : Mix.Real _ _ fun x => (own w s).bareUnder (keys.stamped bytes x) budget (w, s))) (by unfold earlier; omega)
  refine HidesAt.upTo (Once.lateAt (modes := modes bytes) (place := place keys) (Y := Y) (part := part bytes) (provider := P) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) once.few (Once.Proof.fewPastesBy (x := A.names (bytes.at keys.base)) (n := (bytes.batch keys.base).length) · c.1.passes c.2.1 F) hidden someTag (Proof.pasting checked bytes)) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact Once.sumsAt passes.links.2 (.inr rfl)
theorem Proof.few {asks} (few : asks + 138 * most ≤ 2 ^ 40) (sealer : Sealer asks) (pp) : (digests most sealer pp).asExperimentStep.toCommitAndProve.QueryBound (2 ^ 56) :=
  (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound
/-! ## The check can be met, and the steps under the files' own bytes -/

/-- The keys pin the same one-time texts, and state the same of model, safeguard and layout. -/
def OneText (pp : PublicParameters) : Prop := ∀ name : pp.Name, let own := pp.pinned name; let first := pp.pinned 0; let files := pp.files name
  (∀ part < 2, (Bridge.rolesOf part).map own.texts = (Bridge.rolesOf part).map first.texts) ∧ ((pp.publicFiles name).part (some own.statement) = (pp.publicFiles pp.base).part (some first.statement) ∧
    (pp.publicFiles name).modelPart (some own.statement) = (pp.publicFiles pp.base).modelPart (some first.statement)) ∧ Bridge.reading files.schedules files.layout = Bridge.reading (pp.files 0).schedules (pp.files 0).layout
/-- The files' own bytes. -/
def own {Name : Type} (keys : Final.Keys Name) : keys.Seal := let first := (keys.setup keys.base).own
  { first with batch key := (keys.setup key).own.batch, states key := (keys.setup key).own.states, indexFrame key := (keys.setup key).own.indexFrame }
namespace Proof
open Bridge Final.Proof Final.Once.Proof
omit [Lifetime] in
theorem own_at {Name : Type} (keys : Final.Keys Name) (i) : (own keys).at i = (keys.setup i).own := by
  obtain ⟨u, v, -⟩ := (keys.alike i).programs
  simp only [own, Final.Keys.Seal.at, PublicFiles.own]
  show Final.Seal.mk (keys.files keys.base).schedules.model.frame (keys.files keys.base).schedules.guard.frame (keys.files keys.base).schedules.model.bound (keys.files keys.base).schedules.guard.bound _ _ _ _ = _
  rw [← u, ← v]; rfl
variable (most) in
/-- As Rooms.Read.onceSealing. -/
def sealing (passes : pp.Passes) : Det passes.keys.Seal := do
  let T := (pp.files 0).schedules; let first := pp.pinned 0; let base := pp.publicFiles pp.base
  let each ← (numbers most pp).mapM fun name : pp.Name => do
    let U := (pp.files name).schedules; let keyed ← keying U (some (pp.pinned name).statement) (Tie.indexDigest U)
    pure (name.1, ← firstUnder (pp.pinned name).texts { U with states := keyed.1, indexFrame := keyed.2 } 2 64, keyed)
  let frames := (← onceFraming T false, ← onceFraming T true)
  pure ⟨← modelFraming T (pp.files 0).layout (base.modelPart (some first.statement)), ← guardFraming T (pp.files 0).layout (base.part (some first.statement)), ← firstUnder first.texts (T.framed frames) 0 128,
    ← firstUnder first.texts (T.framed frames) 1 128, (each.lookup ·.1 |>.getD default |>.1), (each.lookup ·.1 |>.getD default |>.2.1), (each.lookup ·.1 |>.getD default |>.2.2), some frames⟩
omit [Lifetime] in
theorem found {P : ℕ → Prop} {β : Type} (f : Subtype P → β) {a} : ∀ {l : List (Subtype P)}, a ∈ l → (l.map fun x => (x.1, f x)).lookup a.1 = some (f a)
  | x :: l, m => by
    by_cases e : a = x; · subst e; simp
    rw [List.map_cons, List.lookup_cons, beq_false_of_ne (Subtype.val_injective.ne e)]; exact found f ((List.mem_cons.1 m).resolve_left e)
theorem sealing_tied (c : Checked most pp) (one : OneText pp) (hash i) : let bytes := (sealing most c.toPasses).evaluate hash; let files := c.toPasses.keys.sealed bytes i
    (Final.Once.tie (picked c.toPasses bytes i)).evaluate hash = true ∧ files.FormedOnce := by
  let keys := c.toPasses.keys
  obtain ⟨a, b, c'⟩ := one i; have y := Papers.once_kinds (keys.alike i).programs (keys.alike i).matrices; obtain ⟨⟨u, v, z⟩, -⟩ := keys.alike i
  replace u : (pp.files i).schedules.model = (pp.files 0).schedules.model := u
  replace v : (pp.files i).schedules.guard = (pp.files 0).schedules.guard := v
  change _ at y; dsimp only [keys, Keyed.Any.PublicParameters.AreKeys.keys] at y
  have first frames part (lt : part < 2) : firstUnder (pp.pinned 0).texts ((pp.files 0).schedules.framed frames) part = firstUnder (pp.pinned i).texts ((pp.files i).schedules.framed frames) part := by
    funext _; simp only [firstUnder, Tie.firstDigest, Tie.firstText, Tie.filesAt, Tie.reelsAt, a part lt]; rcases part with _ | _ | _
    exacts [by simp only [programsOf, tapesAt, keyedAt, Papers.framed, Bridge.movesOf] at y ⊢; simp only [u] at y ⊢; simp only [y], by simp only [programsOf, tapesAt, keyedAt, Papers.framed, Bridge.movesOf] at y ⊢; simp only [v] at y ⊢; simp only [y], by omega]
  have once : onceFraming (pp.files 0).schedules = onceFraming (pp.files i).schedules := funext fun g => by cases g <;> simp only [onceFraming, Tie.halfAt, u, v]
  have framing : guardFraming (pp.files 0).schedules (pp.files 0).layout = guardFraming (pp.files i).schedules (pp.files i).layout := by funext _; simp only [guardFraming, c']
  have framing' : modelFraming (pp.files 0).schedules (pp.files 0).layout = modelFraming (pp.files i).schedules (pp.files i).layout := by funext _; simp only [modelFraming, c']
  generalize e : (sealing most c.toPasses).evaluate hash = x
  simp only [sealing, first _ 0 (by decide), first _ 1 (by decide), once, framing, framing', ← b.1, ← b.2, evaluate_bind, evaluate_pure, evaluate_mapM] at e
  subst e
  have m := listed (c.small i)
  refine ⟨?_, renamedForm (c.formed.2 i).1 _ (T := (pp.files i).schedules) (statement := some (pp.pinned i).statement) (ix := Tie.indexDigest (pp.files i).schedules) (hash := hash) (fun _ => rfl) rfl ?_ (Kits.formed_sealed _ (c.formed.1 i).1)⟩
  · refine Final.Once.Proof.passes (Final.Proof.passesBy rfl rfl rfl rfl ?_ ?_) (Bool.rec rfl rfl) <;> simp only [picked, Final.Picked.files, Final.Picked.seal, Final.Keys.Seal.at, PublicFiles.sealed] <;> rw [found _ m] <;> rfl
  · simp only [Final.Keys.Seal.at]; rw [found _ m]; rfl
theorem sealing_few (passes : pp.Passes) : FewAlg (sealing most passes) (65 * most + 138) Any := by
  let x i : Final.Picked := picked passes (own passes.keys) i; have few i := (Final.Proof.taken (x i)).2.1; have := fewNumbers (most := most) (pp := pp)
  exact Counted.step (few_le (few_mapM (c := 65) fun i _ => Counted.step (Final.Proof.deepKeying_few (passes.keys.setup i) _) (fun _ _ => Counted.step (Final.Proof.batchUnder_few (by exact few i 2 (by decide)) _) (fun _ _ => Counted.done trivial) (by decide)) (by decide))
    (show (numbers most pp).length * 65 ≤ 65 * most by omega)) (fun _ _ => Counted.step (Final.Once.Proof.framing_few (Final.Once.Brought.briefOf (x pp.base) false :)) (fun _ _ => Counted.step (Final.Once.Proof.framing_few (Final.Once.Brought.briefOf (x pp.base) true :))
    (fun _ _ => Counted.step (Final.Proof.modelFraming_few ..) (fun _ _ => Counted.step (Final.Proof.guardFraming_few ..) (fun _ _ => Counted.step (Final.Proof.firstUnder_few (by exact few pp.base 0 (by decide)) _)
    (fun _ _ => Counted.step (Final.Proof.firstUnder_few (by exact few pp.base 1 (by decide)) _) (fun _ _ => Counted.done trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
end Proof
variable (most) in
/-- **Some sealer serves all such keys that pass**, at each hash function, and under BLAKE2b it writes the files' own bytes. -/
theorem someSealer : ∃ sealer : Sealer (203 * most + 138), ∀ pp, Checked most pp → OneText pp → Admitted most sealer pp ∧ (digests most sealer pp).evaluate blake2b = (fun are : pp.AreKeys => own are.keys, true) := by
  let test {pp} (c : Checked most pp) := (numbers most pp).mapM fun i => Final.Once.tie (picked c.toPasses (own c.toAreKeys.keys) i)
  let step {pp} (c : Checked most pp ∧ OneText pp) : Det c.1.toAreKeys.keys.Seal := (test c.1).bind fun tied => bif tied.all id then .done (own c.1.toAreKeys.keys) else Proof.sealing most c.1.toPasses
  have few {pp} (c : Checked most pp ∧ OneText pp) : FewAlg (step c) (203 * most + 138) Any := have := Proof.fewNumbers (most := most) (pp := pp)
    FewAlg.bind (a := 138 * most) (FewAlg.mono (fun _ => id) (Indexed.Rooms.Proof.few_each (c := fun _ => 138) (fun _ => Final.Once.Brought.tie_few _) _) (by simp; omega))
      (fun b _ => by cases b.all id; exacts [(Proof.sealing_few c.1.toPasses).mono (fun _ => id) (by omega), trivial]) (by omega)
  let sealer : Sealer (203 * most + 138) := fun pp are => if c : Checked most pp ∧ OneText pp then ⟨step c, few c⟩ else ⟨.done ⟨[], [], [], [], fun _ => [], fun _ => [], fun _ => [], none⟩, trivial⟩
  refine ⟨sealer, fun pp c one => ?_⟩
  let keys := c.toAreKeys.keys
  have runs h : (sealer pp c.toAreKeys).1.evaluate h = if ∀ i, (Final.Once.tie (picked c.toPasses (own keys) i)).evaluate h = true then (own keys) else (Proof.sealing most c.toPasses).evaluate h := by
    rw [show sealer pp c.toAreKeys = _ from dif_pos ⟨c, one⟩]; dsimp only [step, test]; rw [through_evaluate_bind, evaluate_mapM]
    split <;> rename_i t
    · rw [show List.all _ id = true by simpa using fun a b _ => t ⟨a, b⟩]; rfl
    · rw [show List.all _ id = false by obtain ⟨i, n⟩ := not_forall.1 t; simpa using ⟨i.1, i.2, Proof.listed (c.small i), by simpa using n⟩]; rfl
  have mine i := Proof.own_at keys i
  refine ⟨fun h => ?_, ?_⟩
  · rw [Proof.digests_eq c.toPasses _ c.small, runs]; split
    · exact ⟨c, decide_eq_true ‹_›, fun i => (congrArg (fun b => ((keys.setup i).sealed b).FormedOnce) (mine i)).mpr (c.formed.2 i).1⟩
    have t i := Proof.sealing_tied c one h i
    exact ⟨c, decide_eq_true fun i => (t i).1, fun i => (t i).2⟩
  have t i : (Final.Once.tie (picked c.toPasses (own keys) i)).evaluate blake2b = true := by
    obtain ⟨x, same, u, ⟨v, w⟩, t⟩ := Final.Once.anyFiles_atTheProgram (keys.setup i) (c.stated i).read ⟨(c.formed.2 i).1, c.unlisted i⟩
    rw [Final.Once.tie, Final.Picked.part, Final.Picked.modelPart, same, u, v, w] at t
    have e : (picked c.toPasses (own keys) i).files = (keys.setup i).toPublicFiles := congrArg (keys.setup i).sealed (mine i)
    rw [Final.Once.tie, e]; exact t
  rw [Proof.digests_eq c.toPasses _ c.small, runs, if_pos t]; exact Prod.ext rfl (decide_eq_true t)
namespace Proof
variable (passes : pp.Passes) (N : ∀ i, Names (passes.keys.setup i).Places)
abbrev front (pp : PublicParameters) (i : pp.Name) : ℕ := (pp.files i).schedules.describe.length
def modesFor : Modes (Tagged passes.keys) pp.Weights pp.Safeguard ℕ := let S i := (passes.keys.setup i).kernel
  { (S pp.base).modesAt (N pp.base) (front pp pp.base) with Name := ℕ, Proof := ProofFiles, batch m := ((S m.1).modesAt (N m.1) (front pp m.1)).batch m.2 }
def outerFor : Paths.Outer (Indexed.paired (modesFor passes N) (place passes.keys)) := passes.keys.outerBy N (front pp) (fun i => (passes.keys.setup i).indexFrame) (passes.keys.setup pp.base).onceFrame
def partFor : Committed (modesFor passes N).Name pp.Safeguard := Once.partAt (passes.keys.setup pp.base).kernel (N pp.base) (front pp pp.base)
def stepsFor (P : Stamps → Keyed.Provider (Tagged passes.keys) pp.Weights pp.Safeguard ((List ℕ → ZMod p128) × Salts) Picked.Proof.Coins) : Σ A : Argument 256 pp.Key pp.Weights pp.Safeguard Request, Linking A × Extractor A :=
  let Fits (m : Tagged passes.keys) := (pp.publicFiles m.1).WellFormed; let O := Once.late (outerFor passes N) (partFor passes N) Fits P pp.key
  ⟨O.argument, O.linking, O.extractor (Late.extractor (outerFor passes N).inner (partFor passes N) Fits _ pp.key passes.keys.extractor passes.keys.safeguardExtractor)⟩
theorem sameProvider (rule : passes.Rule) : serving passes (own passes.keys) rule = Once.Any.serving passes rule := by
  let keys := passes.keys
  have one (files : PublicFiles) (a b c d) : (files.kernel.under (files.names { files.own with frame := a, safeguardFrame := b, oneTime := c, safeguardOneTime := d }) files.schedules.describe.length).describe = files.taggedKernel.describe := by
    obtain ⟨_, _, _ | _⟩ := files <;> rfl
  have mine (files : PublicFiles) : let S := files.kernel; let T := files.schedules; S.bound = T.model.bound ∧ S.guard.bound = T.guard.bound ∧ S.frame = T.model.frame ∧ S.guardFrame = T.guard.frame := by obtain ⟨_, _, _ | _⟩ := files <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have e made : keys.namesAt made = keys.namesTagged (keys.stamped (own keys) made) := by
    obtain ⟨a, b, c, d⟩ := mine (keys.setup keys.base)
    refine Eq.trans ?_ (congrArg (Names.mk _ _ _ _) (funext fun m => congrFun (one (keys.setup m.1) ..).symm m.2))
    simp only [Final.Keys.namesAt, Final.Keys.stampedNames, Names.stamped, Spun.ownNames, a, b, c, d]; rfl
  funext made
  by_cases some : Nonempty pp.Weights
  · refine (show _ = provider (own keys) (rule some) made from dif_pos some).trans (.trans ?_ (show _ = Once.Any.provider (rule some) made from dif_pos some).symm)
    exact congrArg (providerAt (rule some)) (e made).symm
  · exact (dif_neg some).trans (dif_neg some).symm
end Proof
/-- **Under the files' own bytes all steps are those of KL/OnceSchemeKeys**. -/
theorem atOwnBytes (passes : pp.Passes) (inner : Inner) (rule : passes.Rule) : let X := keyed passes (own passes.keys) inner rule; let Y := Once.Any.keyed passes rule
    X.argument = Y.argument ∧ X.linking ≍ Y.linking ∧ X.extractor ≍ Y.extractor := by
  intro X Y; let keys := passes.keys
  have names : (fun i => (keys.setup i).names ((own keys).at i)) = fun i => (keys.setup i).kernel.ownNames := funext fun i => (congrArg _ (Proof.own_at keys i)).trans (keys.setup i).names_own
  have a : (⟨X.argument, X.linking, X.extractor⟩ : Σ A, Linking A × Extractor A) = Proof.stepsFor passes (fun i => (keys.setup i).names ((own keys).at i)) (serving passes (own keys) rule) := by computes
  have b : Proof.stepsFor passes (fun i => (keys.setup i).kernel.ownNames) (Once.Any.serving passes rule) = ⟨Y.argument, Y.linking, Y.extractor⟩ := by computes
  have k {A B : Argument 256 pp.Key pp.Weights pp.Safeguard Request} {L E L' E'} (e : (⟨A, L, E⟩ : Σ A, Linking A × Extractor A) = ⟨B, L', E'⟩) : A = B ∧ L ≍ L' ∧ E ≍ E' := by cases e; exact ⟨rfl, .rfl, .rfl⟩
  exact k ((a.trans (congrArg₂ (Proof.stepsFor passes) names (Proof.sameProvider passes rule))).trans b)
end KL.Picked.Any
