-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSharedTop.lean: the single theorem for keys that share a commitment (KL/KeyedGRunKitsKeysJoined), where step 2 hashes programs, tapes and texts by the oracle, and inputs and secrets are picked after queries.
The limits at the head of KL/KeyedGRunKitsKeysJoined hold, but for those on when inputs and secrets are fixed. Order, bit, law of the slot, runs and key schedules are fixed ahead, as functions of the public parameters; a try may also read the digests. -/
import KL.PickedShared
import KL.PickedKitsMet
noncomputable section
namespace KL.Picked.Shared
open KL.Klv KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve CommitAndProve.Preprocessing
open Keyed.OwnCounts (Par Planner PublicParameters)
open Keyed.AsRun.Kits (Seatings relation)
open Keyed.AsRun.Kits.WithKeys (KeyPlans)
open InOrder.OwnCounts (Order Bit)
open Joined.AsRun (claims whereDealt)
open Picked.Kits (kitsError)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
variable [Lifetime] {copies : ℕ} {order : Order} {pp : PublicParameters}
variable (copies order) in
/-- The check of KL/KeyedInOrderCounts, and no index reads a list of places. -/
structure Checked (pp : PublicParameters) : Prop extends InOrder.OwnCounts.Passes copies order pp where
  unlisted : ∀ kit room, ((pp.kit kit).room room).Unlisted
/-- The pinned texts of each room. -/
def pinned (are : pp.AreKits) : Kits.Texts are.beside := ⟨fun kit room => ((pp.kit kit).pinned room).texts, fun kit room => some ((pp.kit kit).pinned room).statement, fun kit room => ⟨_, _, ((are.each kit).stated room).read⟩⟩
/-- **Any way to write the digests**, with so many queries. -/
abbrev Sealer (asks : ℕ) : Type := ∀ (pp : PublicParameters) (are : pp.AreKits), {step : Det are.beside.Seal // FewAlg step asks Any}
abbrev Digests (pp : PublicParameters) : Type := (∀ are : pp.AreKits, are.beside.Seal) × Bool
variable (copies order) in
/-- **Step 2** writes the digests and tests those of all rooms. -/
def digests {asks} (sealer : Sealer asks) (pp : PublicParameters) : Det (Digests pp) :=
  if checked : Checked copies order pp then let are := checked.once.toAreKits; (sealer pp are).1.bind fun bytes => ((pinned are).test bytes).bind fun tied => .done (fun _ => bytes, tied) else .done (fun are => are.beside.noBytes, false)
variable (copies order) in
/-- **The indexer's check.** -/
structure Takes (pp : PublicParameters) (d : Digests pp) : Prop extends Checked copies order pp where
  tied : d.2 = true
  sealed : ∀ kit room, ((once.toAreKits.beside.sets kit).sealed ((d.1 once.toAreKits).1 kit) room).FormedOnce
variable (copies order) (seatings : Seatings) (kept : Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**, as Joined.WithKeys.Provider, with a try under all bytes. -/
structure Tries where
  runs : Keyed.AsRun.Kits.Runs copies seatings
  keys : KeyPlans copies
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies) (bytes : passes.beside.Seal), Try ((relation pp).showing (kept pp)) (own bytes (runs pp passes) (keys pp passes) pp.key passes.standIn).argument
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) key weights safeguards request, (relation pp).holds key weights safeguards request → (relation pp).takes key request → kept pp key weights safeguards request →
    (pp.kit key.1.1).first (order pp key.1.1 key.1.2).1 ∧ (runs pp passes).Deals weights safeguards (order.key key).1 (alone key.2 request)
/-- The check passes at the digests of each hash function. -/
def Admitted {asks} (sealer : Sealer asks) (pp : PublicParameters) : Prop := ∀ hash, Takes copies order pp ((digests copies order sealer pp).evaluate hash)
variable {copies seatings}
/-- It proves in full under the key tried, and keeps all that it may keep. -/
def keepingAll (runs : Keyed.AsRun.Kits.Runs copies seatings) (keys : KeyPlans copies) : Tries copies order seatings (whereDealt order runs) :=
  ⟨runs, keys, fun pp _ _ => .inFull (fun key weights safeguards request => .pure (whereDealt order runs pp key weights safeguards request)) fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
variable {order kept} (tries : Tries copies order seatings kept)
def keyed (passes : pp.Passes copies) (bytes : passes.beside.Seal) : ByKeyAfter 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit :=
  (own bytes (tries.runs pp passes) (tries.keys pp passes) pp.key passes.standIn).inOrder (tries.attempt pp passes bytes) order.key
def named (pp : PublicParameters) (d : Digests pp) : ByKeyAfter 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := .ifPasses (Takes copies order pp d) fun takes => keyed tries takes.once (d.1 takes.once.toAreKits)
/-- **The scheme**, for any planner, sealer, law of the slot, order, bit and provider. The groups are the kits. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) : HashedByKey 256 (claims kept) :=
  ByKeyAfter.scheme planner.derive (fun pp => (digests copies order sealer pp).asExperimentStep.toCommitAndProve) PublicParameters.kitOf (named tries) (fun pp kit => (pp.kit kit).par.requests) (fun pp kit => (pp.kit kit).par.links) Par.turns
namespace Proof
omit tries
theorem tested {asks} (sealer : Sealer asks) (pp) : FewAlg (digests copies order sealer pp) (asks + 4416) Any := by
  unfold digests; split; swap; · trivial
  exact FewAlg.bind (sealer pp _).2 (fun _ _ => FewAlg.bind (Kits.test_few _ _ (Checked.toPasses ‹_›).once.rooms) (fun _ _ => trivial) (by omega)) le_self_add
theorem digests_eq {asks} {sealer : Sealer asks} (checked : Checked copies order pp) (h) : let are := checked.once.toAreKits; let bytes := (sealer pp are).1.evaluate h
    (digests copies order sealer pp).evaluate h = (fun _ => bytes, decide (∀ kit room, (Final.Once.tie ((pinned are).picked bytes kit room)).evaluate h = true)) := by
  rw [digests, dif_pos checked]; dsimp only; rw [through_evaluate_bind, through_evaluate_bind, Kits.test_eq]; rfl
theorem tied {asks} {sealer : Sealer asks} {d hash} (takes : Takes copies order pp d) (m : d ∈ ((digests copies order sealer pp).asExperimentStep.toCommitAndProve.run hash).support) :
    ∀ kit room, (Final.Once.tie ((pinned takes.once.toAreKits).picked (d.1 takes.once.toAreKits) kit room)).evaluate hash = true := by
  rw [RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, PMF.mem_support_pure_iff, digests_eq takes.toChecked] at m
  have e : d.1 takes.once.toAreKits = _ := congrFun (congrArg Prod.fst m) _
  rw [e]; exact of_decide_eq_true ((congrArg Prod.snd m).symm.trans takes.tied)
variable (tries : Tries copies order seatings kept)
attribute [local irreducible] own FallsByKey in
theorem fallsAt {asks} (sealer : Sealer asks) (d) : FallsByKey (named tries pp d) ((relation pp).showing (kept pp)) pp.kitOf (8 + 9) 192 (2 ^ 53 + 2 ^ 47) (fun hash => d ∈ ((digests copies order sealer pp).asExperimentStep.toCommitAndProve.run hash).support)
    Wins (Picked.Proof.OpensOther Picked.Proof.model) (Picked.Proof.OpensOther Picked.Proof.guard) Wins := .ifPasses fun takes => by
  have once := takes.once; let J := once.toAreKits.beside
  have same : (relation pp).holds = (Beside.relation J pp.key).holds := congrArg (·.holds) (Keyed.AsRun.Kits.Proof.relation_eq once.toAreKits)
  exact FallsByKey.inOrder (tries.attempt pp once _) same (fun _ => rfl) (fun _ _ _ _ => same ▸ (takes.toPasses.claims ..).mp)
    (falls (J := J) _ _ _ pp.key _ once.formed.2.1 (pinned once.toAreKits) once.oneFrame once.common once.few.1 once.rooms (fun kit room => ⟨takes.sealed kit room, takes.unlisted kit room⟩) fun _ => tied takes)
attribute [local irreducible] own in
theorem hidesAt (d) : (named tries pp d).Hides ((relation pp).showing (kept pp)) pp.kitOf (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns (2 ^ 56) (2 ^ 64)
    (copies * (9 * Lifetime.turns) / 2 ^ 160 + (Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + Lifetime.square / 2 ^ 195) 5 := .ifPasses fun takes => by
  have once := takes.once; let run := tries.runs pp once
  have fewer : once.beside.copies ≤ copies := once.few.2
  obtain ⟨a, b, c⟩ := hides (J := once.beside) (d.1 once.toAreKits) run (tries.keys pp once) pp.key once.standIn once.formed.2.1 (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (once.each kit).requests.1) once.turns.2 once.rooms once.room
  choose asked back using fun kit => (takes.ordered kit).back
  refine ByKeyAfter.Hides.inOrder (R' := run.fitting pp.key) (tries.attempt pp once _) (fun _ => rfl) ⟨a, b, fun l le => Keyed.Picked.HidesAt.within (c l le) (by unfold Beside.plainError; gcongr)⟩
    (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right taken => ?_
  have plain {key} (v : pp.relation.holds key w s r) : (Beside.relation once.beside pp.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  have back := back _ key.1.2 (taken _ (.head _)).choose_spec.1.1; have fits := tries.fits pp once key w s r right taken
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, List.forall_mem_singleton.2 (run.deals_ofRoom w s _ _ taken)⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((takes.toPasses.claims ..).mpr right), List.forall_mem_singleton.2 (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) (back.2 (fits rfl).1)⟩
theorem givesKeys (passes : pp.Passes copies) (bytes) : (keyed tries passes bytes).argument.GivesKeys :=
  keysOwn (Y := Kits.outers (J := passes.beside) bytes) (tries.attempt pp passes bytes)
end Proof

/-! ## The statements -/

/-- **The single theorem for keys that share a commitment, with all picks after queries**, up to one bit a request; where the asker keeps the counts, and where the provider does. -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) : let ε a b := kitsError (asks + 4608) (a + b)
    (scheme tries planner sealer).IsSecure (fun pp d => (named tries pp d).simulator) (fun spec par => Admitted copies order sealer (planner.derive spec par)) (fun pp d => (named tries pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 :=
  have ⟨a, b, c⟩ := soundByKey (broughtGame 9) (openGame Picked.Proof.model) (openGame Picked.Proof.guard) (broughtGame 9) (fun i : _ × _ => .step (.of (Proof.tested sealer (planner.derive i.1 i.2)).queryBound)) (fun _ => Proof.fallsAt tries sealer)
    fun _ => have k := (Kits.Proof.within (paid := asks + 4608) (by omega) (by omega)).1; have k' := (Kits.Proof.within (paid := asks + 4608) (a := 0) (Nat.zero_le _) (by omega)).2; ⟨⟨k, k', k'⟩, k⟩
  ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f; have once := takes.once
    ⟨(congrArg (fun X : ByKeyAfter .. => PrCoins f X.argument.index {none} = 0) (ByKeyAfter.ifPasses_pos takes)).mpr (Proof.givesKeys tries once _ f),
      ⟨⟨(⟨0, (once.each 0).first⟩, 0)⟩, fun kit => ⟨(⟨kit, (once.each kit).first⟩, 0), rfl⟩⟩, once.turns.1, fun kit => (once.each kit).requests.1⟩⟩, ⟨a, b, c⟩,
  ByKeyAfter.servesAndHides (fun pp => (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound)
    (le_of_eq_of_le (add_right_comm ..) (add_le_add Beside.plainError_le le_rfl)) fun _ _ => Proof.hidesAt tries⟩
omit tries in
/-- As Kits.OneText. -/
def OneText (pp : PublicParameters) : Prop := ∀ kit, let first kit := (pp.kit kit).room 0; let statement kit := some ((pp.kit kit).pinned 0).statement; let other := pp.keeper (pp.guardOf kit)
  Rooms.OneText (pp.kit kit) ∧ (first kit).modelPart (statement kit) = (first 0).modelPart (statement 0) ∧ (first kit).part (statement kit) = (first other).part (statement other)
omit tries in
/-- **Some sealer serves all such kits that pass**, at each hash function, and under BLAKE2b it writes the files' own bytes. -/
theorem someSealer : ∃ sealer : Sealer 10912, ∀ pp, Checked copies order pp → OneText pp → Admitted copies order sealer pp ∧ (digests copies order sealer pp).evaluate blake2b = (fun are => are.beside.own, true) := by
  have some {pp} (c : Checked copies order pp ∧ OneText pp) := let once := c.1.once; let T := pinned once.toAreKits
    Kits.sealing (J := once.toAreKits.beside) (fun kit => ⟨T.texts kit, T.statement kit, T.read kit, (c.2 kit).1⟩) once.oneFrame (c.2 · |>.2.1) once.kept (c.2 · |>.2.2) once.formed.2.1 once.rooms c.1.unlisted
  let sealer : Sealer 10912 := fun pp are => if c : Checked copies order pp ∧ OneText pp then (some c).choose else ⟨.done are.beside.noBytes, trivial⟩
  refine ⟨sealer, fun pp c one => ?_⟩
  have e : sealer pp c.once.toAreKits = _ := dif_pos ⟨c, one⟩
  obtain ⟨own, all⟩ := (some ⟨c, one⟩).choose_spec; rw [← e] at own all
  refine ⟨fun h => ?_, ?_⟩ <;> rw [Proof.digests_eq c]
  exacts [⟨c, decide_eq_true (all h).1, (all h).2⟩, Prod.ext (funext fun _ => own) (decide_eq_true (all _).1)]
section
omit tries
variable {J : Final.Beside} {seating : Seating (Beside.kits J).Place} (run : Beside.Run J seating) (keys : KeyPlan (Beside.tagged J).Turn) {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ)
omit [Lifetime] in
open Kits.Proof in
def Proof.stepsBy (x : ∀ kit room, Names ((J.sets kit).setup room).kernel.Mode) : Σ A : Argument 256 Key J.Weights (Keyed.Beside.Safeguards J) Request, LinkingByKey A (Fin (J.last + 1)) × Extractor A :=
  let Y := outersBy x; let I := indexBy x (Kits.roomOf key); let p i := providerBy x (run.rules i); let company w s m := run.dealer.batch w s (Beside.untagged J m)
  let P made := Keyed.Kits.Provider.dealing (K := kitsBy x) (p · made) (seating.on (Beside.untagged J)) company; let T := Keyed.Kits.Steps.fromKeys (K := kitsBy x) Y.make p keys (seating.on (Beside.untagged J)) company
  let E := Keyed.Kits.Outers.Own.extractor Y P key I (Sets.extractor J.sets) (Beside.someSafeguards J); ⟨T.own Y P key I, T.ownByKit Y P key I, E.model, E.safeguards⟩
/-- **Under the files' own bytes all steps under a key are those of KL/KeyedGRunKitsKeysJoined**, whose verifier is the programs'. -/
theorem atOwnBytes (standIn : J.StandIn) (S) : let X := own J.own run keys key standIn
    let Y := (run.steps keys).ownNamed (Beside.outers J) run.provider key (Beside.index J (Beside.roomOf key)) (Sets.extractor J.sets) (Beside.someSafeguards J) S
    (⟨X.argument, X.linking, X.extractor⟩ : Σ A, LinkingByKey A _ × Extractor A) = ⟨Y.argument, Y.linking, Y.extractor⟩ :=
  .trans (by computes) ((congrArg (Proof.stepsBy run keys key) Kits.Proof.names_own).trans (by computes))
end
end KL.Picked.Shared
