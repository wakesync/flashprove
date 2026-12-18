-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootedTop.lean: the single theorem under a pinned root (KL/KeyedRootKeysTop), where step 2 hashes the programs, tapes and texts of kits, root and twins by the oracle, and inputs and secrets are picked after queries.
The limits at the head of KL/KeyedRootKeysTop hold, but for those on when inputs and secrets are fixed. The twins' texts, order, bit, law of the slot, runs and key schedules are fixed ahead, as functions of the public parameters; a try may also read the digests. -/
import KL.PickedRootWins
import KL.PickedRootHides
import KL.PickedSharedTop
noncomputable section
namespace KL.Picked.Root
open KL.Klv KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve CommitAndProve.Preprocessing
open Keyed.OwnRoot (Planner PublicParameters)
open Keyed.AsRun.Kits (Seatings)
open InOrder.OwnCounts (Order)
open Joined.UnderRoot (relation Bit claims whereDealt)
open Joined.UnderRoot.WithKeys (KeyPlans)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
/-- The error of a twin and that of a kit, whose digest comes with the proof. -/
def rootedError (paid q : ℕ) : ℝ≥0∞ := 2 * ((q + paid : ℕ) / 2 ^ 128 + 19 / 2 ^ 123 + 5 * collisionError (q + 2 ^ 55) + 1 / 2 ^ 250 + setupError)
/-- The texts of each kit's twin. -/
abbrev Papers : Type := ∀ pp : PublicParameters, pp.kits.Kit → Main.Sources
variable [Lifetime] {copies : ℕ} {order : Order} {papers : Papers} {pp : PublicParameters}
variable (copies order papers) in
/-- The check of KL/KeyedRootJoinedTop; no index reads a list of places; klo reads each twin from its texts, beside the pinned statement. -/
structure Checked (pp : PublicParameters) : Prop extends Joined.UnderRoot.Passes copies order pp where
  unlisted : ∀ kit room, ((pp.kits.kit kit).room room).Unlisted
  read : ∀ kit, let files := (pp.kits.kit kit).room 0; let root := pp.twins.root (pp.twinOf kit); let own := (pp.kits.kit kit).pinned 0
    (Main.papers (papers pp kit) = .ok (root.papers, true) ∧ Listed.listed (root.on files.schedules false) root.proofs ∧ Bond.hashed false (papers pp kit) files.schedules root) ∧ (Bond.statement (some own.statement) own.tokens files.schedules files.layout).isSome
def pinned (checked : Checked copies order papers pp) : Texts checked.once.tree :=
  ⟨Shared.pinned checked.once.toAreKits, papers pp, fun kit => Option.get _ (checked.read kit).2, fun kit => (checked.read kit).1, fun kit => ⟨_, _, ((checked.once.each kit).stated 0).read, Option.get_mem _⟩⟩
variable (copies) in
/-- **Any way to write the digests**, with so many queries. -/
abbrev Sealer (asks : ℕ) : Type := ∀ (pp : PublicParameters) (passes : pp.Passes copies), {step : Det (Seal passes.tree × Plans passes.tree) // FewAlg step asks Any}
variable (copies) in
abbrev Digests (pp : PublicParameters) : Type := (∀ passes : pp.Passes copies, Seal passes.tree × Plans passes.tree) × Bool
variable (order papers) in
/-- **Step 2** writes the digests and tests those of all rooms and twins. -/
def digests {asks} (sealer : Sealer copies asks) (pp : PublicParameters) : Det (Digests copies pp) :=
  if checked : Checked copies order papers pp then (sealer pp checked.once).1.bind fun bytes =>
    (if alone : bytes.1.Alone then (pinned checked).test bytes.1 bytes.2 alone else .done false).bind fun tied => .done (fun _ => bytes, tied)
  else .done (fun passes => (⟨passes.tree.beside.noBytes, [], [], fun _ => []⟩, fun _ => ([], [])), false)
variable (order papers) in
/-- **The indexer's check.** -/
structure Takes (pp : PublicParameters) (d : Digests copies pp) : Prop extends Checked copies order papers pp where
  tied : d.2 = true
  sealed : ∀ kit room, ((once.tree.beside.sets kit).sealed ((d.1 once).1.kits.1 kit) room).FormedOnce
  apart : (d.1 once).1.Apart ∧ (d.1 once).1.Alone
variable (copies order) (seatings : Seatings) (kept : Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**, as Joined.UnderRoot.WithKeys.Provider, with a try under all bytes. -/
structure Tries where
  runs : Joined.UnderRoot.Runs copies seatings
  keys : KeyPlans copies
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies) (bytes : Seal passes.tree), Try ((relation pp).showing (kept pp)) (own bytes (runs pp passes) (keys pp passes) passes.standIn pp.kits.key).argument
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) key rows safeguards request, (relation pp).holds key rows safeguards request → (relation pp).takes key request → kept pp key rows safeguards request →
    (pp.kits.kit key.1.1).first (order pp.kits key.1.1 key.1.2).1 ∧ (runs pp passes).kits.Deals ((runs pp passes).weights rows) safeguards (order.key key).1 (alone key.2 request)
variable {copies seatings}
variable (papers) in
/-- The check passes at the digests of each hash function. -/
def Admitted {asks} (sealer : Sealer copies asks) (pp : PublicParameters) : Prop := ∀ hash, Takes order papers pp ((digests order papers sealer pp).evaluate hash)
/-- It proves in full under the key tried, and keeps all that it may keep. -/
def keepingAll (runs : Joined.UnderRoot.Runs copies seatings) (keys : KeyPlans copies) : Tries copies order seatings (whereDealt order runs) :=
  ⟨runs, keys, fun pp _ _ => .inFull (fun key rows safeguards request => .pure (whereDealt order runs pp key rows safeguards request)) fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
variable {order kept} (tries : Tries copies order seatings kept)
def keyed (passes : pp.Passes copies) (bytes : Seal passes.tree) : ByKeyAfter 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit :=
  (own bytes (tries.runs pp passes) (tries.keys pp passes) passes.standIn pp.kits.key).inOrder (tries.attempt pp passes bytes) order.key
variable (papers) in
def ifTaken (pp : PublicParameters) (d : Digests copies pp) : ByKeyAfter 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit := .ifPasses (Takes order papers pp d) fun takes => keyed tries takes.once (d.1 takes.once).1
variable (papers) in
/-- **The scheme**, for any planner, texts of twins, sealer, law of the slot, order, bit and provider. The groups are the kits. -/
def scheme (planner : Planner) {asks} (sealer : Sealer copies asks) : HashedByKey 256 (claims kept) :=
  ByKeyAfter.scheme planner.derive (fun pp => (digests order papers sealer pp).asExperimentStep.toCommitAndProve) (·.kits.kitOf) (ifTaken papers tries) (fun pp kit => (pp.kits.kit kit).par.requests) (fun pp kit => (pp.kits.kit kit).par.links) OwnCounts.Par.turns
namespace Proof
omit tries
omit [Lifetime] in
theorem within {paid q a n} (u : a ≤ paid) (v : n ≤ 2 ^ 54) : broughtTwinError 9 (q + a) (q + n) + broughtError 9 (q + a) (q + n + 1) ≤ rootedError paid q ∧ collisionErrorAt (10 + 9) (q + n + 2 ^ 48) + 1 / 2 ^ 250 ≤ rootedError paid q := by
  have k {f m} (x : f ≤ 62) (y : m ≤ q + 2 ^ 55) : collisionErrorAt f m ≤ 5 * collisionError (q + 2 ^ 55) := by
    generalize q + 2 ^ 55 = b at y ⊢
    rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr
    exact_mod_cast (show max 5 f + 11 ≤ 5 * 16 by omega)
  have small : (1 / 2 ^ 119 : ℝ≥0∞) ≤ 19 / 2 ^ 123 := by rw [show (1 / 2 ^ 119 : ℝ≥0∞) = 16 / 2 ^ 123 by rw [eq_comm, ENNReal.div_eq_div_iff] <;> first | norm_num | finiteness]; gcongr; norm_num
  rw [rootedError, two_mul]
  refine ⟨add_le_add ?_ ?_, le_add_right (le_trans (add_le_add ((k (by omega) (by omega)).trans le_add_self) le_rfl) le_self_add)⟩
  · rw [broughtTwinError]; gcongr; exact k (by omega) (by omega)
  · rw [broughtError]; gcongr; exact k le_rfl (by omega)
theorem tested {asks} (sealer : Sealer copies asks) (pp) : FewAlg (digests order papers sealer pp) (asks + (4416 + 6176)) Any := by
  unfold digests; split; swap; · trivial
  rename_i c
  exact FewAlg.bind (sealer pp _).2 (fun _ _ => FewAlg.bind (a := 4416 + 6176) (by split; exacts [test_few _ _ _ _ c.once.rooms, trivial]) (fun _ _ => trivial) (by omega)) le_self_add
theorem digests_eq {asks} {sealer : Sealer copies asks} (checked : Checked copies order papers pp) (h) : let bytes := (sealer pp checked.once).1.evaluate h; let T := pinned checked
    (digests order papers sealer pp).evaluate h = (fun _ => bytes, decide (∃ alone, (∀ kit room, (Final.Once.tie (T.kits.picked bytes.1.kits kit room)).evaluate h = true) ∧ ∀ kit, (T.bonded bytes.1 bytes.2 alone kit).tieOnce.evaluate h = true)) := by
  rw [digests, dif_pos checked, through_evaluate_bind, through_evaluate_bind]; refine Prod.ext rfl ?_
  split <;> rename_i a
  · exact (test_eq ..).trans (decide_eq_decide.2 ⟨fun k => ⟨a, k⟩, fun k => k.2⟩)
  · exact (decide_eq_false fun k => a k.1).symm
theorem tied {asks} {sealer : Sealer copies asks} {d hash} (takes : Takes order papers pp d) (m : d ∈ ((digests order papers sealer pp).asExperimentStep.toCommitAndProve.run hash).support) : let bytes := d.1 takes.once; let T := pinned takes.toChecked
    ∃ alone, (∀ kit room, (Final.Once.tie (T.kits.picked bytes.1.kits kit room)).evaluate hash = true) ∧ ∀ kit, (T.bonded bytes.1 bytes.2 alone kit).tieOnce.evaluate hash = true := by
  rw [RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, PMF.mem_support_pure_iff, digests_eq takes.toChecked] at m
  have e : d.1 takes.once = _ := congrFun (congrArg Prod.fst m) _
  dsimp only; rw [e]; exact of_decide_eq_true ((congrArg Prod.snd m).symm.trans takes.tied)
variable (tries : Tries copies order seatings kept)
attribute [local irreducible] own FallsByKey in
theorem fallsAt {asks} (sealer : Sealer copies asks) (d) : FallsByKey (ifTaken papers tries pp d) ((relation pp).showing (kept pp)) pp.kits.kitOf (8 + 9) 192 (2 ^ 53 + 2 ^ 47) (fun hash => d ∈ ((digests order papers sealer pp).asExperimentStep.toCommitAndProve.run hash).support)
    RootWins OpensOtherRows (Picked.Proof.OpensOther Picked.Proof.guard) RootWins := .ifPasses fun takes => by
  have P := takes.once; let T := P.tree
  have same : (relation pp).holds = (T.relation pp.kits.key).holds := congrArg (·.holds) P.relation_eq
  have masters : T.guards ≤ 16 := by have := Keyed.Tree.Proof.masters (T := T); have : 2 * (T.last + 1) + T.guards ≤ 35 := P.few.1; omega
  exact FallsByKey.inOrder (tries.attempt pp P _) same (fun _ => rfl) (fun _ _ _ _ => same ▸ fun k w of => (Joined.UnderRoot.Proof.claims takes.toPasses ..).mp (k w of))
    (falls (T := T) _ _ (pinned takes.toChecked) _ _ _ pp.kits.key P.oneFrame P.common P.formed.2.1 masters P.rooms takes.apart.2 P.shaped (fun kit room => ⟨takes.sealed kit room, takes.unlisted kit room⟩) fun _ m => (tied takes m).choose_spec)
attribute [local irreducible] own in
theorem hidesAt (d) : (ifTaken papers tries pp d).Hides ((relation pp).showing (kept pp)) pp.kits.kitOf (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns (2 ^ 56) (2 ^ 64)
    (Keyed.Ring.plainError copies + Lifetime.square / 2 ^ 195) 7 := .ifPasses fun takes => by
  have P := takes.once; let run := tries.runs pp P; obtain ⟨quiet, stands⟩ := P.stands.choose_spec
  have fewer : P.tree.ring.copies ≤ copies := P.few.2
  obtain ⟨a, b, c⟩ := hides (T := P.tree) (d.1 P).1 takes.apart.1 P.bare run P.formed (fun _ => rfl) (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (P.each kit).requests.1) P.turns.2 P.hasRoom quiet stands P.rooms (tries.keys pp P) pp.kits.key
  choose asked back using fun kit => (takes.ordered kit).back
  refine ByKeyAfter.Hides.inOrder (R' := run.fitting pp.kits.key) (tries.attempt pp P _) (fun _ => rfl) ⟨a, b, fun l le => Keyed.Picked.HidesAt.within (c l le) (by unfold Keyed.Ring.plainError; gcongr)⟩
    (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right taken => ?_
  have fits := tries.fits pp P key w s r right taken; have back := back _ key.1.2 (taken _ (.head _)).choose_spec.1.1; replace right := right _ ((run.rule 0).of w)
  have plain {key w} (v : pp.kits.relation.holds key w s r) : (Beside.relation P.beside pp.kits.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, List.forall_mem_singleton.2 (run.kits.deals_ofRoom _ s _ _ taken)⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((Joined.UnderRoot.Proof.claims takes.toPasses ..).mpr right), List.forall_mem_singleton.2 (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) (back.2 (fits rfl).1)⟩
theorem givesKeys (passes : pp.Passes copies) (bytes) : (keyed tries passes bytes).argument.GivesKeys :=
  keysPinned (R := rooted (T := passes.tree) bytes) (Y := Kits.outers bytes.kits) (tries.attempt pp passes bytes)
end Proof

/-! ## The statement -/

variable (papers) in
/-- **The single theorem under a pinned root, with all picks after queries**, up to one bit a request; where the asker keeps the counts, and where the provider does. -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer copies asks) : let ε a b := rootedError (asks + 10784) (a + b)
    (scheme papers tries planner sealer).IsSecure (fun pp d => (ifTaken papers tries pp d).simulator) (fun spec par => Admitted order papers sealer (planner.derive spec par)) (fun pp d => (ifTaken papers tries pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 :=
  have ⟨a, b, c⟩ := soundByKey (rootGame 9) (openGame Proof.opening) (openGame Picked.Proof.guard) (rootGame 9) (fun i : _ × _ => .step (.of (Proof.tested sealer (planner.derive i.1 i.2)).queryBound)) (fun _ => Proof.fallsAt tries sealer)
    fun _ => have k := (Proof.within (paid := asks + 10784) (by omega) (by omega)).1; have k' := (Proof.within (paid := asks + 10784) (a := 0) (Nat.zero_le _) (by omega)).2; ⟨⟨k, k', k'⟩, k⟩
  ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f; have once := takes.once
    ⟨(congrArg (fun X : ByKeyAfter .. => PrCoins f X.argument.index {none} = 0) (ByKeyAfter.ifPasses_pos takes)).mpr (Proof.givesKeys tries once _ f),
      ⟨⟨(⟨0, (once.each 0).first⟩, 0)⟩, fun kit => ⟨(⟨kit, (once.each kit).first⟩, 0), rfl⟩⟩, once.turns.1, fun kit => (once.each kit).requests.1⟩⟩, ⟨a, b, c⟩,
  ByKeyAfter.servesAndHides (fun pp => (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound)
    (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Ring.plainError_le le_rfl)) fun _ _ => Proof.hidesAt tries⟩
end KL.Picked.Root
