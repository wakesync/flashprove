-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKitsTop.lean: the single theorem for kits whose step 2 hashes programs, tapes and texts by the oracle, with inputs and secrets picked after queries. Inputs, planner, rules and relation are those of KL/KeyedKits.
The limits of KL/KeyedOnceTopKits hold, but for those on when inputs and secrets are fixed. The indexer's check still reads the files' own bytes as in KL/KeyedKits; across kits it asks nothing of the indexes. -/
import KL.PickedKitsWins
import KL.PickedKits
import KL.PickedSetupTop
import KL.FinalOnceSetsSealed
noncomputable section
namespace KL.Picked.Kits
open KL.Klv KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open SeveralKits (Par Planner PublicParameters claims)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
variable [Lifetime] {copies : ℕ}
variable (copies) in
/-- The check of KL/KeyedKits, the form that keys ask of each kit, up to 32 rooms in all, and no index reads a list of places. -/
structure Checked (pp : PublicParameters) : Prop extends pp.Passes copies where
  formed : toAreKits.beside.FormedOnce
  rooms : ∑ kit, ((pp.kit kit).last + 1) ≤ 32
  unlisted : ∀ kit room, ((pp.kit kit).room room).Unlisted
variable {pp : PublicParameters}
/-- The pinned texts of each room. -/
def pinned (are : pp.AreKits) : Texts are.beside := ⟨fun kit room => ((pp.kit kit).pinned room).texts, fun kit room => some ((pp.kit kit).pinned room).statement, fun kit room => ⟨_, _, ((are.each kit).stated room).read⟩⟩
/-- **Any way to write the digests**, with so many queries. -/
abbrev Sealer (asks : ℕ) : Type := ∀ (pp : PublicParameters) (are : pp.AreKits), {step : Det are.beside.Seal // FewAlg step asks Any}
abbrev Digests (pp : PublicParameters) : Type := (∀ are : pp.AreKits, are.beside.Seal) × Bool
variable (copies) in
/-- **Step 2** writes the digests and tests those of all rooms. -/
def digests {asks} (sealer : Sealer asks) (pp : PublicParameters) : Det (Digests pp) :=
  if checked : Checked copies pp then (sealer pp checked.toAreKits).1.bind fun bytes => ((pinned checked.toAreKits).test bytes).bind fun tied => .done (fun _ => bytes, tied) else .done (fun are => are.beside.noBytes, false)
variable (copies) in
/-- **The indexer's check.** -/
structure Takes (pp : PublicParameters) (d : Digests pp) : Prop extends Checked copies pp where
  tied : d.2 = true
  sealed : ∀ kit room, ((toAreKits.beside.sets kit).sealed ((d.1 toAreKits).1 kit) room).FormedOnce
/-- **The simulator of the service**, under these bytes and begun on given answers. It reads no rule. -/
def inner {J : Final.Beside} (standIn : J.StandIn) (bytes : J.Seal) (asked : Trace 256) : (kits bytes).Inner := Beside.firstFrom standIn (Final.Beside.makingUnder bytes) (Final.Beside.stamped bytes) asked
def named (rule : SeveralKits.Rule copies) (pp : PublicParameters) (d : Digests pp) : NamedAfter 256 pp.Key pp.Model pp.Safeguards Request Unit :=
  .ifPasses (Takes copies pp d) fun takes => let bytes := d.1 takes.toAreKits; keyed bytes (rule pp takes.toPasses) pp.key (inner takes.toPasses.standIn bytes)
/-- **The scheme**, for any planner, sealer and rule. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rule : SeveralKits.Rule copies) : HashedScheme 256 claims :=
  NamedAfter.scheme planner.derive (fun pp => (digests copies sealer pp).asExperimentStep.toCommitAndProve) (named rule) Par.requests Par.links Par.turns
variable (copies) in
/-- The check passes at the digests of each hash function. -/
def Admitted {asks} (sealer : Sealer asks) (pp : PublicParameters) : Prop := ∀ hash, Takes copies pp ((digests copies sealer pp).evaluate hash)
/-- That of one setup, with one more term for collisions: up to 17 digests are named. -/
def kitsError (paid q : ℕ) : ℝ≥0∞ := pickedError paid q + collisionError (q + 2 ^ 55)
namespace Proof
omit [Lifetime] in
theorem within {paid q a n} (u : a ≤ paid) (v : n ≤ 2 ^ 54) : broughtError 9 (q + a) (q + n) ≤ kitsError paid q ∧ collisionErrorAt (10 + 9) (q + n + 2 ^ 48) + 1 / 2 ^ 250 ≤ kitsError paid q := by
  have k {f m} (x : f ≤ 62) (y : m ≤ q + 2 ^ 55) : collisionErrorAt f m ≤ 5 * collisionError (q + 2 ^ 55) := by
    generalize q + 2 ^ 55 = b at y ⊢
    rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr
    exact_mod_cast (show max 5 f + 11 ≤ 5 * 16 by omega)
  rw [kitsError, pickedError, add_right_comm _ _ (collisionError _), add_right_comm _ (1 / 2 ^ 250) (collisionError _), add_assoc _ (4 * _), show 4 * collisionError (q + 2 ^ 55) + collisionError (q + 2 ^ 55) = 5 * collisionError (q + 2 ^ 55) by ring]
  exact ⟨by rw [broughtError]; gcongr; exact k le_rfl (by omega), le_trans (add_le_add ((k (by omega) (by omega)).trans le_add_self) le_rfl) le_self_add⟩
theorem tested {asks} (sealer : Sealer asks) (pp) : FewAlg (digests copies sealer pp) (asks + 4416) Any := by
  unfold digests; split; swap; · trivial
  exact FewAlg.bind (sealer pp _).2 (fun _ _ => FewAlg.bind (test_few _ _ (Checked.rooms ‹_›)) (fun _ _ => trivial) (by omega)) le_self_add
theorem digests_eq {asks} {sealer : Sealer asks} (checked : Checked copies pp) (h) : let bytes := (sealer pp checked.toAreKits).1.evaluate h
    (digests copies sealer pp).evaluate h = (fun _ => bytes, decide (∀ kit room, (Final.Once.tie ((pinned checked.toAreKits).picked bytes kit room)).evaluate h = true)) := by
  rw [digests, dif_pos checked, through_evaluate_bind, through_evaluate_bind, test_eq]; rfl
theorem tied {asks} {sealer : Sealer asks} {d hash} (takes : Takes copies pp d) (m : d ∈ ((digests copies sealer pp).asExperimentStep.toCommitAndProve.run hash).support) :
    ∀ kit room, (Final.Once.tie ((pinned takes.toAreKits).picked (d.1 takes.toAreKits) kit room)).evaluate hash = true := by
  rw [RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, PMF.mem_support_pure_iff, digests_eq takes.toChecked] at m
  have e : d.1 takes.toAreKits = _ := congrFun (congrArg Prod.fst m) _
  rw [e]; exact of_decide_eq_true ((congrArg Prod.snd m).symm.trans takes.tied)
section
variable {J : Final.Beside} (bytes : J.Seal) (rule : Beside.Rule J)
omit [Lifetime] in
set_option maxHeartbeats 1600000 in
theorem real (w s) : let budget kit := (J.site kit).budget; let first := Final.Beside.makingUnder bytes
    Mix.Real first.asExperimentStep (((outers bytes).serving (provider bytes rule)).whole budget (Keyed.Kits.drawBehind first J.masters) (Keyed.Kits.outsetBehind first (provider bytes rule) budget (outset bytes rule)) w s)
      fun made => Final.Beside.taggedBesideUnder (Beside.Proof.tables rule w s) (Final.Beside.stamped bytes made) (Final.Beside.secrets s.1 w) := by
  intro budget first
  have k := Keyed.Kits.real_behind (K := kits bytes) (first := first) (provider := provider bytes rule) (budget := budget) (draw := J.masters) (outset := outset bytes rule) w s
  have e made : (provider bytes rule made).whole budget J.masters (outset bytes rule made) w s = _ := (whole_isBeside bytes rule made w s).trans (Final.Beside.Proof.sameTagged _ _ (rule.fit w s))
  rw [funext e] at k; exact k
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem hides {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) (standIn : J.StandIn) (formed : J.FormedOnce) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) {N links turns}
    (within : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (J.last + 1) ≤ Lifetime.turns) :
    (keyed bytes rule key (inner standIn bytes)).Hides (Beside.relation J key) N links turns (2 ^ 56) (2 ^ 64) (Beside.plainError J) 5 := by
  have kits := Beside.fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed
  have fewer := (Nat.le_mul_of_pos_right _ J.last.succ_pos).trans few.2.2
  have one := index_quiet bytes formed (roomOf key) rooms; have once := make_quiet bytes formed kits
  refine .of_linked few.2.1 (Once.Coinless.more (Keyed.Kits.Outers.plain (Y := outers bytes) one.plain one.few ⟨once.few, once.plain⟩) (by norm_num)) (completeness bytes formed rule key _ rooms within few.1 fewer) fun l le => ?_
  let names := (outers bytes).seals.names key
  have hidden := Keyed.Kits.hiddenAt (l := l) (K := Kits.kits bytes) (key := names) (R := Beside.taggedRelation J names) (admits := fun w s kit => (Beside.Proof.staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit)) (tells := fun w s kit => (Beside.Proof.staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Keyed.Kits.starts_behind (first := Final.Beside.makingUnder bytes) (starts bytes rule)) within ⟨few.2.2, by have := Lifetime.most; omega⟩ (fun w s name request v ok =>
      have fits := Final.Rooms.Proof.fitted (Beside.Proof.staff rule w s _) (Beside.untagged J (names name).1).2 (w.1 _, s.1 _) _ (absurd · ok.1) ok.2
      ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (names name).1.2.2.2 fits v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)⟩)
    fun w s => Beside.Proof.firstAt (standIn := standIn) rule w s f room once.few.queryBound (by omega) (real bytes rule w s)
  refine HidesAt.upTo (Keyed.Kits.Outers.hidesAt (Y := outers bytes) (provider := provider bytes rule) (key := key) (R' := Beside.relation J key) (fun _ _ => ⟨rfl, rfl⟩) ⟨one.few, pasted_few bytes formed⟩ once.few (pastes_few bytes formed kits) hidden) fun q u => ?_
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul fewer (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq (by ring)
end
variable (rule : SeveralKits.Rule copies)
theorem fallsAt {asks} (sealer : Sealer asks) (d) : Falls (named rule pp d) pp.relation (8 + 9) 192 (2 ^ 53 + 2 ^ 47) (fun hash => d ∈ ((digests copies sealer pp).asExperimentStep.toCommitAndProve.run hash).support)
    Wins (Picked.Proof.OpensOther Picked.Proof.model) (Picked.Proof.OpensOther Picked.Proof.guard) := .ifPasses fun takes => by
  rw [SeveralKits.Proof.relation_eq takes.toAreKits]
  exact falls (J := takes.toAreKits.beside) _ (pinned takes.toAreKits) _ _ _ takes.oneFrame takes.formed takes.few.1 takes.rooms (fun kit room => ⟨takes.sealed kit room, takes.unlisted kit room⟩) fun _ => tied takes
theorem hidesAt (d) : (named rule pp d).Hides pp.relation pp.par.requests pp.par.links pp.par.turns (2 ^ 56) (2 ^ 64)
    (copies * (9 * Lifetime.turns) / 2 ^ 160 + (Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) 5 := .ifPasses fun takes => by
  have fewer : takes.toAreKits.beside.copies ≤ copies := le_of_eq_of_le (Fin.sum_const (pp.last + 1) (pp.par.links + 1)) takes.few.2
  rw [SeveralKits.Proof.relation_eq takes.toAreKits]
  obtain ⟨a, b, c⟩ := hides (J := takes.toAreKits.beside) (d.1 takes.toAreKits) (rule pp takes.toPasses) pp.key takes.toPasses.standIn takes.formed takes.rooms takes.room (fun _ => ⟨le_rfl, le_rfl⟩) ⟨(takes.each 0).requests.1, takes.turns⟩
  exact ⟨a, b, fun l le => (c l le).imp (Keyed.Picked.HidesAt.within · (by unfold Beside.plainError; gcongr)) (Keyed.Picked.HidesAt.within · (by unfold Beside.plainError; gcongr))⟩
theorem few {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (pp) : (digests copies sealer pp).asExperimentStep.toCommitAndProve.QueryBound (2 ^ 56) :=
  (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((tested sealer pp).mono (fun _ => id) (by omega)).queryBound
end Proof

/-! ## The statements -/

/-- **All four**, where the adversary picks public parameters and sealer from any family, after queries. -/
theorem forAnyInputs {Input : Type} (pp : Input → PublicParameters) {asks} (few : asks ≤ 2 ^ 32) (sealer : Input → Sealer asks) (rule : SeveralKits.Rule copies) :
    let made i := named rule (pp i); let R i := (pp i).relation
    let F : Family 256 (pp · |>.Key) (pp · |>.Model) (pp · |>.Safeguards) fun _ => Request := ⟨(Digests <| pp ·), fun i => (digests copies (sealer i) (pp i)).asExperimentStep.toCommitAndProve, fun i d => (made i d).argument⟩
    let L := F.linked fun i d => (made i d).linking; let E i d := (made i d).extractor; let ε a b := kitsError (asks + 4608) (a + b)
    let core i := upTo (pp i).par.requests; let linked i := renewing (pp i).par.links (pp i).par.requests (pp i).par.turns
    let ζ queries := if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 else 1
    (F.Binding E ε ∧ F.Soundness R E ε ∧ L.Soundness (R · |>.withLinks) (fun i d => (made i d).linking.extractor (E i d)) ε) ∧
    (F.Completeness R core 0 ∧ F.ZeroKnowledge R core (fun i d l => ((made i d).simulator l).toSimulator) ζ) ∧ L.Completeness (R · |>.withLinks) linked 0 ∧ L.ZeroKnowledge (R · |>.withLinks) linked (fun i d l => ((made i d).simulator l).linked) ζ :=
  ⟨sound (broughtGame 9) (openGame Picked.Proof.model) (openGame Picked.Proof.guard) (fun i => .step (.of (Proof.tested (sealer i) (pp i)).queryBound)) (fun i => Proof.fallsAt rule (sealer i))
    (fun _ => (Proof.within (by omega) (by omega)).1) fun _ => (Proof.within (a := 0) (Nat.zero_le _) (by omega)).2,
  NamedAfter.forAnyInputs (fun i => Proof.few few (sealer i) (pp i)) Beside.plainError_le fun _ => Proof.hidesAt rule⟩
/-- **The single theorem for kits, with all picks after queries**, for every planner, short sealer and rule, and any bound on the copies. -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : SeveralKits.Rule copies) : let ε a b := kitsError (asks + 4608) (a + b)
    (scheme planner sealer rule).IsSecure (fun pp d => (named rule pp d).simulator) (fun spec par => Admitted copies sealer (planner.derive spec par)) (fun pp d => (named rule pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 else 1 :=
  have ⟨⟨a, b, c⟩, d⟩ := forAnyInputs (fun i : _ × _ => planner.derive i.1 i.2) few (fun _ => sealer) rule
  ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
    ⟨(congrArg (fun X : NamedAfter .. => PrCoins f X.argument.index {none} = 0) (NamedAfter.ifPasses_pos takes)).mpr (Keyed.Kits.Outers.Proof.givesKeys f), ⟨(⟨0, (takes.each 0).first⟩, 0)⟩, (takes.each 0).requests.1⟩⟩, ⟨a, b, c⟩, d⟩
end KL.Picked.Kits
