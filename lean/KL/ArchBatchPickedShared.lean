-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedShared.lean: batches for kits that share a commitment, in the definition of KL/ArchBatchPicked. Step 2 hashes programs, tapes and texts by the oracle, and inputs and secrets are picked after queries. The errors are those of KL/ArchPickedMore.
Limits. Those of KL/ArchBatchSharedTop and KL/PickedSharedTop, but that inputs and secrets are fixed ahead and that a proof holds one request. Order, bit, law of the places, rules and key schedules are functions of the public parameters; a try may also read the digests. -/
import KL.ArchBatchPickedBeside
import KL.ArchBatchPickedFrom
import KL.ArchBatchShared
import KL.PickedSharedTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches.Picked.Shared
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open KL.Keyed.InBatches (Asked)
open Keyed.OwnCounts (PublicParameters Planner)
open Keyed.InOrder.OwnCounts (Order)
open Keyed.InBatches.Joined (Bit hasRoom tried FirstFits ownTables fitting)
open KL.Picked (FallsByKey broughtGame openGame)
open KL.Picked.Shared (Sealer Digests digests Admitted)
open KL.Picked.Kits (kitsError)
open Arch.Shared (Room room)
open InBatches.Shared (Placings onBatches)
variable [Lifetime] {copies : ℕ} {order : Order} {pp : PublicParameters}
/-- The steps without tries. -/
def own (passes : pp.Passes copies) (bytes : passes.beside.Seal) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) (keys : KeyPlan (Keyed.Beside.tagged passes.beside).Turn) : BatchedAfter 256 pp.Place pp.Model pp.Safeguards Asked Unit pp.Kit :=
  KL.Picked.SharedBatches.own (J := passes.beside) bytes rules keys id passes.standIn
variable (copies order) in
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**, as Joined.WithKeys.Provider, with a try under all bytes. -/
structure Tries (kept : Bit) where
  count : ℕ
  rules : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Fin (count + 1) → Keyed.Beside.Rule passes.beside
  keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), KeyPlan (Keyed.Beside.tagged passes.beside).Turn
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies) (bytes : passes.beside.Seal), (own passes bytes (rules pp passes) (keys pp passes)).batching.Try ((Keyed.InBatches.Joined.relation pp).inBatches (hasRoom pp) (kept pp))
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) place w s (batch : BatchOf Asked), (∀ m ∈ batch.marked, (Keyed.InBatches.Joined.relation pp).holds place w s m.1) → hasRoom pp place batch.requests → kept pp place w s batch.requests →
    FirstFits passes (rules pp passes) (tried order place) w s batch.requests
variable (order) in
/-- Such providers exist, for all rules and key schedules. -/
def keeping {count} (rules : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Fin (count + 1) → Keyed.Beside.Rule passes.beside) (keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), KeyPlan (Keyed.Beside.tagged passes.beside).Turn) :
    Tries copies order (ownTables order rules) := ⟨count, rules, keys, fun pp _ _ => .byBit (ownTables order rules pp) fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
section
variable (passes : pp.Passes copies) (bytes : passes.beside.Seal) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) (keys : KeyPlan (Keyed.Beside.tagged passes.beside).Turn)
/-- One pair of keys for each room. -/
def ownRoomKeys : RoomKeys (own passes bytes rules keys).argument room where
  Prover _ := Paths.Indexed Tag
  Verifier ρ := Arch.OwnSeal (KL.Picked.Kits.outers bytes) ρ.1
  made keys ρ := let home := (Arch.Shared.home passes ρ).1; ((keys.2 home).1.2, (keys.2 home).2.1.2, (keys.1.1.2 ρ.1).1, (keys.1.2.2 ρ.1).1)
  prover place index := ((place, 0), index)
  verifier place mine := ⟨((place, 0), mine.1), mine.2⟩
theorem ownFaithful : (ownRoomKeys passes bytes rules keys).Faithful := by
  let J := passes.beside; let Y := KL.Picked.Kits.outers (J := J) bytes; let I := KL.Picked.Kits.index (J := J) bytes (KL.Picked.Kits.roomOf (Keyed.InBatches.Kits.zero id))
  refine Arch.Proof.faithful_of fun f => ⟨_, Keyed.InBatches.Kits.Steps.after_run (Y := Y) f, fun place => ?_⟩
  have same h : I.evaluate h (Arch.Shared.home passes (room place)).1 = I.evaluate h place := by unfold I KL.Picked.Kits.index; erw [evaluate_bind]; rfl
  have e := congrArg Prod.fst (Keyed.Once.Proof.both_eq I Y.make (endRule.on f))
  exact congrArg (fun made : Paths.Indexed Tag => (((place, 0), made), (⟨((place, 0), made.tag, made.sealed), _⟩ : Keyed.Kits.Outers.Own.VerifierKey Y))) ((congrFun e _).trans ((same _).trans (congrFun e place).symm))
end
variable {kept : Bit} (tries : Tries copies order kept)
def below (passes : pp.Passes copies) (bytes : passes.beside.Seal) : BatchedAfter 256 pp.Place pp.Model pp.Safeguards Asked Bool pp.Kit :=
  (own passes bytes (tries.rules pp passes) (tries.keys pp passes)).inOrder (tries.attempt pp passes bytes) (tried order)
def roomKeys (passes : pp.Passes copies) (bytes : passes.beside.Seal) : RoomKeys (below tries passes bytes).argument room :=
  RoomKeys.triedInBatches (X := (own passes bytes _ _).at' []) (tries.attempt pp passes bytes) (tried order) (ownRoomKeys passes bytes _ _)
variable (placings : Placings copies)
def keyed (passes : pp.Passes copies) (bytes : passes.beside.Seal) : BatchedAfter 256 (Room pp) pp.Model pp.Safeguards Request (List (pp.Place × Bool)) pp.Kit :=
  (below tries passes bytes).moved ((placings pp passes).seats fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (roomKeys tries passes bytes)
def named (pp : PublicParameters) (d : Digests pp) : BatchedAfter 256 (Room pp) pp.Model pp.Safeguards Request (List (pp.Place × Bool)) pp.Kit :=
  .ifPasses (KL.Picked.Shared.Takes copies order pp d) fun takes => keyed tries placings takes.once (d.1 takes.once.toAreKits)
/-- **The scheme**, for any planner, sealer, law of the places, order, bit and provider. The groups are the kits. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) : CommitAndProve.Architecture.HashedBatches 256 (onBatches placings kept) :=
  CommitAndProve.Architecture.FromKeyed.hashedInBatches _ planner.derive (fun pp => (digests copies order sealer pp).asExperimentStep.toCommitAndProve) (fun _ ρ => ρ.1) (named tries placings)
    (fun pp kit => (pp.kit kit).par.requests) (fun pp kit => (pp.kit kit).par.links) (·.par.turns)
namespace Proof
open KL.Picked (Wins) open KL.Picked.Proof (OpensOther model guard) open Keyed.InBatches.Joined (claims)
omit placings
attribute [local irreducible] KL.Picked.SharedBatches.own FallsByKey ByKeyAfter.Hides Batching.Apart in
theorem stands {asks'} (sealer : Sealer asks') {d} (takes : KL.Picked.Shared.Takes copies order pp d) : let X := below tries takes.once (d.1 takes.once.toAreKits); let B := (Keyed.InBatches.Joined.relation pp).inBatches (hasRoom pp) (kept pp)
    FallsByKey X.named B (·.1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) (fun hash => d ∈ ((digests copies order sealer pp).asExperimentStep.toCommitAndProve.run hash).support) Wins (OpensOther model) (OpensOther guard) Wins ∧
    X.named.Hides B (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns (2 ^ 56) (2 ^ 64)
      (copies * (9 * Lifetime.turns) / 2 ^ 160 + (Keyed.Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + Lifetime.square / 2 ^ 195) 5 ∧ X.Apart Asked.Same (2 ^ 51) := by
  have once := takes.once; let J := once.beside; let bytes := d.1 once.toAreKits; let rules := tries.rules pp once; let keys := tries.keys pp once; have passes := takes.toPasses; have formed := once.formed.2.1
  let R := (Keyed.InBatches.Joined.relation pp).inBatches (hasRoom pp) fun _ _ _ _ => ()
  let bit place w s (batch : BatchOf Asked) := kept pp place w s batch.requests
  refine ⟨BatchedAfter.inOrder_falls (X := own once bytes rules keys) (R := R) (R' := R) (kept := bit) rfl (fun _ => rfl) (fun _ _ _ _ v m y => (claims passes ..).1 (v m y)) (BatchedAfter.falls_inBatches ?_), ?_,
    BatchedAfter.inOrder_apart (X := own once bytes rules keys) (R := R) (kept := bit) (KL.Picked.SharedBatches.apart (J := J) bytes keys once.standIn formed)⟩
  · exact KL.Picked.SharedBatches.falls (J := J) bytes keys once.standIn formed once.rooms (KL.Picked.Shared.pinned once.toAreKits) once.oneFrame once.common once.few.1 (fun kit room => ⟨takes.sealed kit room, takes.unlisted kit room⟩) (fun _ => KL.Picked.Shared.Proof.tied takes)
      fun place _ _ _ v => let are := (once.each place.1).toAreRooms; ⟨⟨are, v.1⟩, fun b y => ⟨are, v.2 b y⟩⟩
  have fewer : J.copies ≤ copies := once.few.2
  have plain {place w s} {batch : BatchOf Asked} (v : R.holds place w s batch) : Keyed.InBatches.Right (Keyed.Beside.Valid J place) (Keyed.Beside.IsVerdict J place) w s batch := fun m y => ⟨(v m y).1.2, fun bits z => ((v m y).2 bits z).2⟩
  have k := KL.Picked.SharedBatches.hides (J := J) bytes keys once.standIn formed (Keyed.InBatches.Joined.asks once rules) (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (once.each kit).requests.1) once.turns.2 once.rooms once.room
  unfold ByKeyAfter.Hides at k; obtain ⟨a, b, c⟩ := k
  choose asked back using fun kit => (passes.ordered kit).back
  refine BatchedAfter.inOrder_hides (X := own once bytes rules keys) (R := R) (R' := fitting once rules) (kept := bit) (KL.Picked.SharedBatches.steady (J := J) _ _ _ _ _) (fun _ => rfl) ?_
    (fun place => (⟨place.1, (asked _ place.2).1⟩, (asked _ place.2).2)) (fun _ => rfl) fun place w s batch right room => ?_
  · unfold ByKeyAfter.Hides; exact ⟨a, b, fun l le => Keyed.Picked.HidesAt.within (c l le) (by unfold Keyed.Beside.plainError; gcongr)⟩
  have first := tries.fits pp once place w s batch right room; have back := back _ place.2 room.1
  revert first; dsimp only [bit]; cases kept pp place w s batch.requests <;> intro first
  · exact ⟨⟨⟨Keyed.InBatches.Beside.fits_ofRoom rules w s room, plain right⟩, trivial⟩, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.Place), a.2)) back.1⟩
  · exact ⟨⟨⟨fun i => (congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mpr ((first rfl).2 i), plain fun m y => (claims passes ..).2 (right m y)⟩, trivial⟩, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.Place), a.2)) (back.2 (first rfl).1)⟩
theorem blind (passes : pp.Passes copies) (bytes) : (below tries passes bytes).Blind := fun l => BatchedByKey.inOrder_blind (X := (own passes bytes _ _).at' l) (KL.Picked.SharedBatches.blind (J := passes.beside) _ _ _ _ _ l)
theorem givesKeys (passes : pp.Passes copies) (bytes) : (below tries passes bytes).argument.GivesKeys := BatchedByKey.inOrder_givesKeys (X := (own passes bytes _ _).at' []) (KL.Picked.SharedBatches.givesKeys (J := passes.beside) _ _ _ _ passes.standIn)
theorem faithful (passes : pp.Passes copies) (bytes) : (roomKeys tries passes bytes).Faithful := RoomKeys.Faithful.triedInBatches (X := (own passes bytes _ _).at' []) (ownFaithful passes bytes _ _)
variable (placings : Placings copies)
attribute [local irreducible] below FallsByKey ByKeyAfter.Hides Batching.Apart in
theorem each {asks'} (sealer : Sealer asks') (pp d) : let X := named tries placings pp d; let B := CommitAndProve.Architecture.FromKeyed.below (onBatches placings kept) pp
    FallsByKey X.named B (·.1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) (fun hash => d ∈ ((digests copies order sealer pp).asExperimentStep.toCommitAndProve.run hash).support) Wins (OpensOther model) (OpensOther guard) Wins ∧
    X.named.Hides B (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns (2 ^ 56) (2 ^ 64)
      (copies * (9 * Lifetime.turns) / 2 ^ 160 + (Keyed.Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + Lifetime.square / 2 ^ 195) 5 ∧ X.Blind ∧ X.Apart (content · = content ·) (2 ^ 51) := by
  intro X B
  refine BatchedAfter.ifPasses_cases (fun X => FallsByKey X.named B _ _ _ _ _ _ _ _ _ ∧ X.named.Hides B _ _ _ _ _ _ _ _ ∧ X.Blind ∧ X.Apart _ _) (fun takes => ?_) ⟨BatchedAfter.refusing_falls, BatchedAfter.refusing_hides, BatchedAfter.refusing_blind, BatchedAfter.refusing_apart⟩
  obtain ⟨a, b, c⟩ := stands tries sealer takes
  have k := movedAfter (R := Keyed.InBatches.Joined.relation pp) (R' := Arch.Shared.relation pp) (placing := placings pp takes.once) (allows := fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (group := fun ρ => ρ.1) (Admits := fun place => (pp.kit place.1).Admitted place.2)
    (faithful tries takes.once _) (fun _ _ _ _ => Arch.Proof.holds_iff) ⟨a, b, blind tries _ _, c⟩
  simp only [B, CommitAndProve.Architecture.FromKeyed.below, onBatches, dif_pos takes.once, exists_prop_of_true takes.once]; exact k
theorem hasKeys {d} (takes : KL.Picked.Shared.Takes copies order pp d) : (named tries placings pp d).argument.GivesKeys := by
  rw [named, BatchedAfter.ifPasses_pos takes]; exact (Moves.givesKeys _).2 (givesKeys tries takes.once _)
omit [Lifetime] tries placings in
theorem forged {asks} (few : asks ≤ 2 ^ 32) (q) : collisionErrorAt (10 + 9) (q + (asks + 4416 + (2 ^ 53 + 2 ^ 47)) + 2 ^ 51) + 1 / 2 ^ 250 ≤ kitsError (asks + 4608) q := by
  have e : q + (asks + 4416 + (2 ^ 53 + 2 ^ 47)) + 2 ^ 51 = q + (asks + 4416 + (2 ^ 53 + 2 ^ 47) + 7 * 2 ^ 48) + 2 ^ 48 := by omega
  rw [e]; exact (KL.Picked.Kits.Proof.within (a := 0) (Nat.zero_le _) (by omega)).2
end Proof
attribute [local irreducible] FallsByKey ByKeyAfter.Hides Batching.Apart named in
/-- **Batches for kits that share a commitment, with all picks after queries**, up to one bit a batch. -/
theorem isSecure (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) : let ε a b := kitsError (asks + 4608) (a + b)
    (scheme tries placings planner sealer).IsSecure (fun spec par => Admitted copies order sealer (planner.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 :=
  CommitAndProve.Architecture.FromKeyed.hashedInBatches_isSecure (β := kitsError (asks + 4608)) (ε := kitsError (asks + 4608)) (broughtGame 9) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (broughtGame 9)
    (fun pp => .step (.of (KL.Picked.Shared.Proof.tested sealer pp).queryBound)) (by omega)
    (fun q => have k := (KL.Picked.Kits.Proof.within (paid := asks + 4608) (by omega) (by omega)).1; have k' := (KL.Picked.Kits.Proof.within (paid := asks + 4608) (a := 0) (Nat.zero_le _) (by omega)).2; ⟨⟨k, k', k'⟩, k, Proof.forged few q⟩)
    (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Beside.plainError_le le_rfl)) (Proof.each tries placings sealer)
    fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f; have once := takes.once
      ⟨Proof.hasKeys tries placings takes, ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun kit => ⟨⟨kit, (0 : Fin _)⟩, rfl⟩⟩, once.turns.1, fun kit => (once.each kit).requests.1⟩⟩
/-- **There are providers** that keep each try that has tables, for each key schedule. Rules for the places: notEmpty_forKits; sealers: Picked.Shared.someSealer. -/
theorem notEmpty (keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), KeyPlan (Keyed.Beside.tagged passes.beside).Turn) : ∃ kept, Nonempty (Tries copies order kept) :=
  let ⟨rule⟩ := Keyed.OwnCounts.Proof.rulesExist (copies := copies); ⟨_, ⟨keeping order (count := 0) (fun pp passes _ => rule pp passes) keys⟩⟩
end KL.Arch.InBatches.Picked.Shared
