-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedRootTop.lean: batches under a pinned root, where step 2 hashes by the oracle and inputs, model and constraints are picked after queries, in the definition of KL/ArchBatchPicked. The errors are those of KL/PickedRootedTop.
Limits. Those at the heads of KL/ArchBatchSharedTop and PickedRootedTop, but for those on when inputs and secrets are fixed. The twins' texts, order, bit, law of the places, rules and key schedules are fixed ahead, as functions of the public parameters; a try may also read the digests. -/
import KL.ArchBatchPickedFrom
import KL.ArchBatchPickedRootTree
import KL.ArchBatchPickedSetup
import KL.ArchBatchSharedTop
import KL.ArchPickedMore
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches.Picked.Rooted
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open KL.Keyed.InBatches (Asked)
open Keyed.OwnRoot (PublicParameters Planner)
open Keyed.InOrder.OwnCounts (Order)
open Keyed.InBatches.UnderRoot (Bit FirstFits Keys ownTables fitting)
open Keyed.InBatches.Joined (hasRoom tried)
open Keyed.InBatches.OnTree (Rules price)
open KL.Picked (FallsByKey RootWins rootGame openGame)
open KL.Picked.Root (Sealer Digests digests rootedError rooted twins OpensOtherRows)
open Arch.Shared (Room room)
open InBatches.Rooted (Placings onBatches)
variable [Lifetime] {copies : ℕ} {pp : PublicParameters}
/-- The steps without tries. -/
def own (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) (run : Rules passes.tree) (keys : Keys passes) : BatchedAfter 256 pp.kits.Place pp.Model pp.kits.Safeguards Asked Unit pp.kits.Kit :=
  KL.Picked.Root.InBatches.own bytes run keys id passes.standIn
variable (copies) in
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**, as InBatches.UnderRoot.Provider, with a try under all bytes. -/
structure Provider (order : Order) (kept : Bit) where
  runs : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Rules passes.tree
  keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Keys passes
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree), (own passes bytes (runs pp passes) (keys pp passes)).batching.Try ((Keyed.InBatches.UnderRoot.relation pp).inBatches (hasRoom pp.kits) (kept pp))
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) place rows s (batch : BatchOf Asked), (∀ m ∈ batch.marked, (Keyed.InBatches.UnderRoot.relation pp).holds place rows s m.1) → hasRoom pp.kits place batch.requests → kept pp place rows s batch.requests →
    FirstFits passes (runs pp passes) (tried order place) rows s batch.requests
/-- Such providers exist, for all that it may run and all key schedules: this one keeps each try that has tables. -/
def keeping (order : Order) (runs : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Rules passes.tree) (keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Keys passes) : Provider copies order (ownTables order runs) :=
  ⟨runs, keys, fun pp _ _ => .byBit (ownTables order runs pp) fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
variable {order : Order} {kept : Bit} (papers : KL.Picked.Root.Papers) (provider : Provider copies order kept) (placings : Placings copies)
def below (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) : BatchedAfter 256 pp.kits.Place pp.Model pp.kits.Safeguards Asked Bool pp.kits.Kit :=
  (own passes bytes (provider.runs pp passes) (provider.keys pp passes)).inOrder (provider.attempt pp passes bytes) (tried order)
/-- One pair of keys for each room. The verifier's part also has tag and seal for the kit's twin. -/
def ownRoomKeys (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) (run : Rules passes.tree) (keys : Keys passes) : RoomKeys (own passes bytes run keys).argument room where
  Prover _ := Paths.Indexed Tag
  Verifier ρ := Arch.OwnSeal (KL.Picked.Kits.outers bytes.kits) ρ.1 × Tag × Bytes
  made keys ρ := let home := (Arch.Rooted.home passes ρ).1; ((keys.2 home).1.2.2, ((keys.2 home).2.1.1.2, keys.1.1.2.1 ρ.1, keys.1.2.2 ρ.1), keys.1.1.2.2 ρ.1)
  prover place index := (place, (place, 0), index)
  verifier place mine := (⟨((place, 0), mine.1.1), mine.1.2⟩, mine.2)
def roomKeys (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) : RoomKeys (below provider passes bytes).argument room :=
  RoomKeys.triedInBatches (X := (own passes bytes (provider.runs pp passes) (provider.keys pp passes)).at' []) _ _ (ownRoomKeys passes bytes _ _)
def keyed (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) : BatchedAfter 256 (Room pp.kits) pp.Model pp.kits.Safeguards Request (List (pp.kits.Place × Bool)) pp.kits.Kit :=
  (below provider passes bytes).moved ((placings pp passes).seats fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) (roomKeys provider passes bytes)
def named (pp : PublicParameters) (d : Digests copies pp) : BatchedAfter 256 (Room pp.kits) pp.Model pp.kits.Safeguards Request (List (pp.kits.Place × Bool)) pp.kits.Kit :=
  .ifPasses (KL.Picked.Root.Takes order papers pp d) fun takes => keyed provider placings takes.once (d.1 takes.once).1
/-- **The scheme**, for any planner, texts of twins, sealer, order, bit, provider and law of the places. The groups are the kits. -/
def scheme (planner : Planner) {asks} (sealer : Sealer copies asks) : CommitAndProve.Architecture.HashedBatches 256 (onBatches kept placings) :=
  CommitAndProve.Architecture.FromKeyed.hashedInBatches _ planner.derive (fun pp => (digests order papers sealer pp).asExperimentStep.toCommitAndProve) (fun _ ρ => ρ.1) (named papers provider placings)
    (fun pp kit => (pp.kits.kit kit).par.requests) (fun pp kit => (pp.kits.kit kit).par.links) (·.par.turns)
namespace Proof
section
variable (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) (run : Rules passes.tree) (keys : Keys passes)
theorem steady (f) : let Y := KL.Picked.Kits.outers bytes.kits; let I := KL.Picked.Kits.index bytes.kits (KL.Picked.Kits.roomOf (Keyed.InBatches.Kits.zero id)); let P := KL.Picked.Root.InBatches.drawn bytes run
    (own passes bytes run keys).argument.index.run f = .pure (some ((Keyed.InBatches.Rooted.pins (R := rooted bytes) (Y := Y) (twins bytes) P id I).keys (Keyed.InBatches.Rooted.Proof.names (R := rooted bytes) (Y := Y) (twins bytes) P id I f))) :=
  Keyed.InBatches.Rooted.Proof.own_run (R := rooted bytes) (Y := KL.Picked.Kits.outers bytes.kits) (T := KL.Picked.Root.InBatches.steps bytes run keys) f
theorem hasKeys (f) : ∃ names, (own passes bytes run keys).argument.index.run f = .pure (some names) := ⟨_, steady passes bytes run keys f⟩
theorem faithful : (ownRoomKeys passes bytes run keys).Faithful := Arch.Proof.faithful_of fun f => ⟨_, steady passes bytes run keys f, fun place => by
  let I := KL.Picked.Kits.index (J := passes.tree.beside) bytes.kits (KL.Picked.Kits.roomOf (Keyed.InBatches.Kits.zero id))
  have same h : I.evaluate h (Arch.Rooted.home passes (room place)).1 = I.evaluate h place := by unfold I KL.Picked.Kits.index; erw [evaluate_bind]; rfl
  exact congrArg (fun made : Paths.Indexed Tag => ((place, (place, 0), made), (⟨((place, 0), made.tag, made.sealed), _⟩ : Keyed.Kits.Outers.Own.VerifierKey (KL.Picked.Kits.outers bytes.kits)), _)) (same _)⟩
theorem givesKeys : (own passes bytes run keys).argument.GivesKeys := Keyed.InBatches.Rooted.ownGivesKeys (R := rooted bytes) (Y := KL.Picked.Kits.outers bytes.kits)
theorem blind : (own passes bytes run keys).Blind := Keyed.InBatches.Rooted.afterBlind (R := rooted bytes) (Y := KL.Picked.Kits.outers bytes.kits)
theorem apart : (own passes bytes run keys).Apart Asked.Same (2 ^ 51) :=
  Keyed.InBatches.Rooted.afterApart (R := rooted bytes) (Y := KL.Picked.Kits.outers bytes.kits) (fun kit => Keyed.InBatches.Rooms.slottedUnder (bytes.kits.1 kit)) (fun kit => Keyed.InBatches.Rooms.fewBatchUnder (bytes.kits.1 kit) (passes.formed.2.1 kit).1) le_rfl
end
variable {papers}
attribute [local irreducible] KL.Picked.Root.InBatches.own FallsByKey ByKeyAfter.Hides in
theorem tries {asks} (sealer : Sealer copies asks) {d} (takes : KL.Picked.Root.Takes order papers pp d) : let X := below provider takes.once (d.1 takes.once).1; let B := (Keyed.InBatches.UnderRoot.relation pp).inBatches (hasRoom pp.kits) (kept pp)
    FallsByKey X.named B (·.1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) (fun hash => d ∈ ((digests order papers sealer pp).asExperimentStep.toCommitAndProve.run hash).support) RootWins OpensOtherRows (KL.Picked.Proof.OpensOther KL.Picked.Proof.guard) RootWins ∧
    X.named.Hides B (·.1) (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns (2 ^ 56) (2 ^ 64) (Keyed.Ring.plainError copies + price (provider.keys pp takes.once)) 7 := by
  have P := takes.once; let T := P.tree; let run := provider.runs pp P; let keys := provider.keys pp P; let bytes := (d.1 P).1; obtain ⟨quiet, stands⟩ := P.stands.choose_spec
  let R := (Keyed.InBatches.UnderRoot.relation pp).inBatches (hasRoom pp.kits) fun _ _ _ _ => ()
  have claims := Keyed.InBatches.UnderRoot.claims takes.toPasses
  refine ⟨BatchedAfter.inOrder_falls (R := R) (R' := R) (kept := fun place w s (batch : BatchOf Asked) => kept pp place w s batch.requests) rfl (fun _ => rfl) (fun _ _ _ _ v m y w of => (claims ..).1 (v m y w of)) (BatchedAfter.falls_inBatches ?_), ?_⟩
  · have masters : T.guards ≤ 16 := by have := Keyed.Tree.Proof.masters (T := T); have : 2 * (T.last + 1) + T.guards ≤ 35 := P.few.1; omega
    exact KL.Picked.Root.InBatches.falls (T := T) bytes keys _ (KL.Picked.Root.pinned takes.toChecked) P.oneFrame P.common P.formed.2.1 masters P.rooms takes.apart.2 P.shaped (fun kit room => ⟨takes.sealed kit room, takes.unlisted kit room⟩)
      (fun _ m => (KL.Picked.Root.Proof.tied takes m).choose_spec) (Sh := Unit) fun place _ _ _ v w of => let are := (P.each place.1).toAreRooms; ⟨⟨are, (v w of).1⟩, fun b y => ⟨are, (v w of).2 b y⟩⟩
  have fewer : T.ring.copies ≤ copies := P.few.2
  have k := KL.Picked.Root.InBatches.hides (T := T) bytes keys takes.apart.1 P.bare P.formed (fun _ => rfl) (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (P.each kit).requests.1) P.turns.2 (Keyed.InBatches.UnderRoot.asks P run) P.hasRoom quiet stands P.rooms
  have plain {place w s} {batch : BatchOf Asked} (v : ∀ m ∈ batch.marked, (Keyed.InBatches.Joined.relation pp.kits).holds place w s m.1) : Keyed.InBatches.Right (Keyed.Beside.Valid T.beside place) (Keyed.Beside.IsVerdict T.beside place) w s batch :=
    fun m y => ⟨(v m y).1.2, fun bits z => ((v m y).2 bits z).2⟩
  choose asked back using fun kit => (takes.ordered kit).back
  refine BatchedAfter.inOrder_hides (R := R) (R' := fitting P run) (kept := fun place w s (batch : BatchOf Asked) => kept pp place w s batch.requests) (hasKeys P bytes run keys) (fun _ => rfl) ?_
    (fun place => (⟨place.1, (asked _ place.2).1⟩, (asked _ place.2).2)) (fun _ => rfl) fun place rows s batch right taken => ?_
  · unfold ByKeyAfter.Hides at k ⊢
    exact ⟨k.1, k.2.1, fun l le => Keyed.Picked.HidesAt.within (k.2.2 l le) (by unfold Keyed.Ring.plainError; gcongr)⟩
  have first := provider.fits pp P place rows s batch right taken; have back := back _ place.2 taken.1
  revert first; cases kept pp place rows s batch.requests <;> intro first
  · exact ⟨⟨⟨Keyed.InBatches.Beside.fits_ofRoom run.kits _ s taken, plain fun m y => right m y _ ((run.rule 0).of rows)⟩, trivial⟩, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.kits.Place), a.2)) back.1⟩
  · exact ⟨⟨⟨fun i => (congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mpr ((first rfl).2 i), plain fun m y => (claims ..).2 (right m y _ ((run.rule 0).of rows))⟩, trivial⟩,
      congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.kits.Place), a.2)) (back.2 (first rfl).1)⟩
attribute [local irreducible] FallsByKey ByKeyAfter.Hides in
theorem secure (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer copies asks) {cost} (keys : ∀ pp passes, price (provider.keys pp passes) = cost) : let ε a b := rootedError (asks + 10784) (a + b)
    (scheme papers provider placings planner sealer).IsSecure (fun spec par => KL.Picked.Root.Admitted order papers sealer (planner.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + cost else 1 := by
  refine CommitAndProve.Architecture.FromKeyed.hashedInBatches_isSecure (loud := 192) (all := 2 ^ 53 + 2 ^ 47) (Other := OpensOtherRows) (Other' := KL.Picked.Proof.OpensOther KL.Picked.Proof.guard) (n := 2 ^ 56) (v := 2 ^ 51) (η := Keyed.Ring.plainError copies + cost) (k := 7) (β := rootedError (asks + 10784)) (ε := rootedError (asks + 10784))
    (rootGame 9) (openGame KL.Picked.Root.Proof.opening) (openGame KL.Picked.Proof.guard) (rootGame 9) (fun pp => .step (.of (KL.Picked.Root.Proof.tested sealer pp).queryBound)) (by omega) (fun q => ?_)
    (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Ring.plainError_le le_rfl)) (fun pp d => ?_) fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => ?_⟩
  · have k := (KL.Picked.Root.Proof.within (paid := asks + 10784) (q := q) (a := asks + (4416 + 6176) + 192) (n := asks + (4416 + 6176) + (2 ^ 53 + 2 ^ 47)) (by omega) (by omega)).1
    have k' {n} (le : n ≤ 2 ^ 54) := (KL.Picked.Root.Proof.within (paid := asks + 10784) (q := q) (a := 0) (Nat.zero_le _) le).2
    refine ⟨⟨k, k' (by omega), k' (by omega)⟩, k, ?_⟩
    rw [show q + (asks + (4416 + 6176) + (2 ^ 53 + 2 ^ 47)) + 2 ^ 51 = q + (asks + (4416 + 6176) + (2 ^ 53 + 2 ^ 47) + 7 * 2 ^ 48) + 2 ^ 48 by omega]; exact k' (by omega)
  · refine BatchedAfter.ifPasses_cases (fun X => FallsByKey X.named _ _ _ _ _ _ _ _ _ _ ∧ X.named.Hides _ _ _ _ _ _ _ _ _ ∧ X.Blind ∧ X.Apart _ _) (fun takes => ?_)
      ⟨BatchedAfter.refusing_falls, BatchedAfter.refusing_hides, BatchedAfter.refusing_blind, BatchedAfter.refusing_apart⟩
    have P := takes.once; obtain ⟨a, b⟩ := tries provider sealer takes; rw [keys] at b
    have := movedAfter (R := Keyed.InBatches.UnderRoot.relation pp) (R' := Arch.Rooted.relation pp) (placing := placings pp P) (allows := fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) (group := fun ρ => ρ.1) (Admits := fun place => (pp.kits.kit place.1).Admitted place.2)
      (P := roomKeys provider P (d.1 P).1) (RoomKeys.Faithful.triedInBatches (X := (own P _ _ _).at' []) (faithful P _ _ _)) (fun _ _ _ _ => and_congr_right fun a => forall₂_congr fun _ _ => Arch.Proof.holds_iff.trans (and_iff_right a))
      ⟨a, b, BatchedAfter.inOrder_blind (R := (Keyed.InBatches.UnderRoot.relation pp).inBatches (hasRoom pp.kits) fun _ _ _ _ => ()) (blind P _ _ _), BatchedAfter.inOrder_apart (R := (Keyed.InBatches.UnderRoot.relation pp).inBatches (hasRoom pp.kits) fun _ _ _ _ => ()) (apart P _ _ _)⟩
    simp only [CommitAndProve.Architecture.FromKeyed.below, onBatches, dif_pos P, exists_prop_of_true P]; exact this
  have takes := yes f; have P := takes.once
  refine ⟨?_, ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun kit => ⟨⟨kit, (0 : Fin _)⟩, rfl⟩⟩, P.turns.1, fun kit => (P.each kit).requests.1⟩
  rw [named, BatchedAfter.ifPasses_pos takes]
  exact (Moves.givesKeys _).2 (BatchedAfter.inOrder_givesKeys (R := (Keyed.InBatches.UnderRoot.relation _).inBatches (hasRoom _) fun _ _ _ _ => ()) (givesKeys P _ _ _))
end Proof
/-- **Batches under a pinned root, with all picks after queries**, up to places and one bit a batch; with fresh draws, and with all draws from keys. -/
theorem isSecure (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer copies asks) :
    let X := scheme papers provider placings planner sealer; let Admits spec par := KL.Picked.Root.Admitted order papers sealer (planner.derive spec par); let ε a b := rootedError (asks + 10784) (a + b)
    ((∀ pp passes, provider.keys pp passes = none) → X.IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1) ∧
    ((∀ pp passes, (provider.keys pp passes).isSome) → X.IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1) :=
  ⟨fun fresh => by have k := Proof.secure (papers := papers) provider placings planner few sealer (cost := 0) fun pp passes => by rw [fresh]; rfl
                   rwa [add_zero] at k,
    fun keyed => Proof.secure provider placings planner few sealer fun pp passes => by obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (keyed pp passes); rw [e]; rfl⟩
/-- **There are providers**, with fresh draws. For the places see notEmpty_forKits, for sealers KL/PickedRootedMet. -/
theorem notEmpty : ∃ kept, ∃ provider : Provider copies order kept, ∀ pp passes, provider.keys pp passes = none :=
  let ⟨runs⟩ := Keyed.InBatches.UnderRoot.rulesExist (copies := copies); ⟨_, keeping order runs fun _ _ => none, fun _ _ => rfl⟩
/-- **A client's check is that of the theorem on one request**, under the key of the batch's places and the request's score; the commit keys are the same. -/
theorem sameCheck (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) (run keys) {seating} (one : passes.tree.Run seating) (plan) (f) :
    let A := own passes bytes run keys; let B := KL.Picked.Root.own bytes one plan passes.standIn (id : pp.kits.Place × ℕ → _)
    ∃ made made', A.argument.index.run f = .pure (some made) ∧ B.argument.index.run f = .pure (some made') ∧ made.1 = made'.1 ∧ ∀ place (x : Asked) c c' π,
      A.argument.verify (made.2 place).2 c c' x π = B.argument.verify (made'.2 (place, x.score)).2 c c' x.request π ∧ ∀ link, A.linking.verifyOn (made.2 place).2 c c' link x π = B.linking.verifyOn (made'.2 (place, x.score)).2 c c' link x.request π := by
  let Y := KL.Picked.Kits.outers bytes.kits; let I {Key} (key : Key → pp.kits.Place × ℕ) := KL.Picked.Kits.index (J := passes.tree.beside) bytes.kits (KL.Picked.Kits.roomOf key)
  refine ⟨_, _, Proof.steady passes bytes run keys f, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.Kits.Root.Served.steady (R := rooted bytes) (Y := Y) (compare := twins bytes) (P := KL.Picked.Root.dealing bytes one) (key := id) (index := I id) f)).trans (PMF.pure_bind ..)), rfl, fun place x c c' π => ?_⟩
  have e : (I (Keyed.InBatches.Kits.zero id)).evaluate (endRule.on f) place = (I id).evaluate (endRule.on f) (place, x.score) := by
    simp only [I, KL.Picked.Kits.index, evaluate_bind, evaluate_pure]; rfl
  let B := KL.Picked.Root.own bytes one plan passes.standIn (id : pp.kits.Place × ℕ → _)
  exact ⟨congrArg (fun made : Paths.Indexed Tag => B.argument.verify (⟨((place, x.score), made.tag, made.sealed), _⟩, _) c c' x.request π) e,
    fun link => congrArg (fun made : Paths.Indexed Tag => B.linking.verifyOn (⟨((place, x.score), made.tag, made.sealed), _⟩, _) c c' link x.request π) e⟩
end KL.Arch.InBatches.Picked.Rooted
