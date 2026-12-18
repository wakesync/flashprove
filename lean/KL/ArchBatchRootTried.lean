-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchRootTried.lean: batches under a pinned root, at public parameters, with first programs tried in the public order; draws are fresh or come from keys. A proof shows one bit a batch, which follows key, rows, safeguards and the batch's requests. After KL/KeyedRootJoinedTop, KeyedRootKeysTop and ArchBatchKitsTried.
Keys name kit, room and places. The limits at the heads of KL/KeyedRootJoinedTop and KeyedRootKeysTop hold, but that a proof holds one request. The bit follows all requests of the batch, also unmarked ones. A link is checked only by the clients whose proofs stand on it. -/
import KL.ArchBatchRootTree
import KL.ArchBatchKitsTried
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.UnderRoot
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open Keyed.OwnRoot (Planner PublicParameters)
open Keyed.InOrder.OwnCounts (Order)
open Keyed.UnderRoot.Pinned (rootError)
open KL.Keyed.InBatches.Joined (hasRoom tried budget)
open OnTree (Rules price)
variable [Lifetime]
/-- **The relation of the kits, at all weights with the tensors of the rows.** -/
def relation (pp : PublicParameters) : Relation pp.kits.Place pp.Model pp.kits.Safeguards Asked Unit := let R := Joined.relation pp.kits
  ⟨fun place rows safeguards asked => ∀ weights, pp.Of rows weights → R.holds place weights safeguards asked, R.takes, fun _ _ _ _ => ()⟩
/-- **The bit**: whether the try is kept. -/
abbrev Bit : Type := ∀ pp : PublicParameters, pp.kits.Place → pp.Model → pp.kits.Safeguards → List Asked → Bool
variable {copies : ℕ} {pp : PublicParameters}
/-- The place is in a first room, and the batch fits its tables under each rule. -/
def FirstFits (passes : pp.Passes copies) (run : Rules passes.tree) (place : pp.kits.Place) (rows : pp.Model) (s : pp.kits.Safeguards) (requests : List Asked) : Prop := let w := run.weights rows
  (pp.kits.kit place.1).first place.2.1 ∧ ∀ i, ((run.kits i).routines w s place.1).troupe.Fits (w.1 place.1, s.1 place.1) place.2 (requests.map Asked.client)
abbrev Keys (passes : pp.Passes copies) : Type 1 := Option (KeyPlan (Keyed.Beside.tagged passes.tree.beside).Turn)
/-- The steps without tries. -/
def own (passes : pp.Passes copies) (run : Rules passes.tree) (keys : Keys passes) : BatchedByKey 256 pp.kits.Place pp.Model pp.kits.Safeguards Asked Unit pp.kits.Kit := OnTree.batched run id keys passes.standIn
variable (copies) in
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: what it runs, a key schedule if any, and a try that is kept only where a first program has tables. -/
structure Provider (order : Order) (kept : Bit) where
  runs : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Rules passes.tree
  keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Keys passes
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), (own passes (runs pp passes) (keys pp passes)).batching.Try ((relation pp).inBatches (hasRoom pp.kits) (kept pp))
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) place rows s (batch : BatchOf Asked), (∀ m ∈ batch.marked, (relation pp).holds place rows s m.1) → hasRoom pp.kits place batch.requests → kept pp place rows s batch.requests →
    FirstFits passes (runs pp passes) (tried order place) rows s batch.requests
variable (order : Order)
/-- The bit of a provider that keeps each try that has tables. -/
def ownTables (runs : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Rules passes.tree) : Bit := fun pp place rows s requests => ∃ passes : pp.Passes copies, FirstFits passes (runs pp passes) (tried order place) rows s requests
/-- Such providers exist, for all that it may run and all key schedules. -/
def keeping (runs : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Rules passes.tree) (keys : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Keys passes) : Provider copies order (ownTables order runs) :=
  ⟨runs, keys, fun pp _ => .byBit (ownTables order runs pp) fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
theorem rulesExist : Nonempty (∀ (pp : PublicParameters) (passes : pp.Passes copies), Rules passes.tree) :=
  ⟨fun pp passes => let rule := OwnRoot.rulesExist.some pp passes; ⟨0, fun _ => rule.kits, rule.weights, rule.hand, rule.rows⟩⟩
variable {order} {kept : Bit} (provider : Provider copies order kept)
def keyed (passes : pp.Passes copies) : BatchedByKey 256 pp.kits.Place pp.Model pp.kits.Safeguards Asked Bool pp.kits.Kit := (own passes (provider.runs pp passes) (provider.keys pp passes)).inOrder (provider.attempt pp passes) (tried order)
/-- One pair of keys for each room. The verifier's part also has tag and seal for the kit's twin. -/
def ownRoomKeys (passes : pp.Passes copies) (run : Rules passes.tree) (keys : Keys passes) : RoomKeys (own passes run keys).argument Arch.Shared.room where
  Prover _ := Paths.Indexed Tag
  Verifier ρ := Arch.OwnSeal (Keyed.Beside.outers passes.tree.beside) ρ.1 × Tag × Bytes
  made keys ρ := let home := (Arch.Rooted.home passes ρ).1; ((keys.2 home).1.2.2, ((keys.2 home).2.1.1.2, keys.1.1.2.1 ρ.1, keys.1.2.2 ρ.1), keys.1.1.2.2 ρ.1)
  prover place index := (place, (place, 0), index)
  verifier place mine := (⟨((place, 0), mine.1.1), mine.1.2⟩, mine.2)
def roomKeys (passes : pp.Passes copies) : RoomKeys (keyed provider passes).argument Arch.Shared.room := (ownRoomKeys passes _ _).triedInBatches _ _
section
variable (passes : pp.Passes copies) (run : Rules passes.tree) (keys : Keys passes)
theorem steady (f) : let T := passes.tree; let Y := Keyed.Beside.outers T.beside; let I := Keyed.Beside.index T.beside (Keyed.Beside.roomOf (Kits.zero id))
    (own passes run keys).argument.index.run f = .pure (some ((Rooted.pins (R := T.rooted) (Y := Y) T.under.twinOnce run.providers id I).keys (Rooted.Proof.names (R := T.rooted) (Y := Y) T.under.twinOnce run.providers id I f))) :=
  Rooted.Proof.own_run (R := passes.tree.rooted) (Y := Keyed.Beside.outers passes.tree.beside) (T := run.steps keys) f
theorem hasKeys (f) : ∃ names, (own passes run keys).argument.index.run f = .pure (some names) := ⟨_, steady passes run keys f⟩
theorem ownFaithful : (ownRoomKeys passes run keys).Faithful := Arch.Proof.faithful_of fun f => ⟨_, steady passes run keys f, fun place =>
  congrArg (fun made : Paths.Indexed Tag => ((place, (place, 0), made), (⟨((place, 0), made.tag, made.sealed), _⟩ : Keyed.Kits.Outers.Own.VerifierKey (Keyed.Beside.outers passes.tree.beside)), _)) (Arch.Proof.inKits passes.tree.beside _ _ (by rfl))⟩
/-- All right batches that fit the tables of each rule. -/
def fitting : Relation pp.kits.Place pp.Model pp.kits.Safeguards (BatchOf Asked) Unit := let J := passes.tree.beside
  ⟨fun place rows s batch => let w := run.weights rows; (∀ i, (Keyed.Beside.Proof.staff (run.kits i) w s place.1).troupe.Fits (w.1 place.1, s.1 place.1) place.2 (batch.requests.map Asked.client)) ∧
    Right (Keyed.Beside.Valid J place) (Keyed.Beside.IsVerdict J place) w s batch, fun _ _ => True, fun _ _ _ _ => ()⟩
theorem asks : OnTree.Asks run id (fitting passes run) := fun _ _ _ _ k _ => k
end
theorem claims (passes : Keyed.Joined.UnderRoot.Passes copies order pp) (place : pp.kits.Place) (w s r) : (Joined.relation pp.kits).holds (tried order place) w s r ↔ (Joined.relation pp.kits).holds place w s r :=
  have k {kit} {a b : (pp.kits.kit kit).Mode} (e : ((pp.kits.kit kit).files a.1).schedules.terms = ((pp.kits.kit kit).files b.1).schedules.terms) (v : (Joined.relation pp.kits).holds ⟨kit, a⟩ w s r) : (Joined.relation pp.kits).holds ⟨kit, b⟩ w s r :=
    ⟨v.1.imp fun are => (Final.Rooms.sameTerms_sameClaims (rooms := are.rooms) e (w.1 _) ..).1, fun bits y => (v.2 bits y).imp fun are => (Final.Rooms.sameTerms_sameClaims (rooms := are.rooms) e (w.1 _) ..).2 (s.1 _) _⟩
  ⟨k ((passes.ordered _).terms _), k ((passes.ordered _).terms _).symm⟩
attribute [local irreducible] CommitAndProve.Preprocessing.ZeroKnowledge OnTree.batched in
/-- **All four**, up to one bit a batch, at the errors of single requests. Keys add turns^2 / 2^195. -/
theorem secure (passes : Keyed.Joined.UnderRoot.Passes copies order pp) : (keyed provider passes.once).named.Secure ((relation pp).inBatches (hasRoom pp.kits) (kept pp)) (·.1) (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns 0
    (fun a b => rootError (a + b)) (fun a b => rootError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + price (provider.keys pp passes.once) else 1 := by
  have P := passes.once; let run := provider.runs pp P; let keys := provider.keys pp P; obtain ⟨quiet, stands⟩ := P.stands.choose_spec
  have fewer : P.tree.ring.copies ≤ copies := P.few.2
  have le : P.tree.ring.error + Lifetime.square / 2 ^ 182 ≤ (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 := by unfold Final.Ring.error; gcongr
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have a := OnTree.serves (standIn := P.standIn) keys within P.turns.2 (asks P run) P.formed P.rooms fun kit => (P.each kit).requests.1
  have b := OnTree.hides keys within P.turns.2 (asks P run) P.formed P.rooms P.hasRoom quiet stands le
  let R := (relation pp).inBatches (hasRoom pp.kits) fun _ _ _ _ => ()
  obtain ⟨bound, sound⟩ := OnTree.sound (run := run) (key := id) (standIn := P.standIn) keys P.formed P.rooms P.oneFrame P.kept P.twinsKept P.shaped P.few.1 P.common (Q := relation pp) (takes := hasRoom pp.kits)
    fun place _ _ _ v w of => let are := (P.each place.1).toAreRooms; ⟨⟨are, (v w of).1⟩, fun b y => ⟨are, (v w of).2 b y⟩⟩
  have plain {place w s} {batch : BatchOf Asked} (v : ∀ m ∈ batch.marked, (Joined.relation pp.kits).holds place w s m.1) : Right (Keyed.Beside.Valid P.tree.beside place) (Keyed.Beside.IsVerdict P.tree.beside place) w s batch :=
    fun m y => ⟨(v m y).1.2, fun bits z => ((v m y).2 bits z).2⟩
  have sub place rows s batch (v : R.holds place rows s batch) (t : R.takes place batch) : (fitting P run).holds place rows s batch ∧ (fitting P run).takes place batch :=
    ⟨⟨Beside.fits_ofRoom run.kits _ s t, plain fun m y => v m y _ ((run.rule 0).of rows)⟩, trivial⟩
  obtain ⟨a', b'⟩ := Keyed.Joined.Proof.narrow sub ⟨a, b⟩
  choose asked back using fun kit => (passes.ordered kit).back
  refine BatchedByKey.inOrder_named (hasKeys P run keys) (NamedByKey.inOrder_secure (X := (own P run keys).named) (R := R) (kept := fun place w s (batch : BatchOf Asked) => kept pp place w s batch.requests) (R' := fitting P run) (provider.attempt pp P).whole (fun _ => rfl)
    (.of_linked ⟨a', bound, sound, b'⟩) a b (fun _ _ _ _ v m y w of => (claims passes ..).1 (v m y w of)) (fun place => (⟨place.1, (asked _ place.2).1⟩, (asked _ place.2).2)) (fun _ => rfl) fun place rows s batch right takes => ?_)
  have first := provider.fits pp P place rows s batch right takes; have back := back _ place.2 takes.1
  revert first; cases kept pp place rows s batch.requests <;> intro first
  · exact ⟨sub _ _ _ _ right takes, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.kits.Place), a.2)) back.1⟩
  · exact ⟨⟨⟨fun i => (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr ((first rfl).2 i), plain fun m y => (claims passes ..).2 (right m y _ ((run.rule 0).of rows))⟩, trivial⟩,
      congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.kits.Place), a.2)) (back.2 (first rfl).1)⟩
variable (passes : pp.Passes copies)
theorem blind : (keyed provider passes).simulator.toSimulator.ReadsOnly BatchOf.marked := BatchedByKey.inOrder_blind (Rooted.ownBlind (R := passes.tree.rooted) (Y := Keyed.Beside.outers passes.tree.beside))
theorem places : let X := keyed provider passes
    X.batching.SameAtEachPlace X.extractor Asked.Same (fun a b => indexedError (a + b)) ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => indexedError (a + b) :=
  (OnTree.places (run := provider.runs pp passes) (key := id) (standIn := passes.standIn) (provider.keys pp passes) passes.formed passes.rooms).imp BatchedByKey.inOrder_same BatchedByKey.inOrder_sameOnLinks
theorem faithful : (roomKeys provider passes).Faithful := (ownFaithful passes _ _).triedInBatches
theorem givesKeys : (keyed provider passes).argument.GivesKeys := BatchedByKey.inOrder_givesKeys (Rooted.ownGivesKeys (R := passes.tree.rooted) (Y := Keyed.Beside.outers passes.tree.beside))
end KL.Keyed.InBatches.UnderRoot
