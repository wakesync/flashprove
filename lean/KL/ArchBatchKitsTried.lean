-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsTried.lean: batches for keys that share a commitment, at public parameters, with first programs tried in the public order. A proof shows one bit a batch, which follows key, secrets and the batch's requests. After KL/KeyedGJoined.
Keys name kit, room and places. The limits at the head of KL/KeyedGJoinedTop hold, but that a proof holds one request. The bit follows all requests of the batch, also unmarked ones. -/
import KL.ArchBatchKitsBeside
import KL.ArchBatchTries
import KL.ArchRequestSecure
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {Key Model Safeguards Request Group Room : Type} {X : BatchedByKey 256 Key Model Safeguards Request Unit Group} {R : Relation Key Model Safeguards (BatchOf Request) Bool} {T : X.batching.Try R} {tried : Key → Key}
theorem BatchedByKey.inOrder_cheats {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} (k : CheatsAtMost X.argument X.extractor (fun keys => judge (T.whole.keys tried keys)) Wrong ε) :
    CheatsAtMost (X.inOrder T tried).argument (X.inOrder T tried).extractor judge Wrong ε := by
  intro a b St committer prover x y
  have e : (T.argument tried).index.withTrace = _ := Proof.withTrace_map X.argument.index _
  refine le_of_eq_of_le (congrArg (Pr · _) ?_) (k a b St (fun keys => committer (T.whole.keys tried keys)) prover (fun _ => x _) y)
  unfold Argument.withKeysAndTrace; erw [e, Proof.bind_assoc]
  exact congrArg X.argument.index.withTrace.bind (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl)
theorem BatchedByKey.inOrder_same {Same ε} (k : X.batching.SameAtEachPlace X.extractor Same ε) : (X.inOrder T tried).batching.SameAtEachPlace (X.inOrder T tried).extractor Same ε :=
  inOrder_cheats (Proof.cheats_map (fun z : Key × (Bool × X.batching.Shared) × (Request × X.batching.Own) × Request × X.batching.Own => (ranAt tried z.1 z.2.1.1, z.2.1.2, z.2.2)) (fun _ _ _ _ => rfl) (fun _ _ _ => id) k)
theorem BatchedByKey.inOrder_sameOnLinks {Same ε} (k : X.batching.SameOnLinks X.linking X.extractor Same ε) : (X.inOrder T tried).batching.SameOnLinks (X.inOrder T tried).linking (X.inOrder T tried).extractor Same ε :=
  inOrder_cheats (Proof.cheats_map (fun z : X.linking.Link × Key × (Bool × X.batching.Shared) × (Request × X.batching.Own) × Request × X.batching.Own => (z.1, ranAt tried z.2.1 z.2.2.1.1, z.2.2.1.2, z.2.2.2)) (fun _ _ _ _ => rfl) (fun _ _ _ => id) k)
variable (T tried) in
/-- RoomKeys.tried, for batches. -/
def RoomKeys.triedInBatches {room : Key → Room} (P : RoomKeys X.argument room) : RoomKeys (X.inOrder T tried).argument room :=
  let Q := RoomKeys.tried (A := X.batching.argument) ⟨P.Prover, P.Verifier, P.made, P.prover, P.verifier⟩ T.whole tried; ⟨Q.Prover, Q.Verifier, Q.made, Q.prover, Q.verifier⟩
theorem RoomKeys.Faithful.triedInBatches {room : Key → Room} {P : RoomKeys X.argument room} (k : P.Faithful) : (P.triedInBatches T tried).Faithful :=
  KL.Arch.Proof.tried (A := X.batching.argument) (P := ⟨P.Prover, P.Verifier, P.made, P.prover, P.verifier⟩) k T.whole tried
end CommitAndProve.Preprocessing
namespace KL.Keyed.InBatches.Joined
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open Keyed.OwnCounts (Planner PublicParameters)
open Keyed.InOrder.OwnCounts (Order)
/-- **At each key the relation of its kit**, on the kit's reading of the secrets. -/
def relation (pp : PublicParameters) : Relation pp.Place pp.Model pp.Safeguards Asked Unit := InBatches.relation id (fun place weights => (pp.kit place.1).Valid place.2 (weights.1 _))
  (fun place weights safeguards => (pp.kit place.1).IsVerdict place.2 (weights.1 _) (safeguards.1 _)) fun place => (pp.kit place.1).Admitted place.2
/-- The room isn't first, and its places have room for the batch. -/
def hasRoom (pp : PublicParameters) (place : pp.Place) (requests : List Asked) : Prop := (pp.kit place.1).Admitted place.2 (requests.map Asked.client)
/-- **The bit**: whether the try is kept. -/
abbrev Bit : Type := ∀ pp : PublicParameters, pp.Place → pp.Model → pp.Safeguards → List Asked → Bool
def tried (order : Order) {pp : PublicParameters} (place : pp.Place) : pp.Place := ⟨place.1, order pp place.1 place.2⟩
variable [Lifetime] {copies : ℕ} {pp : PublicParameters}
/-- The place is in a first room, and the batch fits its tables under each rule. -/
def FirstFits (passes : pp.Passes copies) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) (place : pp.Place) (w : pp.Model) (s : pp.Safeguards) (requests : List Asked) : Prop :=
  (pp.kit place.1).first place.2.1 ∧ ∀ i, ((rules i).routines w s place.1).troupe.Fits (w.1 place.1, s.1 place.1) place.2 (requests.map Asked.client)
/-- All right batches that fit the tables of each rule. -/
def fitting (passes : pp.Passes copies) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) : Relation pp.Place pp.Model pp.Safeguards (BatchOf Asked) Unit := let J := passes.beside
  ⟨fun place w s batch => (∀ i, (Keyed.Beside.Proof.staff (rules i) w s place.1).troupe.Fits (w.1 place.1, s.1 place.1) place.2 (batch.requests.map Asked.client)) ∧ Right (Keyed.Beside.Valid J place) (Keyed.Beside.IsVerdict J place) w s batch, fun _ _ => True, fun _ _ _ _ => ()⟩
theorem asks (passes : pp.Passes copies) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) : Beside.Asks (J := passes.beside) rules id (fitting passes rules) := fun _ _ _ _ k _ => k
variable {order : Order}
theorem claims (passes : InOrder.OwnCounts.Passes copies order pp) (place w s r) : (relation pp).holds (tried order place) w s r ↔ (relation pp).holds place w s r :=
  have k {kit} {a b : (pp.kit kit).Mode} (e : ((pp.kit kit).files a.1).schedules.terms = ((pp.kit kit).files b.1).schedules.terms) (v : (relation pp).holds ⟨kit, a⟩ w s r) : (relation pp).holds ⟨kit, b⟩ w s r :=
    ⟨v.1.imp fun are => (Final.Rooms.sameTerms_sameClaims (rooms := are.rooms) e (w.1 _) ..).1, fun bits y => (v.2 bits y).imp fun are => (Final.Rooms.sameTerms_sameClaims (rooms := are.rooms) e (w.1 _) ..).2 (s.1 _) _⟩
  ⟨k ((passes.ordered _).terms _), k ((passes.ordered _).terms _).symm⟩
variable (pp) in
abbrev budget : Budget pp.Place (Option (BatchOf Asked)) := byGroup (·.1) pp.par.turns fun kit => renewing (pp.kit kit).par.links (pp.kit kit).par.requests pp.par.turns
/-- **Tries** over any steps that serve and hide all that fits, bind, and are sound. -/
theorem tried_secure (passes : InOrder.OwnCounts.Passes copies order pp) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.once.beside) (X : BatchedByKey 256 pp.Place pp.Model pp.Safeguards Asked Unit pp.Kit) {kept}
    (attempt : X.batching.Try ((relation pp).inBatches (hasRoom pp) kept)) (steady : ∀ f, ∃ names, X.argument.index.run f = .pure (some names))
    (fits : ∀ place w s (batch : BatchOf Asked), (∀ m ∈ batch.marked, (relation pp).holds place w s m.1) → hasRoom pp place batch.requests → kept place w s batch.requests → FirstFits passes.once rules (tried order place) w s batch.requests) {β ε ζ} :
    let A := X.named.linking.argument (·.1); let E := X.named.linking.extractor (·.1) X.named.extractor; let R' := (fitting passes.once rules).withLinks
    Completeness R' A (budget pp) 0 → ZeroKnowledge R' A (budget pp) (X.named.simulator.linked (·.1)) ζ → Binding A E β → Soundness ((relation pp).inBatches (hasRoom pp) fun _ _ _ _ => ()).withLinks A E ε →
    (X.inOrder attempt (tried order)).named.Secure ((relation pp).inBatches (hasRoom pp) kept) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0 β ε ζ := by
  intro A E R' a b bound sound
  let R := (relation pp).inBatches (hasRoom pp) fun _ _ _ _ => ()
  have plain {place w s} {batch : BatchOf Asked} (v : R.holds place w s batch) : Right (Keyed.Beside.Valid passes.once.beside place) (Keyed.Beside.IsVerdict passes.once.beside place) w s batch := fun m y => ⟨(v m y).1.2, fun bits z => ((v m y).2 bits z).2⟩
  have sub place w s batch (v : R.holds place w s batch) (t : R.takes place batch) : (fitting passes.once rules).holds place w s batch ∧ (fitting passes.once rules).takes place batch := ⟨⟨Beside.fits_ofRoom rules w s t, plain v⟩, trivial⟩
  obtain ⟨a', b'⟩ := Keyed.Joined.Proof.narrow sub ⟨a, b⟩
  choose asked back using fun kit => (passes.ordered kit).back
  refine BatchedByKey.inOrder_named steady (NamedByKey.inOrder_secure (X := X.named) (R := R) (kept := fun place w s (batch : BatchOf Asked) => kept place w s batch.requests) (R' := fitting passes.once rules) attempt.whole (fun _ => rfl) (.of_linked ⟨a', bound, sound, b'⟩) a b
    (fun _ _ _ _ v m y => (claims passes ..).1 (v m y)) (fun place => (⟨place.1, (asked _ place.2).1⟩, (asked _ place.2).2)) (fun _ => rfl) fun place w s batch right takes => ?_)
  have first := fits place w s batch right takes; have back := back _ place.2 takes.1
  revert first; cases kept place w s batch.requests <;> intro first
  · exact ⟨sub _ _ _ _ right takes, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.Place), a.2)) back.1⟩
  · exact ⟨⟨⟨fun i => (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr ((first rfl).2 i), plain fun m y => (claims passes ..).2 (right m y)⟩, trivial⟩, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.Place), a.2)) (back.2 (first rfl).1)⟩

/-! ## Fresh draws -/

/-- The steps without tries. -/
def own (passes : pp.Passes copies) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) : BatchedByKey 256 pp.Place pp.Model pp.Safeguards Asked Unit pp.Kit := Beside.batched (J := passes.beside) rules id passes.standIn
variable (copies order) in
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: rules to draw from, and a try that is kept only where a first program has tables. -/
structure Provider (kept : Bit) where
  count : ℕ
  rules : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Fin (count + 1) → Keyed.Beside.Rule passes.beside
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), (own passes (rules pp passes)).batching.Try ((relation pp).inBatches (hasRoom pp) (kept pp))
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) place w s (batch : BatchOf Asked), (∀ m ∈ batch.marked, (relation pp).holds place w s m.1) → hasRoom pp place batch.requests → kept pp place w s batch.requests →
    FirstFits passes (rules pp passes) (tried order place) w s batch.requests
variable (order) in
/-- The bit of a provider that keeps each try that has tables. -/
def ownTables {count} (rules : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Fin (count + 1) → Keyed.Beside.Rule passes.beside) : Bit := fun pp place w s requests => ∃ passes : pp.Passes copies, FirstFits passes (rules pp passes) (tried order place) w s requests
variable (order) in
/-- Such providers exist, for all rules. -/
def keeping {count} (rules : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Fin (count + 1) → Keyed.Beside.Rule passes.beside) : Provider copies order (ownTables order rules) :=
  ⟨count, rules, fun pp _ => .byBit (ownTables order rules pp) fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
variable {kept : Bit} (provider : Provider copies order kept)
def keyed (passes : pp.Passes copies) : BatchedByKey 256 pp.Place pp.Model pp.Safeguards Asked Bool pp.Kit := (own passes (provider.rules pp passes)).inOrder (provider.attempt pp passes) (tried order)
/-- One pair of keys for each room. -/
def ownRoomKeys (passes : pp.Passes copies) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) : RoomKeys (own passes rules).argument Arch.Shared.room where
  Prover _ := Paths.Indexed Tag
  Verifier ρ := Arch.OwnSeal (Keyed.Beside.outers passes.beside) ρ.1
  made keys ρ := let home := (Arch.Shared.home passes ρ).1; ((keys.2 home).1.2, (keys.2 home).2.1.2, (keys.1.1.2 ρ.1).1, (keys.1.2.2 ρ.1).1)
  prover place index := ((place, 0), index)
  verifier place mine := ⟨((place, 0), mine.1), mine.2⟩
def roomKeys (passes : pp.Passes copies) : RoomKeys (keyed provider passes).argument Arch.Shared.room := (ownRoomKeys passes _).triedInBatches _ _
section
variable (passes : pp.Passes copies) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside)
theorem ownFaithful : (ownRoomKeys passes rules).Faithful := Arch.Proof.faithful_of fun f => ⟨_, Kits.Proof.own_run (Y := Keyed.Beside.outers passes.beside) f, fun place =>
  congrArg (fun made : Paths.Indexed Tag => (((place, 0), made), (⟨((place, 0), made.tag, made.sealed), _⟩ : Keyed.Kits.Outers.Own.VerifierKey (Keyed.Beside.outers passes.beside)))) (by
    have e := congrArg Prod.fst (Once.Proof.both_eq (Keyed.Beside.index passes.beside (Keyed.Beside.roomOf (Kits.zero id))) (Keyed.Beside.outers passes.beside).make (endRule.on f))
    exact (congrFun e _).trans ((Arch.Proof.inKits passes.beside _ _ (by rfl)).trans (congrFun e place).symm))⟩
theorem below : passes.beside.keyedError + Lifetime.square / 2 ^ 181 + passes.beside.copies ^ 2 / 2 ^ 155 ≤ (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 := by
  have fewer : passes.beside.copies ≤ copies := passes.few.2
  unfold Final.Beside.keyedError; gcongr
theorem ownSound : let X := (own passes rules).named; let A := X.linking.argument (·.1); let E := X.linking.extractor (·.1) X.extractor; let ε a b := indexedError (a + b)
    Binding A E ε ∧ Soundness ((relation pp).inBatches (hasRoom pp) fun _ _ _ _ => ()).withLinks A E ε :=
  ⟨Beside.binds (J := passes.beside) passes.standIn passes.rooms passes.room passes.formed (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (passes.each kit).requests.1) passes.turns.2 le_rfl passes.oneFrame passes.kept passes.few.1 passes.common,
    Beside.sound (J := passes.beside) passes.standIn passes.rooms passes.formed passes.oneFrame passes.kept passes.few.1 passes.common fun place _ _ _ v => let are := (passes.each place.1).toAreRooms; ⟨⟨are, v.1⟩, fun b y => ⟨are, v.2 b y⟩⟩⟩
end
/-- **All four**, up to one bit a batch, at the errors of single requests. -/
theorem secure (passes : InOrder.OwnCounts.Passes copies order pp) : (keyed provider passes.once).named.Secure ((relation pp).inBatches (hasRoom pp) (kept pp)) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0
    (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 :=
  have once := passes.once; let rules := provider.rules pp once
  tried_secure passes rules (own once rules) (provider.attempt pp once) (fun f => ⟨_, Kits.Proof.own_run (Y := Keyed.Beside.outers once.beside) f⟩) (provider.fits pp once)
    (Beside.serves (J := once.beside) once.standIn once.rooms once.formed (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (once.each kit).requests.1) once.turns.2 (asks once rules))
    (Beside.hides (J := once.beside) once.standIn once.rooms once.room once.formed (fun _ => ⟨le_rfl, le_rfl⟩) once.turns.2 (below once) (asks once rules)) (ownSound once rules).1 (ownSound once rules).2
variable (passes : pp.Passes copies)
theorem blind : (keyed provider passes).simulator.toSimulator.ReadsOnly BatchOf.marked := BatchedByKey.inOrder_blind (Kits.ownBlind (Y := Keyed.Beside.outers passes.beside))
theorem places : let X := keyed provider passes
    X.batching.SameAtEachPlace X.extractor Asked.Same (fun a b => indexedError (a + b)) ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => indexedError (a + b) :=
  (Beside.places (J := passes.beside) passes.standIn passes.rooms passes.formed).imp BatchedByKey.inOrder_same BatchedByKey.inOrder_sameOnLinks
theorem faithful : (roomKeys provider passes).Faithful := (ownFaithful passes _).triedInBatches
theorem givesKeys : (keyed provider passes).argument.GivesKeys := BatchedByKey.inOrder_givesKeys (Kits.ownGivesKeys (Y := Keyed.Beside.outers passes.beside))
end KL.Keyed.InBatches.Joined
