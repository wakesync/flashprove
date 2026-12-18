-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchTies.lean: for kits that share a commitment and under a pinned root, keys and a client's check in a batch are those of KL/ArchRequestTop, above tries and with one key for each room. The ties to the programs: KL/ArchBatchProgram.
Limits. The ties are of indexer, openings, extractor and steps 5 and 7. No program is tied to step 6 for batches. -/
import KL.ArchBatchSharedTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (OracleAlgorithm)
open Keyed.InOrder.OwnCounts (Order)
open Arch.Shared (Room room)
namespace Proof
/-- The same keys, openings, extractor and steps 5 and 7, also on links. As Proof.Same, with links by key. -/
def SameByKey {Key W S Told Shown Group} (own : BatchedByKey 256 Key W S Request Told Group) (other : NamedByKey 256 Key W S Request Shown Group) : Prop := let A := own.argument; let B := other.argument
  (A.Keys = B.Keys ∧ A.VerifierKey = B.VerifierKey ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ own.linking.Link = other.linking.Link ∧ own.linking.LinkProof = other.linking.LinkProof) ∧
  (A.index ≍ B.index ∧ A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧ own.extractor.model ≍ other.extractor.model ∧ own.extractor.safeguards ≍ other.extractor.safeguards) ∧
  A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify ∧ own.linking.verifyLink ≍ other.linking.verifyLink ∧ own.linking.verifyOn ≍ other.linking.verifyOn
section
variable {Place Room C X γ : Type} {p p' : Room → Room → Prop} {P V : Room → Type}
/-- A room's key holds a part for each room that may run for it. -/
abbrev Parts (p : Room → Room → Prop) (V : Room → Type) : Type := Σ ρ, ∀ other : {other // p ρ other}, V other
theorem sameRuns (room : Place → Room) (next : Place → Place) : (fun ρ other => ∃ name bit, room name = ρ ∧ room (ranAt next name bit) = other) =
    fun ρ other => ∃ (name : Place × Fin 42) (bit : Bool), room name.1 = ρ ∧ room (ranAt (fun key => (next key.1, key.2)) name bit).1 = other :=
  funext₂ fun _ _ => propext ⟨fun ⟨name, bit, a, b⟩ => ⟨(name, 0), bit, a, by cases bit <;> exact b⟩, fun ⟨name, bit, a, b⟩ => ⟨name.1, bit, a, by cases bit <;> exact b⟩⟩
theorem sameOn (e : p = p') {f : Parts p V → γ} {g : Parts p' V → γ} (k : ∀ ρ parts, f ⟨ρ, parts⟩ = g ⟨ρ, fun other => parts ⟨other.1, e ▸ other.2⟩⟩) : f ≍ g := by
  subst e; exact heq_of_eq (funext fun x => k x.1 x.2)
theorem sameIf {c : Prop} {i : Decidable c} {t t' : c → γ} {e} (k : ∀ h, t h = t' h) : @dite _ c i t e = @dite _ c i t' e := congrArg (@dite _ c i · e) (funext k)
def indexer (p : Room → Room → Prop) (base : OracleAlgorithm 256 X) (c : X → C) (u : X → ∀ ρ, P ρ × V ρ) : OracleAlgorithm 256 (Option (C × (Room → Parts p P × Parts p V))) :=
  base.bind fun x => .pure (.some (c x, fun ρ => (⟨ρ, fun other => (u x other).1⟩, ⟨ρ, fun other => (u x other).2⟩)))
theorem sameIndexer (e : p = p') {base : OracleAlgorithm 256 X} {c : X → C} {u : X → ∀ ρ, P ρ × V ρ} {a b} (x : a = indexer p base c u) (y : b = indexer p' base c u) : a ≍ b := by subst e x y; rfl
end
end Proof
namespace Proof
section
open Keyed Keyed.InBatches
open CommitAndProve.Preprocessing.Proof (bind_assoc pure_bind)
variable {K : Keyed.Kits} {Y : K.Outers} {Rm : K.Kit → Type} {r : ∀ place : Y.seals.Place, Rm place.1} {X : Type} (base : DeterministicOracleAlgorithm X) (at' : X → Y.seals.Place → Paths.Indexed Y.Tag) (home : (Σ kit, Rm kit) → Y.seals.Place) (next : Y.seals.Place → Y.seals.Place)
  {allows Takes} {placing : Placing fun place => (⟨place.1, r place⟩ : Σ kit, Rm kit)} {other : Arch.Placing (fun place => (⟨place.1, r place⟩ : Σ kit, Rm kit)) Takes}
theorem sameKits {P P' model safeguards inner count R R'} (T : K.Steps) (S) : let key (name : Y.seals.Place × Fin 42) : Y.seals.Place × ℕ := (name.1, name.2)
    let A := InBatches.Kits.batched Y P id (base.bind fun x => .done (at' x)) model safeguards inner count; let B := T.ownNamed Y P' key (base.bind fun x => .done fun name => at' x name.1) model safeguards S
    ∀ (a : A.batching.Try R) (b : Try R' B.argument), SameByKey ((A.inOrder a next).moved (placing.seats allows) (RoomKeys.triedInBatches a next
        ⟨fun _ => Paths.Indexed Y.Tag, fun ρ => OwnSeal Y ρ.1, fun keys ρ => ((keys.2 (home ρ)).1.2, (keys.2 (home ρ)).2.1.2, (keys.1.1.2 ρ.1).1, (keys.1.2.2 ρ.1).1), fun place index => ((place, 0), index), fun place mine => ⟨((place, 0), mine.1), mine.2⟩⟩))
      ((B.inOrder b fun name => (next name.1, name.2)).moved (other.moves allows) (RoomKeys.tried (A := B.argument)
        ⟨fun _ => Paths.Indexed Y.Tag, fun ρ => OwnSeal Y ρ.1, fun keys ρ => ((keys.2 (home ρ, 0)).1.2, (keys.2 (home ρ, 0)).2.1.2, (keys.1.1.2 ρ.1).1, (keys.1.2.2 ρ.1).1), fun name index => (key name, index), fun name mine => ⟨(key name, mine.1), mine.2⟩⟩ b _)) := by
  intro key A B a b
  have e := sameRuns (fun place => (⟨place.1, r place⟩ : Σ kit, Rm kit)) next
  refine ⟨⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, .rfl, .rfl, .rfl, .rfl⟩, .rfl, .rfl, ?_, .rfl, ?_⟩
  · exact congrArg (fun p => _ × ((Σ kit, Rm kit) → Parts p (fun _ => Paths.Indexed Y.Tag) × Parts p fun ρ => OwnSeal Y ρ.1)) e
  · exact congrArg (Parts · fun ρ => OwnSeal Y ρ.1) e
  · let own := Once.both base Y.make; let k (x : X × Y.Made) := InBatches.Kits.Proof.ownKeys Y P id (base.bind fun x => .done (at' x)) (at' x.1, x.2)
    refine sameIndexer e (base := Indexed.reading endRule own) (c := fun x => (k x).1) (u := fun x ρ => (((k x).2 (home ρ)).1.2, ((k x).2 (home ρ)).2.1.2, ((k x).1.1.2 ρ.1).1, ((k x).1.2.2 ρ.1).1)) ?_ ?_
    all_goals simp only [A, B, own, indexer, BatchedByKey.moved, NamedByKey.moved, Moves.argument, BatchedByKey.inOrder, NamedByKey.inOrder, Batching.Try.argument, Try.argument, Batching.argument, InBatches.Kits.batched, InBatches.Kits.own, Keyed.Kits.Steps.ownNamed, Keyed.Kits.Steps.own,
      Keyed.Kits.Outers.Own.argument, CommitKeys.argument, Keyed.Kits.Seals.argumentBy, Keyed.Kits.Outers.ahead, Once.both, Once.Proof.reading_bind, bind_assoc, pure_bind]
    all_goals rfl
  · refine sameOn e fun ρ parts => ?_
    funext c c' x ⟨place, bit, π⟩; refine sameIf fun h => ?_
    obtain ⟨⟨⟩, _⟩ := h; cases bit <;> rfl
  · refine sameOn e fun ρ parts => ?_
    funext c c' l x ⟨place, bit, π⟩; refine sameIf fun h => ?_
    obtain ⟨⟨⟩, _⟩ := h; cases bit <;> rfl
theorem sameKitsFromKeys (U : InBatches.Kits.Steps K) {P P' model safeguards inner count R R'} (T : K.Steps) (S) : let key (name : Y.seals.Place × Fin 42) : Y.seals.Place × ℕ := (name.1, name.2)
    let A := U.batched Y P id (base.bind fun x => .done (at' x)) model safeguards inner count; let B := T.ownNamed Y P' key (base.bind fun x => .done fun name => at' x name.1) model safeguards S
    ∀ (a : A.batching.Try R) (b : Try R' B.argument), SameByKey ((A.inOrder a next).moved (placing.seats allows) (RoomKeys.triedInBatches a next
        ⟨fun _ => Paths.Indexed Y.Tag, fun ρ => OwnSeal Y ρ.1, fun keys ρ => ((keys.2 (home ρ)).1.2, (keys.2 (home ρ)).2.1.2, (keys.1.1.2 ρ.1).1, (keys.1.2.2 ρ.1).1), fun place index => ((place, 0), index), fun place mine => ⟨((place, 0), mine.1), mine.2⟩⟩))
      ((B.inOrder b fun name => (next name.1, name.2)).moved (other.moves allows) (RoomKeys.tried (A := B.argument)
        ⟨fun _ => Paths.Indexed Y.Tag, fun ρ => OwnSeal Y ρ.1, fun keys ρ => ((keys.2 (home ρ, 0)).1.2, (keys.2 (home ρ, 0)).2.1.2, (keys.1.1.2 ρ.1).1, (keys.1.2.2 ρ.1).1), fun name index => (key name, index), fun name mine => ⟨(key name, mine.1), mine.2⟩⟩ b _)) := by
  intro key A B a b
  have e := sameRuns (fun place => (⟨place.1, r place⟩ : Σ kit, Rm kit)) next
  refine ⟨⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, .rfl, .rfl, .rfl, .rfl⟩, .rfl, .rfl, ?_, .rfl, ?_⟩
  · exact congrArg (fun p => _ × ((Σ kit, Rm kit) → Parts p (fun _ => Paths.Indexed Y.Tag) × Parts p fun ρ => OwnSeal Y ρ.1)) e
  · exact congrArg (Parts · fun ρ => OwnSeal Y ρ.1) e
  · let own := Once.both base Y.make; let k (x : X × Y.Made) := InBatches.Kits.Proof.ownKeys Y P id (base.bind fun x => .done (at' x)) (at' x.1, x.2)
    refine sameIndexer e (base := Indexed.reading endRule own) (c := fun x => (k x).1) (u := fun x ρ => (((k x).2 (home ρ)).1.2, ((k x).2 (home ρ)).2.1.2, ((k x).1.1.2 ρ.1).1, ((k x).1.2.2 ρ.1).1)) ?_ ?_
    all_goals simp only [A, B, own, indexer, BatchedByKey.moved, NamedByKey.moved, Moves.argument, BatchedByKey.inOrder, NamedByKey.inOrder, Batching.Try.argument, Try.argument, Batching.argument, InBatches.Kits.Steps.batched, InBatches.Kits.Steps.own, Keyed.Kits.Steps.ownNamed, Keyed.Kits.Steps.own,
      Keyed.Kits.Outers.Own.argument, CommitKeys.argument, Keyed.Kits.Seals.argumentBy, Keyed.Kits.Outers.ahead, Once.both, Once.Proof.reading_bind, bind_assoc, pure_bind]
    all_goals rfl
  · refine sameOn e fun ρ parts => ?_
    funext c c' x ⟨place, bit, π⟩; refine sameIf fun h => ?_
    obtain ⟨⟨⟩, _⟩ := h; cases bit <;> rfl
  · refine sameOn e fun ρ parts => ?_
    funext c c' l x ⟨place, bit, π⟩; refine sameIf fun h => ?_
    obtain ⟨⟨⟩, _⟩ := h; cases bit <;> rfl
theorem sameRoot {Q : K.Root} (U : InBatches.Rooted.Steps Q) (compare : Keyed.Kits.Root.Twinned Y) {P P' rows safeguards inner count R R' key S I I'} (z : key = fun name : Y.seals.Place × Fin 42 => (name.1, name.2.1))
    (x : I = base.bind fun x => .done (at' x)) (y : I' = base.bind fun x => .done fun name => at' x name.1) :
    let A := InBatches.Rooted.batched U compare P id I rows safeguards inner count; let N := Keyed.Kits.Root.pinnedByKit compare P' key I' rows safeguards S
    ∀ T, let B := N.provedBy T; ∀ (a : A.batching.Try R) (b : Try R' B.argument), SameByKey ((A.inOrder a next).moved (placing.seats allows) (RoomKeys.triedInBatches a next
        ⟨fun _ => Paths.Indexed Y.Tag, fun ρ => OwnSeal Y ρ.1 × Y.Tag × Bytes, fun keys ρ => ((keys.2 (home ρ)).1.2.2, ((keys.2 (home ρ)).2.1.1.2, keys.1.1.2.1 ρ.1, keys.1.2.2 ρ.1), keys.1.1.2.2 ρ.1),
          fun place index => (place, (place, 0), index), fun place mine => (⟨((place, 0), mine.1.1), mine.1.2⟩, mine.2)⟩))
      ((B.inOrder b fun name => (next name.1, name.2)).moved (other.moves allows) (RoomKeys.tried (A := B.argument)
        ⟨fun _ => Paths.Indexed Y.Tag, fun ρ => OwnSeal Y ρ.1 × Y.Tag × Bytes, fun keys ρ => ((keys.2 (home ρ, 0)).1.2.2, ((keys.2 (home ρ, 0)).2.1.1.2, keys.1.1.2.1 ρ.1, keys.1.2.2 ρ.1), keys.1.1.2.2 ρ.1),
          fun name index => (name, key name, index), fun name mine => (⟨((name.1, name.2), mine.1.1), mine.1.2⟩, mine.2)⟩ b _)) := by
  subst z x y; intro A N T B a b
  have e := sameRuns (fun place => (⟨place.1, r place⟩ : Σ kit, Rm kit)) next
  refine ⟨⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, .rfl, .rfl, .rfl, .rfl⟩, .rfl, .rfl, ?_, .rfl, ?_⟩
  · exact congrArg (fun p => _ × ((Σ kit, Rm kit) → Parts p (fun _ => Paths.Indexed Y.Tag) × Parts p fun ρ => OwnSeal Y ρ.1 × Y.Tag × Bytes)) e
  · exact congrArg (Parts · fun ρ => OwnSeal Y ρ.1 × Y.Tag × Bytes) e
  · let own := Once.both base Y.make; let k (x : X × Y.Made) := InBatches.Rooted.Proof.ownKeys U compare P id (base.bind fun x => .done (at' x)) (at' x.1, x.2)
    refine sameIndexer e (base := Indexed.reading endRule own) (c := fun x => (k x).1) (u := fun x ρ => (((k x).2 (home ρ)).1.2.2, (((k x).2 (home ρ)).2.1.1.2, (k x).1.1.2.1 ρ.1, (k x).1.2.2 ρ.1), (k x).1.1.2.2 ρ.1)) ?_ ?_
    all_goals simp only [A, B, N, own, indexer, BatchedByKey.moved, NamedByKey.moved, Moves.argument, BatchedByKey.inOrder, NamedByKey.inOrder, Batching.Try.argument, Try.argument, Batching.argument, InBatches.Rooted.batched, InBatches.Rooted.own, NamedByKey.provedBy, Prover.argument,
      Keyed.Kits.Root.pinnedByKit, Pins.argument, CommitKeys.argument, Keyed.Kits.Root.sealedBy, Keyed.Kits.Root.ahead, Once.both, Once.Proof.reading_bind, bind_assoc, pure_bind]
    all_goals rfl
  · refine sameOn e fun ρ parts => ?_
    funext c c' x ⟨place, bit, π⟩; refine sameIf fun h => ?_
    obtain ⟨⟨⟩, _⟩ := h; cases bit <;> rfl
  · refine sameOn e fun ρ parts => ?_
    funext c c' l x ⟨place, bit, π⟩; refine sameIf fun h => ?_
    obtain ⟨⟨⟩, _⟩ := h; cases bit <;> rfl
end
end Proof
variable [Lifetime] {copies : ℕ} {order : Order}
/-- **Keys and a client's check are those of KL/ArchRequestTop for kits that share a commitment**, with fresh draws and with draws from keys. -/
theorem sameVerifier_forSharedCommitments {seatings kept kept'} (other : Keyed.Joined.WithKeys.Provider copies seatings order kept') {pp : Keyed.OwnCounts.PublicParameters} (passes : pp.Passes copies) (placings placing) :
    (∀ provider : Keyed.InBatches.Joined.Provider copies order kept, Proof.SameByKey (Shared.keyed (Shared.fresh provider) placings passes) (Arch.Shared.keyed other passes placing)) ∧
    ∀ provider : Keyed.InBatches.Joined.WithKeys.Provider copies order kept, Proof.SameByKey (Shared.keyed (Shared.fromKeys provider) placings passes) (Arch.Shared.keyed other passes placing) :=
  ⟨fun _ => Proof.sameKits (Y := Keyed.Beside.outers passes.beside) (Rm := fun kit => (pp.kit kit).Room) _ (fun (made : List (ℕ → Paths.Indexed Tag)) place => made.getD place.1 _ place.2.1) (fun ρ => (Arch.Shared.home passes ρ).1) (Keyed.InBatches.Joined.tried order) _ _ _ _,
    fun _ => Proof.sameKitsFromKeys (Y := Keyed.Beside.outers passes.beside) (Rm := fun kit => (pp.kit kit).Room) _ (fun (made : List (ℕ → Paths.Indexed Tag)) place => made.getD place.1 _ place.2.1) (fun ρ => (Arch.Shared.home passes ρ).1) (Keyed.InBatches.Joined.tried order) _ _ _ _ _⟩
/-- **The same under a pinned root**, with fresh draws and with any key schedule. -/
theorem sameVerifier_underAPinnedRoot {seatings kept kept'} (other : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept') {pp : Keyed.OwnRoot.PublicParameters} (passes : pp.Passes copies) (placings : Rooted.Placings copies) (placing)
    (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) : Proof.SameByKey (Rooted.keyed provider placings passes) (Arch.Rooted.keyed other passes placing) :=
  let T := passes.tree; let run := provider.runs pp passes; let run' := other.runs pp passes
  Proof.sameRoot (Y := Keyed.Beside.outers T.beside) (Rm := fun kit => (pp.kits.kit kit).Room) (r := (·.2.1)) ((List.finRange _).mapM fun kit => Keyed.Indexed.Rooms.index (T.beside.sets kit) (Key := ℕ) (.ofNat _))
    (fun made place => made.getD place.1 (fun _ => ⟨someTag, [], fun _ => [], ⟨[], fun _ => []⟩⟩) place.2.1) (fun ρ => (Arch.Rooted.home passes ρ).1) (Keyed.InBatches.Joined.tried order (pp := pp.kits)) (allows := fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) (placing := placings pp passes) (other := placing) (Q := T.rooted)
    (run.steps (provider.keys pp passes)) T.under.twinOnce (P := run.providers) (P' := run'.providers) (rows := T.extractor) (safeguards := Keyed.Beside.someSafeguards T.beside) (inner := Keyed.Ring.slotsInner passes.standIn) (count := Lifetime.turns) (key := pp.kits.key)
    (S := Keyed.Kits.Root.seatedByKit _ _ (Keyed.Ring.slotsInner passes.standIn) ((seatings pp.kits).on (Keyed.Beside.untagged T.beside)) Lifetime.turns)
    (I := Keyed.Beside.index T.beside (Keyed.Beside.roomOf (Keyed.InBatches.Kits.zero id))) (I' := Keyed.Beside.index T.beside (Keyed.Beside.roomOf pp.kits.key)) rfl rfl rfl
    (run'.prover (other.keys pp passes) pp.kits.key passes.standIn) (provider.attempt pp passes) (other.attempt pp passes)
end KL.Arch.InBatches
