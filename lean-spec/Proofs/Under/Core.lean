-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Prover.Main
import Proofs.Serves.Files
import Proofs.Under.Names
import Proofs.Under.Sides

/-! The page's provers, under any frames, write the implementation's files behind its first step, and these pass. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Under
open Statements Proofs.Prover Proofs.Witnesses Proofs.Batch Proofs.Serves Proofs.Keyed Proofs.Iop Proofs.Framing HashCore.F128
open Proofs.Plans (tapesOf)
open Top (tapeOf)
open KL.Cards.Rooms (sideUnder renewalsUnder)
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {T : Tables files}

@[reducible] def vary {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) (b : files.rooms.Seal) (I I' : Option PublicIndex) (l : List PublicIndex) : HolographicProtocol := let P := files.iop
  { P with
    weights := { P.weights with label := b.frame, proofLabel := b.oneTime, index := I }
    safeguard := { P.safeguard with label := b.safeguardFrame, proofLabel := b.safeguardOneTime, index := I' }
    describe p := (b.batch p.1, (P.describe p).2), indices := l }

/-- The protocol of the files under the frames of these bytes. -/
structure Variant {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) where
  b : files.rooms.Seal
  (I I' : Option PublicIndex)
  l : List PublicIndex
  batch : ∀ p, (vary files b I I' l).index p = some (kernelIndex (files.rooms.setup p.1).kernel (files.placeEquiv p.1 p.2) (b.indexFrame p.1))
  model : I = files.iop.weights.index.map ({ · with label := (files.rooms.sealed b 0).onceFrame false })
  guard : I' = files.iop.safeguard.index.map ({ · with label := (files.rooms.sealed b 0).onceFrame true })

theorem own_frame (C : CommitmentFormat) {frame} (e : ∀ x ∈ C.index, x = frame) : C.encoding.index = C.encoding.index.map ({ · with label := frame }) := by
  show C.index.map _ = (C.index.map _).map _
  cases k : C.index; · rfl
  rw [← e _ k]; rfl

def Variant.own {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) : Variant files :=
  ⟨files.rooms.own, _, _, files.iop.indices, files.index_eq, own_frame (files.format false) fun _ k => (Option.map_eq_some_iff.1 k).elim fun _ k => k.2.symm,
    own_frame (files.format true) fun _ k => (Option.map_eq_some_iff.1 k).elim fun _ k => k.2.symm⟩

namespace Variant
variable (v : Variant files)
@[reducible] def iop : HolographicProtocol := vary files v.b v.I v.I' v.l
@[reducible] def provers (H : HonestProvers files.iop) : HonestProvers v.iop :=
  { H with
    modelCommitter w ρ ρ' := { H.modelCommitter w ρ ρ' with }
    safeguardCommitter secrets ρ ρ' := { H.safeguardCommitter secrets ρ ρ' with } }

variable (h : Hash)
abbrev made := roomsMade files.rooms v.b h
abbrev keys := v.iop.commitKeys (ruledHash h)
/-- The bytes with the tags, and the protocol that holds the indices of the commit proofs. -/
abbrev bytes := files.rooms.stamped v.b (v.made h)
abbrev direct := v.iop.direct (v.keys h)
abbrev names := (files.rooms.setup 0).names (v.b.at 0)

theorem sides : Sides v.iop ((files.rooms.setup 0).kernel.named v.names) (ruledHash h) (v.made h) := by
  have k := sides_named (files.kernel_passes 0) rfl (files.formedOnce 0).2.1 v.names (files.rooms.sealed v.b 0).onceFrame (files.weights_eq 0) (files.safeguard_eq 0)
  have a : v.iop.weights = _ := (congrArg (fun index => ({ v.iop.weights with index } : Encoding _)) v.model).trans (reformat_eq (files.format false) ..)
  have b : v.iop.safeguard = _ := (congrArg (fun index => ({ v.iop.safeguard with index } : Encoding _)) v.guard).trans (reformat_eq (files.format true) ..)
  exact byKernel% (sides_of (P := v.iop) (h := ruledHash h) (KL.Spun.formedOnceNamed v.names (files.formedOnce 0).2.1) k.1 k.2
    ⟨congrArg Encoding.indexer a, fun s => by rw [a]; exact s⟩ ⟨congrArg Encoding.indexer b, fun s => by rw [b]; exact s⟩ (files.randomString_eq 0))

theorem points {y} (e : y.bound = (v.bytes h).oneTime ∧ y.guardBound = (v.bytes h).safeguardOneTime) : Points files y (v.keys h) := by
  have has g (a : (files.format g).index.isSome) : (files.rooms.setup 0).kernel.hasIndex g := by
    cases g <;> obtain ⟨_, k⟩ := Option.isSome_iff_exists.1 a <;> obtain ⟨_, k, -⟩ := Option.map_eq_some_iff.1 k <;> exact Option.isSome_of_eq_some (Option.filter_eq_some_iff.1 k).1
  rw [Points, e.1, e.2]
  exact ⟨(v.sides h).pointed (g := false) (has false) _, (v.sides h).pointed (g := true) (has true) _⟩

theorem names_describe (F : KL.Final.PublicFiles) (b : KL.Final.Seal) (y) :
    (F.names b).describe y = b.batch ++ (F.kernel.describe y).drop F.schedules.describe.length := by
  obtain ⟨F, _, _ | _⟩ := F
  · exact ((congrArg (b.batch ++ ·) (List.drop_length (l := F.schedules.describe))).trans (List.append_nil _)).symm
  · exact (congrArg (b.batch ++ ·) (List.drop_left (l₁ := F.schedules.describe))).symm

variable (p : files.iop.BatchLayout)

theorem held (tag) : (v.direct h).held.BatchMatches (p, tag)
    (((files.rooms.setup p.1).modesUnder ((v.bytes h).at p.1)).batch (files.placeEquiv p.1 p.2, tag)) outcomeOf := by
  refine { files.heldMatches p tag with
    configuration := ?_
    rounds string options data data' := byKernel% ((files.sameIndexed p).held_rounds (v.b.batch p.1).length (v.batch p) tag (FlashProve.Iop.isSecond options) string data.1 data'.1) }
  show List.take _ (((files.rooms.setup p.1).names _).describe _) ++ _ ++ List.drop _ (((files.rooms.setup p.1).names _).describe _) = _
  erw [names_describe, List.take_left, List.drop_left, ← files.describe_eq p.1 p.2, List.drop_left]
  simp [HolographicProtocol.batchHeader]; rfl

theorem seals : (v.direct h).Seals p (files.placementEquiv p) (files.rooms.modesUnder (v.bytes h)) (files.rooms.sealingUnder (v.bytes h)) :=
  have m := (v.sides h).matches
  byKernel% (HolographicProtocol.Seals.mk (P := v.direct h) (p := p) (mode := files.placementEquiv p) (files.rooms.setup 0).protocols.randomString _ _ _ _
    (files.rooms.modesUnder (v.bytes h)).batch (byKernel% (files.rooms.sealingUnder (v.bytes h))) (fun _ => outcomeOf) _ (v.batch p) (files.randomString_eq 0).symm
    m.1.1 m.1.2 m.2.1 m.2.2 (v.held h p) (fun _ _ => ⟨by by_kernel, by by_kernel, by by_kernel⟩)
    (fun tag _ point s options a b => byKernel% ((files.sameIndexed p).rounds_eq (v.b.batch p.1).length tag point (FlashProve.Iop.isSecond options) s a.1 b.1))
    fun h' tag sealed => byKernel% ((files.sameIndexed p).take_iff (P := v.iop) (frame := v.b.indexFrame p.1) (files.randomString_shared p.1).symm h' tag sealed))

omit p
theorem sealed_rooms (accepted : Accepted files contents) :
    Sealed (P := v.direct h) (files.rooms.sealingUnder (v.bytes h)) (files.rooms.indexingUnder (v.bytes h)) files.placementEquiv := by
  refine ⟨v.seals h, fun h' p => ?_, fun p => some_slots (accepted.sane p.1)⟩
  have k := (files.sameIndexed p).indexer_eq (v.batch p) (files.randomString_shared p.1).symm h' (KL.Final.Proof.facts (files.rooms.setup p.1)).2.1.some
  have e : (files.rooms.indexingUnder (v.bytes h)).at ((files.rooms.indexingUnder (v.bytes h)).run.evaluate h') (files.placementEquiv p) =
      (((files.rooms.setup p.1).kernel.indexer (v.b.indexFrame p.1) (KL.Final.Proof.facts (files.rooms.setup p.1)).2.1.some).evaluate h') := by
    simp only [KL.Final.Rooms.indexingUnder, FlashProve.Compiler.evaluate_mapM, List.getD_eq_getElem?_getD, List.getElem?_map]
    erw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact p.1.2)]
    simp only [List.getElem_finRange]; rfl
  exact ⟨KL.Final.Rooms.Keyed.Proof.honestAll _ files.roomsFormed .., e ▸ k.1, e ▸ k.2⟩

theorem sealed_one (one : files.last = 0) (accepted : Accepted files contents) :
    Sealed (P := v.direct h) ((files.rooms.setup 0).sealingUnder ((v.bytes h).at 0)) ((files.rooms.setup 0).indexingUnder ((v.bytes h).at 0)) (onlyPlaces one) := by
  refine ⟨fun ⟨i, p⟩ => ?_, fun h' ⟨i, p⟩ => ?_, fun p => some_slots (accepted.sane p.1)⟩ <;> obtain rfl := files.room_eq_zero i one
  · have m := (v.sides h).matches
    exact byKernel% (HolographicProtocol.Seals.mk (P := v.direct h) (p := ⟨0, p⟩) (mode := files.placeEquiv 0 p) (files.rooms.setup 0).protocols.randomString _ _ _ _
      ((files.rooms.setup 0).modesUnder ((v.bytes h).at 0)).batch (byKernel% ((files.rooms.setup 0).sealingUnder ((v.bytes h).at 0))) (fun _ => outcomeOf) _ (v.batch ⟨0, p⟩) (files.randomString_eq 0).symm
      m.1.1 m.1.2 m.2.1 m.2.2 (v.held h ⟨0, p⟩) (fun _ _ => ⟨by by_kernel, by by_kernel, by by_kernel⟩)
      (fun tag _ point s options a b => byKernel% ((files.sameIndexed ⟨0, p⟩).rounds_eq (v.b.batch 0).length tag point (FlashProve.Iop.isSecond options) s a.1 b.1))
      fun h' tag sealed => byKernel% ((files.sameIndexed ⟨0, p⟩).take_iff (P := v.iop) (frame := v.b.indexFrame 0) (files.randomString_shared 0).symm h' tag sealed))
  have k := (files.sameIndexed ⟨0, p⟩).indexer_eq (v.batch ⟨0, p⟩) (files.randomString_shared 0).symm h' (KL.Final.Proof.facts (files.rooms.setup 0)).2.1.some
  exact ⟨KL.Spun.honestAt _ _ (files.roomsFormed 0).1 .., byKernel% k.1, byKernel% k.2⟩

theorem pasting_rooms : Pasting v.iop (roomsMore files.rooms v.b (v.made h)) (ruledHash h) := byKernel% ((v.sides h).pasting (fun _ => []) 0 [])
theorem pasting_one : Pasting v.iop (oneMore (files.rooms.setup 0) (v.b.at 0) (v.made h)) (ruledHash h) := byKernel% ((v.sides h).pasting (fun _ => []) 0 [])
end Variant

theorem writes_named {I : Type} {C : KL.Troupe p128 I} (y) {L K w b n g ε} (r : C.Steady w b n g ε) (r' : (C.atLink L K).Steady w b n g ε) (first blank) (x : C.Secrets) :
    let D := C.named y; let side := D.dressed first blank (fun _ => True) (2 ^ 26); let later := D.later L first blank (fun _ => True) (2 ^ 26)
    WritesFirst side later x (D.right x) (D.Met x) ∧ WritesAfter side later x (D.right x) (D.Met x) :=
  ⟨troupe_writesFirst _ _ _ _ _ (r.named _) _, troupe_writesAfter _ _ _ _ _ (r.named _) (r'.namedLink _) _⟩

variable (v : Variant files) (O : files.OutputsAgree) (V : files.VerdictsAgree) [files.Faithful]
include O V

section staff
variable {batches} {staff : files.rooms.Staff} (of : OfStaff contents T batches staff)
  (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts))
include of admitted

omit O V of admitted in
theorem staff_matches (h : Hash) (blank) (m : (v.direct h).held.BatchLayout) : let C := staff.tagged.best.named (files.rooms.namesTagged (v.bytes h))
    (v.direct h).held.Matches m ⟨C.firstAt (taggedPlaces files m), (C.later staff.links staff.someTagged blank (fun _ => True) (2 ^ 26)).links (taggedPlaces files m)⟩ :=
  byKernel% ((congrArg ((v.direct h).held.Matches m) (KL.Final.Rooms.Keyed.Proof.linkedUnder (v.bytes h) staff blank (2 ^ 26) (taggedPlaces files m))).mpr (byKernel% ((v.seals h m.1).held m.2)))

theorem staff_held (alone classes secrets blank h h') (a : (Bool → RandomTape) × Salts) (r : staff.troupe.S.Both staff.troupe.H × Salts)
    (e : a.1 = tapesOf r.1) (near : Writer.Near (2 ^ 26) a.2 r.2) : let y := files.rooms.namesTagged (v.bytes h)
    let H := ((v.provers (T.provers contents alone classes)).direct (v.keys h)).held; let side := (sideUnder staff.tagged staff.someTagged blank y).toStrategies
    Prover.Serving (T := (staff.tagged.best.named y).dressedTypes) H secrets (taggedPlaces files) (batches secrets ·.1) (src secrets) side h' a.1 none ((H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h')) r ∧
      Prover.Renewing (T := (staff.tagged.best.named y).dressedTypes) H secrets (taggedPlaces files) (batches secrets ·.1) (src secrets) side
        (renewalsUnder staff.tagged staff.links staff.someTagged blank y) h' a.1 a.2 r := by
  obtain rfl := of.plans
  have accepted := accepted_of_rooms (files := files) staff.accepted
  have c := copies_first accepted staff.meets of.once secrets
  let y := files.rooms.namesTagged (v.bytes h)
  have toils i s : (staff.tagged.best.room i).toils s 32 := by
    show (staff.troupe.best.room i).toils s 32
    rw [show staff.troupe.best.room i = _ from KL.Final.Rooms.Proof.room_eq files.rooms i]
    exact room_toils accepted i s
  have pts := v.points h (y := ⟨y.bound, y.guardBound, y.frame, y.guardFrame, (files.rooms.setup 0).kernel.describe⟩) ⟨rfl, rfl⟩
  exact byKernel% (troupe_matched (P := (v.direct h).held) (HP := ((v.provers (T.provers staff.plans alone classes)).direct (v.keys h)).held) (C := staff.tagged.best.named y) (x := src secrets) (secrets := secrets)
    (μ := taggedPlaces files) (Good := (batches secrets ·.1)) (tape := tapesOf) (link := tapesOf) (reel := tapeOf) (L := staff.links)
    ⟨(files.placementEquiv.symm staff.somePlaces, KL.someTag)⟩ (byKernel% (staff_matches v (staff := staff) h blank)) (fun i s => KL.Pair.toils_named y.bound y.guardBound (toils i s))
    (have k := (hands accepted staff.meets of.once (enough_page _) alone classes secrets pts).held;
      ⟨byKernel% k.1, k.2, k.3, fun a s => have c := k.4 a s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩, fun a s => have c := k.5 a s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩⟩)
    (have k := (linkHands accepted staff.meets of.once (staff.accepted.2 0).1 (enough_page _) alone classes secrets pts).held;
      ⟨byKernel% k.1, k.2, fun a b s => have c := k.3 a b s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩, fun a b s => have c := k.4 a b s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩⟩)
    (fun drawn => byKernel% (staff_batches O V of admitted alone classes secrets _ none drawn (c drawn)))
    (fun drawn fresh => byKernel% (staff_batches O V of admitted alone classes secrets (tapesOf drawn) (some (tapesOf fresh))
      ((files.rooms.setup 0).kernel.renewBoth (staff.planned 0) drawn fresh) fun s => (c fresh s).renew drawn)) staff.someTagged blank (fun _ => True) h' a r e near)

theorem staff_heldLinks (alone classes secrets blank h) : let y := files.rooms.namesTagged (v.bytes h); let side := sideUnder staff.tagged staff.someTagged blank y
    Prover.RealizesLinks ((v.provers (T.provers contents alone classes)).direct (v.keys h)).held secrets (T := (staff.tagged.best.named y).dressedTypes) (taggedPlaces files)
      (batches secrets ·.1) (src secrets) side.toStrategies side.sample (renewalsUnder staff.tagged staff.links staff.someTagged blank y) := fun h' => by
  have k := staff_held v O V of admitted alone classes secrets blank h h'
  obtain rfl := of.plans
  exact (Writer.salted_near (R := fun ρ r => ρ = tapesOf r) (tape' := FlashProve.Compiler.CodeToy.uniform _)
    (.of_map_left tapesOf ((Plans.run_sampleTape T _ alone classes h').trans (congrArg _ (Plans.run_uniform _ _).symm)) fun _ _ => rfl) le_rfl 32).mono
    fun a _ r _ d => k a r d.1 d.2.1

theorem staff_parts (secrets blank) (h : Hash) : let y := files.rooms.namesTagged (v.bytes h)
    let side := sideUnder staff.tagged staff.someTagged blank y; let later := renewalsUnder staff.tagged staff.links staff.someTagged blank y
    let x := src secrets; let C := staff.tagged.best.named y
    Agrees (P := (v.direct h).held) (T := C.dressedTypes) secrets (taggedPlaces files) (batches secrets ·.1) side later x (C.right x) (C.Met x) ∧
      WritesFirst side later x (C.right x) (C.Met x) ∧ WritesAfter side later x (C.right x) (C.Met x) :=
  have r := KL.Final.Keyed.Proof.steady files.roomsFormed staff
  have k := staff_claims O V secrets (fun _ _ => admitted _ _ _) staff (fun p texts g =>
    ⟨fun s => staff.troupe.tables s (files.placementEquiv p) (src secrets) (KL.System.texts (requestsFor texts)),
      of.met secrets p (requestsFor texts) (by rwa [texts_requestsFor])⟩) blank
  ⟨⟨byKernel% (staff_matches v (staff := staff) h blank), byKernel% k.some, byKernel% k.few, byKernel% k.admitted, byKernel% k.valid⟩,
    byKernel% (writes_named (C := staff.tagged.best) (files.rooms.namesTagged (v.bytes h)) r.1 r.2 staff.someTagged blank (src secrets))⟩

local notation "TYPES" h => KL.Troupe.dressedTypes (KL.Troupe.named (KL.Troupe.best (KL.Final.Rooms.Staff.tagged staff)) (KL.Final.Rooms.namesTagged (ParsedVerifierDescription.rooms files) (Variant.bytes v h)))

/-- At one draw. -/
theorem staff_matched (alone classes secrets blank h) (a : (Bool → RandomTape) × Salts) (r : staff.troupe.S.Both staff.troupe.H × Salts)
    (e : a.1 = tapesOf r.1) (near : Writer.Near (2 ^ 26) a.2 r.2) (full : FlashProve.Compiler.Salts.Full a.2 32) : let y := files.rooms.namesTagged (v.bytes h)
    let H := v.provers (T.provers contents alone classes); let side := sideUnder staff.tagged staff.someTagged blank y
    let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h)
    r ∈ (side.sample.run (ruledHash h)).support → ∃ l, let A := roomsAdding (P := v.iop) _ v.b files.placementEquiv h first.1.commitment l
      ServingBy (T := TYPES h) H secrets (batches secrets) (src secrets) A side.toStrategies h a.1 none first r l ∧
      Keyed.Renewing (T := TYPES h) H secrets (batches secrets) (src secrets) A side.toStrategies (renewalsUnder staff.tagged staff.links staff.someTagged blank y) h a.1 a.2 r := fun drawn =>
  have k := staff_parts v O V of admitted secrets blank h
  have S := v.sealed_rooms h (accepted_of_rooms staff.accepted)
  have held := staff_held v O V of admitted alone classes secrets blank h h a r e near
  ⟨_, (serving_first (T := TYPES h) (named := files.rooms.named) (v.pasting_rooms h) S k.1 k.2.1 full drawn held.1).1,
    renewing_first (T := TYPES h) (named := files.rooms.named) (v.pasting_rooms h) S k.1 k.2.2 full drawn held.1 held.2⟩

theorem staff_serves (alone classes secrets blank h) : let y := files.rooms.namesTagged (v.bytes h); let side := sideUnder staff.tagged staff.someTagged blank y
    RealizesLinksAt (T := TYPES h) (v.provers (T.provers contents alone classes)) secrets (batches secrets) (src secrets)
      (roomsAdding (P := v.iop) _ v.b files.placementEquiv h) side.toStrategies side.sample (renewalsUnder staff.tagged staff.links staff.someTagged blank y) h :=
  have k := staff_parts v O V of admitted secrets blank h
  realizesLinks_of_held (T := TYPES h) (named := files.rooms.named) (v.pasting_rooms h) (v.sealed_rooms h (accepted_of_rooms staff.accepted)) k.1
    (staff_heldLinks v O V of admitted alone classes secrets _ h) k.2.1 k.2.2

theorem staff_pass (alone classes secrets) : let H := v.provers (T.provers contents alone classes)
    BatchesPass H secrets (batches secrets) ∧ RenewalsPass H secrets (batches secrets) :=
  have k h := staff_parts v O V of admitted secrets staff.blank h
  have S h := v.sealed_rooms h (accepted_of_rooms staff.accepted)
  have real h := staff_heldLinks v O V of admitted alone classes secrets staff.blank h
  ⟨fun h => batchesPass_of_held (T := TYPES h) (named := files.rooms.named) (v.pasting_rooms h) (S h) (k h).1 (real h).realizes (k h).2.1,
    fun h => renewalsPass_of_held (T := TYPES h) (named := files.rooms.named) (v.pasting_rooms h) (S h) (k h).1 (real h) (k h).2.2⟩
end staff

section provider
variable {provider : KL.Final.Provider (files.rooms.setup 0)} (of : OfProvider contents T provider)
include of

abbrev Variant.kernel (h : Hash) := (files.rooms.setup 0).kernel.under ((files.rooms.setup 0).names ((v.bytes h).at 0)) (v.b.batch 0).length

omit O V in
theorem provider_fits (h) : SpunFits (P := (v.direct h).held) (v.kernel h) (2 ^ 26) fun m => (onlyPlaces of.one m.1, m.2) :=
  ⟨⟨(files.placementEquiv.symm ⟨0, provider.somePlaces⟩, KL.someTag)⟩,
    fun m => byKernel% (((v.sealed_one h of.one (accepted_of_one of.one (of.plans ▸ provider.accepted))).seals m.1).held m.2),
    fun ⟨⟨i, _⟩, _⟩ => by obtain rfl := files.room_eq_zero i of.one; rfl, enough_page _⟩

omit O V in
theorem begins_under (h) : let H := (contents 0).plans (files.contents 0).schedules.pair; let W := (provider.tables.named _).tagged (v.b.batch 0).length
    Begins (v.kernel h) H W ∧ (KL.Klv.honestLinks (files.contents 0).schedules (contents 0) →
      Begins (v.kernel h).atLink ((v.kernel h).after H ((contents 0).links (files.contents 0).schedules.pair)) (W.atLink _)) :=
  have k := begins_tagged of
  let y := (files.rooms.setup 0).names ((v.bytes h).at 0)
  ⟨byKernel% (begins_named k.1 ⟨y.bound, y.guardBound, y.frame, y.guardFrame, (v.kernel h).describe⟩ (V := (provider.tables.tagged _).named _) ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩),
    fun links => byKernel% (begins_named (k.2 links) ⟨y.bound, y.guardBound, y.frame, y.guardFrame, (v.kernel h).describe⟩ (V := ((provider.tables.tagged _).atLink _).named _) ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩)⟩

theorem provider_held (alone classes secrets h) : let side := namedProvers provider ((v.bytes h).at 0); let H := ((v.provers (T.provers contents alone classes)).direct (v.keys h)).held
    Prover.Realizes H secrets (T := (v.kernel h).dressedTypes provider.planned) (fun m => (onlyPlaces of.one m.1, m.2)) (fun m texts => files.iop.Admitted m.1 (requestsOf texts)) (src secrets)
      side.toStrategies side.sample ∧ (KL.Klv.honestLinks (files.contents 0).schedules (contents 0) →
    Prover.RealizesLinks H secrets (T := (v.kernel h).dressedTypes provider.planned) (fun m => (onlyPlaces of.one m.1, m.2)) (fun m texts => files.iop.Admitted m.1 (requestsOf texts)) (src secrets)
      side.toStrategies side.sample (namedRenewals provider ((v.bytes h).at 0))) := by
  have accepted : Accepted files contents := accepted_of_one of.one (of.plans ▸ provider.accepted)
  have meets := provider.meets
  rw [of.plans] at meets
  have c := copies_first accepted meets of.once secrets
  have pts := v.points h (y := (files.rooms.setup 0).names ((v.bytes h).at 0)) ⟨rfl, rfl⟩
  let H := ((v.provers (T.provers contents alone classes)).direct (v.keys h)).held
  have k := (hands accepted meets of.once (enough_page _) alone classes secrets pts).held.tagged (begins_under v of h).1
  have hands : Hands H secrets (v.kernel h) _ _ (src secrets) (2 ^ 26) tapesOf tapeOf :=
    ⟨k.1, k.2, k.3, fun a s => have c := k.4 a s; ⟨c.1, c.2, c.3, c.4⟩, fun a s => have c := k.5 a s; ⟨c.1, c.2, c.3, c.4⟩⟩
  have runs (ρ ρ' drawn c) : SpunBatches H secrets (v.kernel h) ((contents 0).plans (files.contents 0).schedules.pair) ((provider.tables.named _).tagged (v.b.batch 0).length) (src secrets) (2 ^ 26) tapeOf
      (fun m => (onlyPlaces of.one m.1, m.2)) (fun m texts => files.iop.Admitted m.1 (requestsOf texts)) ρ ρ' drawn :=
    byKernel% (provider_batches O V of (μ := onlyPlaces of.one) (fun _ => rfl) (enough_page _) alone classes secrets ρ ρ' drawn c)
  dsimp only [namedProvers, namedRenewals, KL.Final.Provider.taggedUnder, KL.Final.Provider.renewingUnder, KL.Spun.dressedTagged, KL.Spun.laterTagged]
  rw [KL.Final.Provider.planned, of.plans]
  refine ⟨spun_dressed (provider_fits v of h) hands (fun d => runs _ none d (c d)) _, fun links => ?_⟩
  have k := (linkHands accepted meets of.once links (enough_page _) alone classes secrets pts).held.tagged ((begins_under v of h).2 links)
  exact spun_links (provider_fits v of h) hands (fun d => runs _ none d (c d))
    ⟨k.1, k.2, fun a b s => have c := k.3 a b s; ⟨c.1, c.2, c.3, c.4⟩, fun a b s => have c := k.4 a b s; ⟨c.1, c.2, c.3, c.4⟩⟩
    (fun drawn fresh => runs _ (some _) _ fun s => (c fresh s).renew drawn) _

theorem provider_parts (secrets h) : let side := namedProvers provider ((v.bytes h).at 0); let later := namedRenewals provider ((v.bytes h).at 0); let x := src secrets
    let right mode := (v.kernel h).IsRight mode x.1.1 x.2.1; let admits := ((provider.tables.named _).tagged (v.b.batch 0).length : (v.kernel h).Witnesses).admits
    Agrees (P := (v.direct h).held) secrets (fun m => (onlyPlaces of.one m.1, m.2)) (fun m texts => files.iop.Admitted m.1 (requestsOf texts)) side later x right admits ∧
      WritesFirst side later x right admits ∧ (KL.Klv.honestLinks (files.contents 0).schedules (contents 0) → WritesAfter side later x right admits) := by
  have k := provider_claims O V secrets (Good := fun p texts => files.iop.Admitted p (requestsOf texts)) (fun _ _ => id) of.one provider (2 ^ 26) (μ := onlyPlaces of.one) (fun _ => rfl)
    (provider.somePlaces, KL.someTag)
  have F := KL.Spun.formedNamed ((files.rooms.setup 0).names ((v.bytes h).at 0)) (files.roomsFormed 0).1
  have a := ((KL.Final.Proof.plannedAll provider).1.named ((files.rooms.setup 0).names ((v.bytes h).at 0))).tagged (front := (v.b.batch 0).length) F.free (KL.Final.Keyed.Proof.plansFree provider)
  have c := KL.Spun.vouched_tagged (front := (v.b.batch 0).length) (vouched_named _) F.free F.none
  refine ⟨⟨(provider_fits v of h).same, k.some, k.few, k.admitted, k.valid⟩, spun_writesFirst _ _ _ c a.plans a.meets a.sizes.2 _, fun links => ?_⟩
  obtain ⟨⟨-, passes, -, light, -⟩, -⟩ := KL.Klv.links_plain (S := (files.rooms.setup 0).kernel) (KL.Final.Proof.planned provider) (of.plans ▸ links)
    rfl rfl rfl (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0
  exact spun_writesAfter _ _ _ c a.plans a.meets a.sizes.2 (KL.PairLinks.passes_named _ _ passes) (fun s => KL.Pair.toils_named _ _ (light s)) _

theorem provider_serves (alone classes secrets h) : let side := namedProvers provider ((v.bytes h).at 0)
    let H := v.provers (T.provers contents alone classes); let A := oneAdding (P := v.iop) _ (v.b.at 0) (onlyPlaces of.one) h
    RealizesAt H secrets (fun p texts => files.iop.Admitted p (requestsOf texts)) (src secrets) A side.toStrategies side.sample h ∧
    (KL.Klv.honestLinks (files.contents 0).schedules (contents 0) →
      RealizesLinksAt H secrets (fun p texts => files.iop.Admitted p (requestsOf texts)) (src secrets) A side.toStrategies side.sample (namedRenewals provider ((v.bytes h).at 0)) h) :=
  have k := provider_parts v O V of secrets h
  have S := v.sealed_one h of.one (accepted_of_one of.one (of.plans ▸ provider.accepted))
  have real := provider_held v O V of alone classes secrets h
  ⟨realizes_of_held (named := .refl _) (v.pasting_one h) S k.1 real.1 k.2.1, fun links => realizesLinks_of_held (named := .refl _) (v.pasting_one h) S k.1 (real.2 links) k.2.1 (k.2.2 links)⟩

theorem provider_pass (alone classes secrets) : let H := v.provers (T.provers contents alone classes)
    BatchesPass H secrets (admittedTexts files.iop.Admitted) ∧
      (KL.Klv.honestLinks (files.contents 0).schedules (contents 0) → RenewalsPass H secrets (admittedTexts files.iop.Admitted)) :=
  have k h := provider_parts v O V of secrets h
  have S h := v.sealed_one h of.one (accepted_of_one of.one (of.plans ▸ provider.accepted))
  have real h := provider_held v O V of alone classes secrets h
  ⟨fun h => batchesPass_of_held (named := .refl _) (v.pasting_one h) (S h) (k h).1 (real h).1 (k h).2.1,
    fun links h => renewalsPass_of_held (named := .refl _) (v.pasting_one h) (S h) (k h).1 ((real h).2 links) ((k h).2.2 links)⟩
end provider

end Proofs.Under
