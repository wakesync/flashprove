-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKeysSystem.lean: any family of setups on one pair of commitments (KL/FinalAnyKeysOnce) under other bytes in the places of digests. The text follows KL/SealedRooms, FinalKeyedSealedRooms, FinalOnceSealedSix and PickedKitsRoom. -/
import KL.PickedKitsRoom
import KL.OnceSchemeKeys
noncomputable section
namespace KL.Final.Keys
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open Keyed.Late.Any (Tagged place)
open scoped Classical
variable {Name : Type}
/-- The bytes that hold digests: shared ones, and those of each key. -/
structure Seal (keys : Keys Name) where
  (frame safeguardFrame oneTime safeguardOneTime : Bytes)
  (batch states indexFrame : Name → Bytes)
  onceFrames : Option (Bytes × Bytes) := none
variable (keys : Keys Name)
variable {keys} in
def Seal.at (bytes : keys.Seal) (key : Name) : Final.Seal := { bytes with batch := bytes.batch key, states := bytes.states key, indexFrame := bytes.indexFrame key }
abbrev sealed (bytes : keys.Seal) (key : Name) : PublicFiles := (keys.setup key).sealed (bytes.at key)
def names (bytes : keys.Seal) : Names keys.Places := ⟨bytes.oneTime, bytes.safeguardOneTime, bytes.frame, bytes.safeguardFrame, fun places => ((keys.setup places.1).names (bytes.at places.1)).describe places.2⟩
section
variable (N : ∀ key, Names (keys.setup key).Places) (n : Name → ℕ) (frame : Name → Bytes) (frames : Bool → Bytes)
def modesBy : Modes (keys.Places × Tag) keys.Weights keys.Safeguard ℕ := let S key := (keys.setup key).kernel
  { (S keys.base).modesAt (N keys.base) (n keys.base) with Name := ℕ, Proof := ProofFiles, batch m := ((S m.1.1).modesAt (N m.1.1) (n m.1.1)).batch (m.1.2, m.2) }
def sealingBy : Sealing (keys.modesBy N n) := let X key := (keys.setup key).kernel.sealingAt (N key) (n key) (frame key)
  { key m sealed := let own := (X m.1.1).key (m.1.2, m.2) sealed; ⟨own.name, own.shape, own.root, own.rounds⟩, take m := (X m.1.1).take (m.1.2, m.2), make places := (X places.1).make places.2 }
def outerBy : Outer (keys.modesBy N n) := let S := (keys.setup keys.base).kernel.named (N keys.base); let Y := (keys.setup keys.base).kernel.outerAt (N keys.base) (n keys.base) (frame keys.base) frames; let own (places : keys.Places) := (keys.setup places.1).kernel.ownLength
  { inner := keys.sealingBy N n frame, own m sealed := sealed.take (own m), once m := S.onceAtPacked (own m), take m := S.takePacked frames (own m)
    make := Y.make, pack _ sealed made := sealed ++ S.stampsOf made false ++ S.stampsOf made true, keys := Y.keys, direct := Y.direct }
end
variable (bytes : keys.Seal)
abbrev roomUnder (key : Name) := (keys.setup key).kernel.under ((keys.setup key).names (bytes.at key)) (bytes.batch key).length
abbrev modesUnder := keys.modesBy (fun key => (keys.setup key).names (bytes.at key)) fun key => (bytes.batch key).length
abbrev sealingUnder := keys.sealingBy (fun key => (keys.setup key).names (bytes.at key)) (fun key => (bytes.batch key).length) bytes.indexFrame
/-- **The verifier of the sealed keys.** -/
def outerUnder : Outer (keys.modesUnder bytes) := keys.outerBy (fun key => (keys.setup key).names (bytes.at key)) (fun key => (bytes.batch key).length) bytes.indexFrame (keys.sealed bytes keys.base).onceFrame
def namesTagged : Names (Tagged keys) := ⟨bytes.oneTime, bytes.safeguardOneTime, bytes.frame, bytes.safeguardFrame, fun m => (keys.roomUnder bytes m.1).describe m.2⟩
def stamped (made : Stamps) : keys.Seal := let tags := (keys.setup keys.base).kernel.tagsOf made
  { bytes with oneTime := bytes.oneTime ++ tags false, safeguardOneTime := bytes.safeguardOneTime ++ tags true }
variable {keys}
abbrev Staff.bareUnder (staff : keys.Staff) (bytes : keys.Seal) (budget : LinkBudget) (secrets : staff.troupe.Secrets) := Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank budget (keys.namesTagged bytes) secrets
namespace Under
open Final.Keyed.Proof Keys.Proof
open Rooms.Proof (linkedBy)
open KL.Picked
def modes : Modes (Tagged keys) keys.Weights keys.Safeguard ℕ := 
  { (keys.setup keys.base).modesUnder (bytes.at keys.base) with Name := ℕ, Proof := ProofFiles, batch m := ((keys.setup m.1).modesUnder (bytes.at m.1)).batch m.2 }
def part : Committed (modes bytes).Name keys.Safeguard := (keys.setup keys.base).partUnder (bytes.at keys.base)
def takes : Stamps → Check Unit := (keys.setup keys.base).takesUnder (bytes.at keys.base)
theorem onceUnder {α} (f : ∀ {P Q : _ → Prop}, Once (Subtype P) (Subtype Q) → α) (i) : f ((keys.setup i).sealedKernel (bytes.at i)).oneTime = f ((keys.setup keys.base).sealedKernel (bytes.at keys.base)).oneTime := by
  let C := (Keys.Proof.cast keys).named (keys.names bytes)
  have k {S S' : Spun p128} (e : S = S') {x x'} (u : x ≍ x') : f (S.named x).oneTime = f (S'.named x').oneTime := by cases e; cases u; rfl
  have a := (C.S.swap_once (C.shift i) ⟨(shares keys i).1, fun g l s => by have := (shares keys i).2 g l s; cases g <;> exact this⟩ (Pair.passes_named _ _ (Keys.Proof.passes keys))).1
  exact (k (room_eq keys i) (x := (keys.setup i).names (bytes.at i)) (x' := (keys.setup i).names (bytes.at i)) .rfl).symm.trans (congrArg f a)
theorem linkedUnder (staff : keys.Staff) (blank trees) (m : staff.tagged.Mode) : let C := staff.tagged.best.named (keys.namesTagged bytes)
    (⟨C.firstAt m, (C.later staff.links staff.someTagged blank (fun _ => True) trees).links m⟩ : LinkedProtocol _ _ _) = (keys.modesUnder bytes).linked (keys.named m) := by
  intro C
  have k {S S' : Spun p128} (e : S = S') {n x x'} (u : x ≍ x') : Spun.named (S.tagged n) x = Spun.named (S'.tagged n) x' := by cases e; cases u; rfl
  let N : Names ((keys.setup m.1).Places × Tag) := ⟨bytes.oneTime, bytes.safeguardOneTime, bytes.frame, bytes.safeguardFrame, (keys.roomUnder bytes m.1).describe⟩
  have room : C.room m.1 = keys.roomUnder bytes m.1 := k (own staff m.1) (n := keys.fronts m.1) (x := N) (x' := N) .rfl
  have b := Guarded.batch_congr room (m := m.2) (m' := m.2) .rfl
  have e : linkedBy C.S ((keys.roomUnder bytes m.1).strings.batch m.2) ((keys.roomUnder bytes m.1).spun.batch m.2) = (keys.modesUnder bytes).linked (keys.named m) := rfl
  exact (show _ = linkedBy C.S ((C.room m.1).strings.batch m.2) ((C.room m.1).spun.batch m.2) from rfl).trans ((congrArg₂ (linkedBy _) b.1 b.2).trans e)
theorem adoptedUnder {staff : keys.Staff} {s w} (routine : Routine staff s w) (budget) : Cards.Rooms.unruledUnder routine.tagged staff.links staff.someTagged (w, s) budget (keys.namesTagged bytes) (w, s) = (adopting routine).bareUnder bytes budget (w, s) :=
  (Cards.Rooms.adoptedUnder staff.tagged (keys.namesTagged bytes) (w, s) staff.links staff.someTagged routine.tables staff.tables (fun s m => routine.fill s ⟨m.1, m.2.1⟩) (w, s) (adopting routine).blank).1 budget
theorem batchUnder (formed : keys.FormedOnce) (cs) (π : keys.KeyedProof) : (keys.outerUnder bytes).batch cs π = ((keys.setup π.1.1.1).outerUnder (bytes.at π.1.1.1)).batch cs ((π.1.1.2, π.1.2), π.2) := by
  let i := π.1.1.1; let A := (keys.setup i).sealedKernel (bytes.at i); let S := keys.roomUnder bytes i; let m : S.Mode := (π.1.1.2, π.1.2); let K := ((keys.setup i).sealingUnder (bytes.at i)).key m (π.2.1.take A.ownLength)
  have same b y : (((keys.setup keys.base).sealedKernel (bytes.at keys.base)).halfAt b y).SameOnce (A.halfAt b y) := by
    have k := Keys.Once.Proof.shared keys keys.base i b y; have x := k.texts; simp only [Prod.mk.injEq] at x
    cases b <;> exact ⟨k.1, by simp only [Prod.mk.injEq]; exact ⟨x.1, x.2.1, x.2.2.1, rfl, rfl⟩, k.3, k.4, k.5⟩
  have e := Guarded.packed_same ((Final.Proof.checked (keys.accepted keys.base)).1.renamed ..) ((Final.Proof.checked (keys.accepted i)).1.renamed ..) (Spun.formedOnceNamed _ (formed.2 keys.base).1.2.1) (Spun.formedOnceNamed _ (formed.2 i).1.2.1) same A.ownLength (keys.sealed bytes keys.base).onceFrame
  have frames : (keys.sealed bytes i).onceFrame = (keys.sealed bytes keys.base).onceFrame := funext fun g => by
    have := congrFun (formed.2 i).2 g
    cases g <;> exact congrArg (bytes.onceFrames.elim · _) this
  have := onceUnder bytes (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch m) (O.layout fun _ => S.spun.batch m) ()
    (Paths.resolve P.toProtocol P.links (A.onceAtPacked A.ownLength π.2.1) cs π.2.2.1 π.2.2.2 >>= fun q => Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs q.1 q.2 : Check (Bytes × System.Outcome HashCore.F128.p128))) i
  simp only [Outer.batch, Outer.front, bind_assoc, outerUnder, outerBy]
  erw [e.1, e.2, ← frames]
  exact congrArg (fun x => _ >>= fun _ => _ >>= fun _ => x) this.symm
variable (made : Stamps)
theorem names_at (room) : (keys.setup room).names ((keys.stamped bytes made).at room) = ((keys.setup room).names (bytes.at room)).stamped ((keys.setup keys.base).kernel.tagsOf made) := (keys.setup room).names_stamped (bytes.at room) _
abbrev Keying (keys : Keys Name) : Type 1 := Σ M : Modes (Tagged keys) keys.Weights keys.Safeguard ℕ, Committed M.Name keys.Safeguard × Paths.Sealing (Keyed.Indexed.paired M (place keys))
/-- To hold the one-time indexes is to hash their tags. -/
theorem held_eq : let Y := keys.outerUnder bytes; let D := Y.direct made; let y := keys.stamped bytes made
    (⟨Paths.held (modes bytes) D, Paths.Direct.part (D true) (part bytes), Y.inner.held D⟩ : Keying keys) = ⟨modes y, part y, keys.sealingUnder y⟩ := by
  intro Y D y
  let S room := (keys.setup room).kernel; let x room := (keys.setup room).names (bytes.at room); let n room := (bytes.batch room).length; let tags := (S keys.base).tagsOf made
  let F (z : Names (S keys.base).Mode) (d : ∀ room, (S room).Mode → Bytes) : Keying keys := let M := (S keys.base).modesAt z (n keys.base); let N room : Names (S room).Mode := { x room with describe := d room }
    ⟨{ M with Name := ℕ, Proof := ProofFiles, batch m := ((S m.1).modesAt (N m.1) (n m.1)).batch m.2 }, Keyed.Once.partAt (S keys.base) z (n keys.base), (keys.sealingBy N n bytes.indexFrame).over M.model M.safeguard M.modelLink M.safeguardLink⟩
  have k (modes : Modes (Tagged keys) keys.Weights keys.Safeguard ℕ) (D) (X : Paths.Sealing (Keyed.Indexed.paired modes (place keys))) {a b c d p p'} (e : let H := Paths.held modes D; (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (a, b, c, d)) (e' : p = p') :
    (⟨Paths.held modes D, p, X.held D⟩ : Keying keys) = ⟨{ modes with model := a, safeguard := b, modelLink := c, safeguardLink := d }, p', X.over a b c d⟩ := by cases e; cases e'; rfl
  have d room : ((keys.setup room).names (y.at room)).describe = (x room).describe := (congrArg Names.describe (names_at bytes made room)).trans (Eq.refl (x room).describe)
  have e : (keys.setup keys.base).names (y.at keys.base) = (x keys.base).stamped tags := names_at bytes made keys.base
  have a := congr (congrArg F e) (funext d)
  have b : (⟨modes y, part y, keys.sealingUnder y⟩ : Keying keys) = F ((keys.setup keys.base).names (y.at keys.base)) (fun room => ((keys.setup room).names (y.at room)).describe) := by computes
  let M := (S keys.base).modesAt ((x keys.base).stamped tags) (n keys.base)
  have c := k (modes bytes) D Y.inner (a := M.model) (b := M.safeguard) (c := M.modelLink) (d := M.safeguardLink) (p := Paths.Direct.part (D true) (part bytes)) (p' := Keyed.Once.partAt (S keys.base) ((x keys.base).stamped tags) (n keys.base))
    (Spun.heldAt (x keys.base) (n keys.base) [] (fun _ => []) made) (Keyed.Once.Proof.heldParts (x := x keys.base) (n := n keys.base) made).2
  exact c.trans (.trans (by computes) (b.trans a).symm)
variable (formed : keys.FormedOnce)
include formed
theorem serves [Lifetime] {w s} (C : keys.Staff) (budget count) : let D := (keys.outerUnder bytes).direct made
    HoldsInEveryRun ((C.bareUnder (keys.stamped bytes made) budget (w, s)).underRule endRule) (Keyed.limits (C.tagged.Fits (w, s)) count) fun hash =>
      Keyed.Serves (Paths.held (modes bytes) D) (Paths.Direct.part (D true) (part bytes)) (fun m w => (keys.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (keys.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) budget w s (endRule.on hash) := by
  intro D
  let y := keys.stamped bytes made; let N := keys.namesTagged y; let B := C.tagged.best.named N
  have u := Final.Keys.Keyed.Proof.steady formed.1 C
  have checks hash : Keyed.ChecksAs (T := B.dressedTypes) (Cards.Rooms.renewalsUnder C.tagged C.links C.someTagged C.blank N) (modes y) hash :=
    Keyed.Once.Proof.checksBy (T := B.dressedTypes) (protocol := B.firstAt) (fun m => linkedUnder y C C.blank (2 ^ 26) m) hash
  have k := Cards.Rooms.servesUnder (J := C.links) (blank := C.blank) (budget := budget) C.someTagged N u.1 u.2 count (2 ^ 64) (2 ^ 64) (w, s)
  have := Keyed.serves_inRuns (T := B.dressedTypes) (modes := modes y) (part := part y) (Valid := fun m w => (keys.setup m.1).ValidOutput (Keys.Weights.at w m.1)) (IsVerdict := fun m w s => (keys.setup m.1).IsVerdict (Keys.Weights.at w m.1) (Keys.Safeguard.at s m.1))
    (Keyed.Once.Proof.onCopiesBy B C.links C.someTagged C.blank _ _ (w, s)) (fun _ => checks _) (fun _ _ _ v => ⟨v.1, v.2 _ rfl⟩)
    (fun m p o v => (Keys.Proof.relation_iff C w m.1 m.2.1 p o).2 v) (fun m p o v _ k => Keyed.Any.Proof.right C (y := m.2.1) k) k
  let G (z : Keying keys) := HoldsInEveryRun ((C.bareUnder y budget (w, s)).underRule endRule) (Keyed.limits (C.tagged.Fits (w, s)) count) fun hash =>
    Keyed.Serves z.1 z.2.1 (fun m w => (keys.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (keys.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) budget w s (endRule.on hash)
  have u : G ⟨modes y, part y, keys.sealingUnder y⟩ := this
  exact (congrArg G (held_eq bytes made)).mpr u
omit made
theorem honestOnce (h) : let Y := keys.outerUnder bytes; Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes bytes (Y.make.evaluate h)) = some () :=
  let A := keys.setup keys.base; have F := Spun.formedOnceNamed (A.names (bytes.at keys.base)) (formed.2 keys.base).1.2.1
  have k := Keyed.Once.Proof.honestAt (n := (bytes.batch keys.base).length) F (keys.sealed bytes keys.base).onceFrame (bytes.indexFrame keys.base) A.kernel.bareKinds id h
  ⟨⟨fun _ _ yes => F.packs _ h (Guarded.unseals_length yes), k.1.2, k.1.3⟩, k.2⟩
theorem quietMake : Quiet (keys.outerUnder bytes).make 4 (2 ^ 42) := Quiet.onceUnder (bytes.at keys.base) (formed.2 keys.base).1.2.1
theorem fewPaste (m : keys.Places × Tag) (sealed cs one kept word tree) : FewAlg (((keys.sealingUnder bytes).key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any := by
  have c := Final.Proof.checked (keys.accepted m.1.1)
  have := Keyed.Once.Proof.fewPasteAt (x := (keys.setup m.1.1).names (bytes.at m.1.1)) (n := (bytes.batch m.1.1).length) c.1.passes c.2.1 (formed.1 m.1.1).1 (bytes.indexFrame m.1.1) (m.1.2, m.2) sealed cs one kept word tree
  let S := keys.roomUnder bytes m.1.1; let K := ((keys.setup m.1.1).sealingUnder (bytes.at m.1.1)).key (m.1.2, m.2) sealed
  exact (congrArg (FewAlg · _ Any) (onceUnder bytes (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Paths.Key.paste (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs one kept word tree) m.1.1)).mp this
theorem fewHeld (made) (m : keys.Places × Tag) (sealed cs one kept word tree) : let Y := keys.outerUnder bytes; FewAlg (((Y.inner.held (Y.direct made)).key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any :=
  (congrArg (fun z : Keying keys => FewAlg ((z.2.2.key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any) (held_eq bytes made)).mpr (fewPaste (keys.stamped bytes made) formed ..)
theorem honest (h) (m : keys.Places) : (keys.sealingUnder bytes).Honest h (((keys.sealingUnder bytes).make m).evaluate h) m := by
  have k := Spun.honestAt ((keys.setup m.1).names (bytes.at m.1)) (bytes.batch m.1).length (formed.1 m.1).1 (bytes.indexFrame m.1) h m.2 m.2
  have one : ((keys.setup m.1).modesUnder (bytes.at m.1)).randomString = (keys.modesUnder bytes).randomString := Keys.Proof.once keys (·.pieces) m.1
  exact ⟨k.1, ⟨one ▸ k.2.1, one ▸ k.2.2, by show given ≠ indexWord; decide, by rintro _ ⟨⟩; show guardWord ≠ indexWord; decide⟩, k.3, k.4, k.5⟩
theorem fewMake (m : keys.Places) : FewAlg ((keys.sealingUnder bytes).make m) (2 ^ 48) Any := (Quiet.indexUnder (keys.accepted m.1) (bytes.at m.1) (formed.1 m.1).1 m.2).few
end Under
end KL.Final.Keys
