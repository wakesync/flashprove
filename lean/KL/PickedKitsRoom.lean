-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKitsRoom.lean: one kit under any bytes: its indexers, its provider at the one-time indexes, and what they ask. After KL/KeyedOnceKitsRoom and KL/OnceSchemeRooms. -/
import KL.PickedKitsSystem
noncomputable section
namespace KL.Picked.Kits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open Keyed (limits FirstSlot)
open Keyed.Indexed.Rooms (Tagged place)
theorem _root_.KL.Picked.Quiet.eachBy {α β : Type} {f : α → DeterministicOracleAlgorithm β} {c : α → ℕ} {l n} (k : ∀ a, Quiet (f a) (c a * l) (c a * n)) : ∀ list : List α, Quiet (list.mapM f) ((list.map c).sum * l) ((list.map c).sum * n)
  | [] => by rw [List.mapM_nil]; exact (Quiet.done []).mono (Nat.zero_le _) (Nat.zero_le _)
  | a :: list => by rw [List.mapM_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_mul]; exact (k a).bind fun _ => (Quiet.eachBy k list).map _
theorem _root_.KL.Picked.Quiet.all {l c} : ∀ {n} {α : Fin n → Type} {f : ∀ i, DeterministicOracleAlgorithm (α i)}, (∀ i, Quiet (f i) l c) → Quiet (DeterministicOracleAlgorithm.each f) (n * l) (n * c)
  | 0, _, _, _ => (Quiet.done _).mono (Nat.zero_le _) (Nat.zero_le _)
  | n + 1, _, _, k => ((k 0).bind fun _ => (Quiet.all fun i => k i.succ).map _).mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
theorem formed_sealed {files : PublicFiles} (bytes) (formed : files.Formed) : (files.sealed bytes).Formed := (congrArg (fun S : Spun p128 => S.Formed) (files.sealedKernel_eq bytes)).mp (Spun.formedNamed (files.names bytes) formed)
section
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (bytes : rooms.Seal) (made : Stamps)
theorem names_at (room) : (rooms.setup room).names ((rooms.stamped bytes made).at room) = ((rooms.setup room).names (bytes.at room)).stamped ((rooms.setup 0).kernel.tagsOf made) := (rooms.setup room).names_stamped (bytes.at room) _
abbrev Keying (rooms : Rooms kinds) : Type 1 := Σ M : Modes (Tagged rooms) rooms.Weights rooms.Safeguard ℕ, Committed M.Name rooms.Safeguard × Paths.Sealing (Keyed.Indexed.paired M (place rooms))
/-- To hold the one-time indexes is to hash their tags. -/
theorem held_eq : let Y := rooms.outerUnder bytes; let D := Y.direct made; let y := rooms.stamped bytes made
    (⟨Paths.held (modes bytes) D, Paths.Direct.part (D true) (part bytes), Y.inner.held D⟩ : Keying rooms) = ⟨modes y, part y, rooms.sealingUnder y⟩ := by
  intro Y D y
  let S room := (rooms.setup room).kernel; let x room := (rooms.setup room).names (bytes.at room); let n room := (bytes.batch room).length; let tags := (S 0).tagsOf made
  let F (z : Names (S 0).Mode) (d : ∀ room, (S room).Mode → Bytes) : Keying rooms := let M := (S 0).modesAt z (n 0); let N room : Names (S room).Mode := { x room with describe := d room }
    ⟨{ M with Name := ℕ, Proof := ProofFiles, batch m := ((S m.1).modesAt (N m.1) (n m.1)).batch m.2 }, Keyed.Once.partAt (S 0) z (n 0), (rooms.sealingBy N n bytes.indexFrame).over M.model M.safeguard M.modelLink M.safeguardLink⟩
  have k (modes : Modes (Tagged rooms) rooms.Weights rooms.Safeguard ℕ) (D) (X : Paths.Sealing (Keyed.Indexed.paired modes (place rooms))) {a b c d p p'} (e : let H := Paths.held modes D; (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (a, b, c, d)) (e' : p = p') :
    (⟨Paths.held modes D, p, X.held D⟩ : Keying rooms) = ⟨{ modes with model := a, safeguard := b, modelLink := c, safeguardLink := d }, p', X.over a b c d⟩ := by cases e; cases e'; rfl
  have d room : ((rooms.setup room).names (y.at room)).describe = (x room).describe := (congrArg Names.describe (names_at bytes made room)).trans (Eq.refl (x room).describe)
  have e : (rooms.setup 0).names (y.at 0) = (x 0).stamped tags := names_at bytes made 0
  have a := congr (congrArg F e) (funext d)
  have b : (⟨modes y, part y, rooms.sealingUnder y⟩ : Keying rooms) = F ((rooms.setup 0).names (y.at 0)) (fun room => ((rooms.setup room).names (y.at room)).describe) := by computes
  let M := (S 0).modesAt ((x 0).stamped tags) (n 0)
  have c := k (modes bytes) D Y.inner (a := M.model) (b := M.safeguard) (c := M.modelLink) (d := M.safeguardLink) (p := Paths.Direct.part (D true) (part bytes)) (p' := Keyed.Once.partAt (S 0) ((x 0).stamped tags) (n 0))
    (Spun.heldAt (x 0) (n 0) [] (fun _ => []) made) (Keyed.Once.Proof.heldParts (x := x 0) (n := n 0) made).2
  exact c.trans (.trans (by computes) (b.trans a).symm)
variable (formed : rooms.FormedOnce)
include formed
theorem serves [Lifetime] {w s} (C : rooms.Staff) (budget count) : let D := (rooms.outerUnder bytes).direct made
    HoldsInEveryRun ((C.bareUnder (rooms.stamped bytes made) budget (w, s)).underRule endRule) (limits (C.tagged.Fits (w, s)) count) fun hash =>
      Keyed.Serves (Paths.held (modes bytes) D) (Paths.Direct.part (D true) (part bytes)) (fun m w => (rooms.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) budget w s (endRule.on hash) := by
  intro D
  let y := rooms.stamped bytes made; let N := rooms.namesTagged y; let B := C.tagged.best.named N
  have u := Final.Keyed.Proof.steady formed.1 C
  have checks hash : Keyed.ChecksAs (T := B.dressedTypes) (Cards.Rooms.renewalsUnder C.tagged C.links C.someTagged C.blank N) (modes y) hash :=
    Keyed.Once.Proof.checksBy (T := B.dressedTypes) (protocol := B.firstAt) (fun m => Rooms.Keyed.Proof.linkedUnder y C C.blank (2 ^ 26) m) hash
  have k := Cards.Rooms.servesUnder (J := C.links) (blank := C.blank) (budget := budget) C.someTagged N u.1 u.2 count (2 ^ 64) (2 ^ 64) (w, s)
  have := Keyed.serves_inRuns (T := B.dressedTypes) (modes := modes y) (part := part y) (Valid := fun m w => (rooms.setup m.1).ValidOutput (Rooms.Weights.at w m.1)) (IsVerdict := fun m w s => (rooms.setup m.1).IsVerdict (Rooms.Weights.at w m.1) (Rooms.Safeguard.at s m.1))
    (Keyed.Once.Proof.onCopiesBy B C.links C.someTagged C.blank _ _ (w, s)) (fun _ => checks _) (fun _ _ _ v => ⟨v.1, v.2 _ rfl⟩)
    (fun m p o v => (Rooms.Proof.relation_iff C w m.1 m.2.1 p o).2 v) (fun m p o v _ k => Keyed.Rooms.Proof.right C (y := m.2.1) k) k
  let G (z : Keying rooms) := HoldsInEveryRun ((C.bareUnder y budget (w, s)).underRule endRule) (limits (C.tagged.Fits (w, s)) count) fun hash =>
    Keyed.Serves z.1 z.2.1 (fun m w => (rooms.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) budget w s (endRule.on hash)
  have u : G ⟨modes y, part y, rooms.sealingUnder y⟩ := this
  exact (congrArg G (held_eq bytes made)).mpr u
omit made
theorem honestOnce (h) : let Y := rooms.outerUnder bytes; Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes bytes (Y.make.evaluate h)) = some () :=
  let A := rooms.setup 0; have F := Spun.formedOnceNamed (A.names (bytes.at 0)) (formed.2 0).1.2.1
  have k := Keyed.Once.Proof.honestAt (n := (bytes.batch 0).length) F (rooms.sealed bytes 0).onceFrame (bytes.indexFrame 0) A.kernel.bareKinds id h
  ⟨⟨fun _ _ yes => F.packs _ h (Guarded.unseals_length yes), k.1.2, k.1.3⟩, k.2⟩
theorem quietMake : Quiet (rooms.outerUnder bytes).make 4 (2 ^ 42) := Quiet.onceUnder (bytes.at 0) (formed.2 0).1.2.1
theorem quietIndex : Quiet (roomsIndex bytes) ((rooms.last + 1) * 2) ((rooms.last + 1) * 2 ^ 48) :=
  (Quiet.each (fun room => Quiet.indexUnder (rooms.accepted room) (bytes.at room) (formed.1 room).1 (Final.Proof.facts (rooms.setup room)).2.1.some) (List.finRange _)).mono (by simp) (by simp)
theorem fewPaste (m : rooms.Places × Tag) (sealed cs one kept word tree) : FewAlg (((rooms.sealingUnder bytes).key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any := by
  have c := Final.Proof.checked (rooms.accepted m.1.1)
  have := Keyed.Once.Proof.fewPasteAt (x := (rooms.setup m.1.1).names (bytes.at m.1.1)) (n := (bytes.batch m.1.1).length) c.1.passes c.2.1 (formed.1 m.1.1).1 (bytes.indexFrame m.1.1) (m.1.2, m.2) sealed cs one kept word tree
  let S := rooms.roomUnder bytes m.1.1; let K := ((rooms.setup m.1.1).sealingUnder (bytes.at m.1.1)).key (m.1.2, m.2) sealed
  exact (congrArg (FewAlg · _ Any) (Rooms.Keyed.Proof.onceUnder bytes (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Paths.Key.paste (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs one kept word tree) m.1.1)).mp this
theorem fewHeld (made) (m : rooms.Places × Tag) (sealed cs one kept word tree) : let Y := rooms.outerUnder bytes; FewAlg (((Y.inner.held (Y.direct made)).key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any :=
  (congrArg (fun z : Keying rooms => FewAlg ((z.2.2.key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any) (held_eq bytes made)).mpr (fewPaste (rooms.stamped bytes made) formed ..)
end
end KL.Picked.Kits
