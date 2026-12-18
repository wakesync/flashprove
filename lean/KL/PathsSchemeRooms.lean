-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeRooms.lean: the single theorem for rooms, with an indexer that commits to the index of each room. Inputs, planner, rules and relation are those of KL/KeyedRooms. -/
import KL.PathsSchemeSetup
import KL.KeyedRooms
noncomputable section
namespace KL.Keyed.Indexed.Rooms
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing
open Keyed.Rooms (Planner PublicParameters Routines claims)
open Lifetime (turns)
open scoped ENNReal Classical
section
variable {kinds : ℕ → Bool} (rooms : Final.Rooms kinds)
/-- A room, places in it, and a tag. -/
abbrev Tagged : Type := Σ room, (rooms.setup room).Places × Tag
abbrev place (mode : rooms.Places × Tag) : Tagged rooms := ⟨mode.1.1, mode.1.2, mode.2⟩
/-- Rooms.tagged at these modes. -/
def modes : Modes (Tagged rooms) rooms.Weights rooms.Safeguard ℕ := { (rooms.setup 0).protocols with Name := ℕ, Proof := ProofFiles, batch m := (rooms.setup m.1).tagged.batch m.2 }
/-- **The indexer** makes one index for each room. -/
def index {Key : Type} (room : Key → rooms.Room) : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag) := do
  let made ← (List.finRange _).mapM fun room => (rooms.setup room).sealing.make (Final.Proof.facts (rooms.setup room)).2.1.some
  pure fun name => made.getD (room name) ⟨someTag, [], fun _ => [], ⟨[], fun _ => []⟩⟩
end
variable [Lifetime]
/-- **The indexer's check**: that of KL/KeyedRooms and the form that keys ask. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes where
  formed : toAreRooms.rooms.Formed
variable {pp : PublicParameters} (passes : pp.Passes)

namespace Proof
open Keyed.Rooms.Proof (right slots)
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} (formed : rooms.Formed) {w : rooms.Weights} {s : rooms.Safeguard}
theorem linked_eq (C : rooms.Staff) (m : Tagged rooms) : Cards.Rooms.linkedAt C.tagged C.links C.someTagged C.blank m = (modes rooms).linked m :=
  have k := Guarded.batch_congr (show C.tagged.room m.1 = (rooms.setup m.1).taggedKernel from congrArg (Guarded.tagged · (rooms.fronts m.1)) (Rooms.Proof.own C m.1)) (m := m.2) (m' := m.2) .rfl
  have e : Rooms.Proof.linkedBy (rooms.setup 0).kernel ((rooms.setup m.1).taggedKernel.strings.batch m.2) ((rooms.setup m.1).taggedKernel.spun.batch m.2) = (modes rooms).linked m := rfl
  (Rooms.Proof.linked_by C.tagged _ _ _ m).trans ((congrArg₂ (Rooms.Proof.linkedBy _) k.1 k.2).trans e)
theorem checks (C : rooms.Staff) (h) : ChecksAs (T := C.tagged.best.dressedTypes) (Cards.Rooms.renewals C.tagged C.links C.someTagged C.blank) (modes rooms) h := by
  have e := linked_eq C
  refine ⟨fun m => (congrArg (·.slots) (e m) :), fun m cc f l ev v => ?_, fun m c p o f l => ?_⟩
  · exact (congrArg (fun P : LinkedProtocol rooms.Weights rooms.Safeguard ℕ => Check.at h (P.bitCheckLinked P.links cc f l ev (none, none) (none, none)) = some v) (e m)).mp
  · exact (congrArg (fun P : LinkedProtocol rooms.Weights rooms.Safeguard ℕ => Check.at h (P.checkLinked P.links false c p o f l (none, none) (none, none)) = some ()) (e m)).mp
theorem told (C : rooms.Staff) (m : rooms.Places) (tag) {p o} (fits : C.troupe.Fits (w, s) m [⟨0, p, o⟩]) (valid : (rooms.setup m.1).ValidOutput (w.at m.1) p o) : ∃ reports,
    C.tagged.best.tells (w, s) ⟨place rooms (m, tag), [(⟨0, p, o⟩, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits, (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1) p o bits → reports.take 1 = [bits] :=
  ⟨_, congrArg (fun bit => PMF.pure (([bit], [0]), _)) (decide_eq_true ((Rooms.Proof.relation_iff C w m.1 m.2 p o).2 valid)), fun _ is =>
    (Keyed.OneSetup.Proof.firstOf (slots C m).1 _).trans (congrArg ([·]) ((Final.Proof.oneVerdict _ _ _ valid.1).unique (right C (Keyed.Rooms.Proof.shownRight C m fits valid)) is))⟩
include formed
omit formed
theorem at_index {Key} (room : Key → rooms.Room) (h name) : (index rooms room).evaluate h name = ((rooms.setup (room name)).sealing.make (Final.Proof.facts (rooms.setup (room name))).2.1.some).evaluate h := by
  simp [index, evaluate_bind, evaluate_pure, evaluate_mapM, List.getElem?_eq_getElem (show (room name).1 < (List.finRange (rooms.last + 1)).length by simp [Nat.lt_succ_iff, Fin.is_le])]
theorem few_each {α β : Type} {f : α → DeterministicOracleAlgorithm β} {c : α → ℕ} (few : ∀ a, FewAlg (f a) (c a) Any) : ∀ l : List α, FewAlg (l.mapM f) (l.map c).sum Any
  | [] => by rw [List.mapM_nil]; trivial
  | a :: l => by rw [List.mapM_cons]; exact FewAlg.bind (few a) (fun _ _ => FewAlg.bind (few_each few l) (fun _ _ => trivial) (by simp)) (by simp)
include formed
theorem honest {Key} (room : Key → rooms.Room) (h name places) : rooms.sealing.Honest h ((index rooms room).evaluate h name) ⟨room name, places⟩ := by
  have k := Guarded.Formed.honest (formed (room name)).1 (rooms.fronts (room name)) (rooms.setup (room name)).indexFrame (rooms.setup (room name)).kernel.bareKinds id h (Final.Proof.facts (rooms.setup (room name))).2.1.some places
  have e : rooms.tagged.randomString = (rooms.setup (room name)).tagged.randomString := (Rooms.Proof.once rooms (·.pieces) _).symm
  rw [at_index]; refine ⟨k.taken, ?_, k.fills, k.root, k.tree⟩
  rw [e]; exact ⟨k.fits.same, k.fits.calm, k.fits.apart.1, by rintro _ ⟨⟩; exact k.fits.apart.2 _ rfl⟩
theorem counted {Key} (room : Key → rooms.Room) : FewAlg (index rooms room) (2 ^ 54) Any ∧ ∀ mode made model safeguard proof,
    FewAlg (pasted (modes := modes rooms) (place := place rooms) rooms.sealing (rooms.setup 0).safeguardPart mode made model safeguard proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any := by
  have c i := Final.Proof.checked (rooms.accepted i)
  refine ⟨(Indexed.Proof.few_map _ (few_each (fun i => Indexed.Proof.shortIndex (rooms.setup i) (formed i).1 _) _)).mono (fun _ => id) (by have := rooms.few; simp; omega),
    Indexed.Proof.fewPasted (modes := modes rooms) (place := place rooms) (X := rooms.sealing) fun m sealed cs one kept word tree => ?_⟩
  have := Indexed.Proof.fewPaste (formed m.1.1).1 (c _).1.passes (c _).2.1 (m.1.2, m.2) sealed cs one kept word tree
  let S := (rooms.setup m.1.1).taggedKernel; let K := (rooms.setup m.1.1).sealing.key (m.1.2, m.2) sealed
  exact (congrArg (FewAlg · _ Any) (Rooms.Proof.once rooms (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Paths.Key.paste (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs one kept word tree) m.1.1)).mp this
end
end Proof
end KL.Keyed.Indexed.Rooms
