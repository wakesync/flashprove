-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeKeys.lean: the single theorem for any number of setups on one pair of commitments, added at any time, each with an index of its own. Inputs, planner, rules and relation are those of KL/KeyedAny. -/
import KL.PathsSchemeLate
import KL.FinalAnyKeysKeyed
import KL.KeyedAny
import KL.PathsSchemeAny
import KL.FinalKeyedFrames
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
namespace Keys
variable {Name : Type} {keys : Keys Name}
abbrev fronts (keys : Keys Name) (room : Name) : ℕ := (keys.files room).schedules.describe.length
abbrev Staff.tagged (staff : keys.Staff) : Troupe p128 Name := staff.troupe.tagged keys.fronts
abbrev Staff.someTagged (staff : keys.Staff) : staff.tagged.Mode := ⟨staff.somePlaces.1, staff.somePlaces.2, someTag⟩
abbrev Routine.tagged {staff : keys.Staff} {safeguard weights} (routine : Routine staff safeguard weights) : Troupe p128 Name := routine.troupe.tagged keys.fronts
end Keys
namespace Keys.Keyed.Proof
section
open Keys Keys.Proof
variable {Name : Type} {keys : Keys Name} (formed : keys.Formed) (staff : keys.Staff)
theorem keyPlansFree (i) : (staff.planned i).unkeyed := honest_unkeyed (Rooms.Proof.parts ((Keys.Proof.sizes staff.accepted).2 i).2).2.1
include formed
theorem keysFree (i) : (staff.troupe.room i).toPair.unkeyed ∧ (staff.troupe.room i).Unfilled := by rw [Keys.Proof.own]; exact ⟨(formed i).1.free, (formed i).1.none⟩
theorem steady : let C := staff.tagged; let links i := (staff.plans i).links (keys.files i).schedules.pair
    C.best.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.best.atLink (links keys.base) links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) :=
  Troupe.best_tagged (keysFree formed staff · |>.1) (Keys.Proof.steady staff).1 (keysFree formed staff · |>.2)
theorem fits (x i m tag l) : staff.tagged.Fits x ⟨i, m, tag⟩ l ↔ staff.troupe.Fits x ⟨i, m⟩ l := Troupe.fits_tagged (keysFree formed staff · |>.1) (keyPlansFree staff) ..
theorem idle (m) : staff.tagged.Fits staff.blank m [] := (fits formed staff ..).2 (Keys.Proof.idle staff _)
end
end Keys.Keyed.Proof
/-- **Keys have the form** behind klv's keep and seal on each, short of a collision among the digests of their indexes. -/
theorem Keys.formed_ofSeals {Name : Type} (keys : Keys Name) {build : Name → String} (seals : ∀ name, (keys.setup name).SealedAs (build name)) (noCollision : ∀ name other, let T := (keys.files name).schedules; let T' := (keys.files other).schedules
    (hexDigest (indexBytes T) = hexDigest (indexBytes T') → indexBytes T = indexBytes T') ∧ (digests (dataOf T) = digests (dataOf T') → dataOf T = dataOf T')) : keys.Formed := fun name =>
  have k r := PublicFiles.Indexed.of (keys.setup r).accepted (seals r).formed.1 (seals r).formed.2.1
  ⟨(seals name).formed.1, (seals name).formed.2.2.trans (seals keys.base).formed.2.2.symm, fun other e => (PublicFiles.sameIndex_of_frame (k name) (k other) ⟨(seals _).named, (seals _).named⟩ e (noCollision name other)).2⟩
end KL.Final
namespace KL.Keyed.Late.Any
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing
open Keyed.Any (Planner PublicParameters Routines claims)
open Keyed.Indexed (paired pasted)
open Lifetime (turns)
open scoped ENNReal Classical
section
variable {Name : Type} (keys : Final.Keys Name)
/-- A key, places in it, and a tag. -/
abbrev Tagged : Type := Σ room, (keys.setup room).Places × Tag
abbrev place (mode : keys.Places × Tag) : Tagged keys := ⟨mode.1.1, mode.1.2, mode.2⟩
/-- Keys.tagged at these modes. -/
def modes : Modes (Tagged keys) keys.Weights keys.Safeguard ℕ := { (keys.setup keys.base).protocols with Name := ℕ, Proof := ProofFiles, batch m := (keys.setup m.1).tagged.batch m.2 }
end
variable [Lifetime]
/-- **The check of the public parameters**: that of KL/KeyedAny and the form that seals ask. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes where
  formed : toAreKeys.keys.Formed
variable {pp : PublicParameters} (passes : pp.Passes)
namespace Proof
open Keyed.Any.Proof (right slots)
section
variable {Name : Type} {keys : Final.Keys Name} (formed : keys.Formed) {w : keys.Weights} {s : keys.Safeguard}
theorem told (C : keys.Staff) (m : keys.Places) (tag) {p o} (fits : C.troupe.Fits (w, s) m [⟨0, p, o⟩]) (valid : (keys.setup m.1).ValidOutput (w.at m.1) p o) : ∃ reports,
    C.tagged.best.tells (w, s) ⟨place keys (m, tag), [(⟨0, p, o⟩, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits, (keys.setup m.1).IsVerdict (w.at m.1) (s.at m.1) p o bits → reports.take 1 = [bits] :=
  ⟨_, congrArg (fun bit => PMF.pure (([bit], [0]), _)) (decide_eq_true ((Keys.Proof.relation_iff C w m.1 m.2 p o).2 valid)), fun _ is =>
    (Keyed.OneSetup.Proof.firstOf (slots C m).1 _).trans (congrArg ([·]) ((Final.Proof.oneVerdict _ _ _ valid.1).unique (right C (Keyed.Any.Proof.shownRight C m fits valid)) is))⟩
include formed
theorem honest (h) (m : keys.Places) : keys.sealing.Honest h ((keys.sealing.make m).evaluate h) m := by
  have k := Guarded.Formed.honest (formed m.1).1 (keys.fronts m.1) (keys.setup m.1).indexFrame (keys.setup m.1).kernel.bareKinds id h m.2 m.2
  have e : keys.tagged.randomString = (keys.setup m.1).tagged.randomString := (Keys.Proof.once keys (·.pieces) _).symm
  refine ⟨k.taken, ?_, k.fills, k.root, k.tree⟩
  rw [e]; exact ⟨k.fits.same, k.fits.calm, k.fits.apart.1, by rintro _ ⟨⟩; exact k.fits.apart.2 _ rfl⟩
theorem counted : (∀ m, FewAlg (keys.sealing.make m) (2 ^ 48) Any) ∧ ∀ mode made model safeguard proof,
    FewAlg (pasted (modes := modes keys) (place := place keys) keys.sealing (keys.setup keys.base).safeguardPart mode made model safeguard proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any := by
  have c i := Final.Proof.checked (keys.accepted i)
  refine ⟨fun m => (Indexed.Proof.fewIndex (formed m.1).1 m.2).mono (fun _ => id) ?_, Indexed.Proof.fewPasted (modes := modes keys) (place := place keys) (X := keys.sealing) fun m sealed cs one kept word tree => ?_⟩
  · have := (Guarded.Formed.positive (formed m.1).1).2.1; have := (keys.setup m.1).kernel.index.length_pieces; have : _ + 2 * (keys.setup m.1).kernel.index.counts.sum ≤ 2 ^ 48 := (c m.1).2.1; omega
  have := Indexed.Proof.fewPaste (formed m.1.1).1 (c _).1.passes (c _).2.1 (m.1.2, m.2) sealed cs one kept word tree
  let S := (keys.setup m.1.1).taggedKernel; let K := (keys.setup m.1.1).sealing.key (m.1.2, m.2) sealed
  exact (congrArg (FewAlg · _ Any) (Keys.Proof.once keys (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Paths.Key.paste (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs one kept word tree) m.1.1)).mp this
end
end Proof
omit [Lifetime] in
theorem Proof.heads {Name} (keys : Final.Keys Name) (name) : Keyed.Top.CutAtHeads (keys.setup keys.base) = Keyed.Top.CutAtHeads (keys.setup name) := by
  have long (S S' : Guarded HashCore.F128.p128) (e : (S.rows, S.guard.rows) = (S'.rows, S'.guard.rows)) :
      headLength (S.model.scheme.dress S.model.schemeLayout).salted = headLength (S'.model.scheme.dress S'.model.schemeLayout).salted ∧ headLength (S.indexScheme.dress S.guardLayout).salted = headLength (S'.indexScheme.dress S'.guardLayout).salted :=
    ⟨congrArg (fun n : ℕ × ℕ => 66 + (32 + 32 * n.1)) e, congrArg (fun n : ℕ × ℕ => 66 + (32 + 32 * n.2)) e⟩
  have swap (C : Cast HashCore.F128.p128 Name) (i) : ((C.room i).rows, (C.room i).guard.rows) = (C.S.rows, C.S.guard.rows) := rfl
  have rows (i) := (congrArg (fun S : Guarded _ => (S.rows, S.guard.rows)) (Keys.Proof.room_eq keys i)).symm.trans (swap _ i)
  obtain ⟨x, y⟩ : headLength (keys.setup keys.base).protocols.model = headLength (keys.setup name).protocols.model ∧ headLength (keys.setup keys.base).safeguardPart = headLength (keys.setup name).safeguardPart := long _ _ ((rows keys.base).trans (rows name).symm)
  funext; simp only [Keyed.Top.CutAtHeads, x, y]
end KL.Keyed.Late.Any
