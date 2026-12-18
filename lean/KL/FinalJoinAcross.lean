-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinAcross.lean: the provers of any providers on the same plans, beside the stand-in's program. -/
import KL.FinalJoinGood
import KL.YardDuo
import KL.YardHands
noncomputable section
namespace KL.Final.Joining.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable {J : Joining} (others : J.Others) (standIn : J.Secrets) (x : (J.runBy others).Secrets) (tag : Bytes)
def other : (campAt standIn tag).Other := let D := campAt (J := J.runBy others) x tag
  ⟨fun i => (D.C i).W, fun i => (D.C i).tables, fun i => (D.C i).verdict, _, fun g => J.Safeguard g.1, D.model.root, fun g => (D.guard g).root, (x.1, fun g => x.2 g.1), (D.model.W, D.link.W), fun g => ((D.guard g).W, (D.relink g).W), D.mix⟩
theorem taking_eq : Camp.taking (other others standIn x tag) = campAt (J := J.runBy others) x tag := rfl
abbrev duo := (other others standIn x tag).duo (x.1, fun g => x.2 g.1) (fittingAt (J := J.runBy others) x tag x)
variable (formed : J.Formed) {opens serves : ℕ} (room : J.HasRoom opens serves) (quiet : J.Quiet standIn)
include formed
omit others x in
theorem apartAt : (campAt standIn tag).Apart ∧ (campAt standIn tag).Deaf :=
  ⟨Camp.of_apart (steadyAt formed standIn tag · |>.1) (fun i => ⟨(sameModel formed i.1).tagged tag, fun w => w.2 i.1⟩) fun i => ⟨(sameGuard formed i.1).tagged i.2, fun s w y => Spun.load_same (formed i.1).2.2.1 (formed _).2.2.1 (y.2 i.1 rfl) s []⟩,
    fun i s w w' y => (Spun.load_plain (formed i.1).2.2.1 _ s (w, y)).trans (Spun.load_plain (formed i.1).2.2.1 _ s (w', y)).symm⟩
omit others x in
theorem handsAt : (campAt standIn tag).Lends ∧ (campAt standIn tag).Hands :=
  Camp.of_hands (steadyAt formed standIn tag · |>.1) (steadyAt formed standIn tag · |>.2) (fun i => ⟨(sameModel formed i.1).tagged tag, fun w => w.2 i.1⟩)
    (fun i => ⟨(sameGuard formed i.1).tagged i.2, fun s w y => Spun.load_same (formed i.1).2.2.1 (formed _).2.2.1 (y.2 i.1 rfl) s []⟩) fun i => (formed i.1).2.2.2.2
include room quiet
set_option maxHeartbeats 400000 in
def duoGood : (duo others standIn x tag).Good (true, fun _ => true) ⟨opens, serves, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩
    ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 48, 0⟩ (2 ^ 26) (2 ^ 54) :=
  let K := J.runBy others; have f : K.Formed := formed
  Camp.Other.good (fun i => ⟨(steadyAt formed standIn tag i).1, (steadyAt f x tag i).1⟩) ⟨firmAt formed standIn tag le_rfl, taking_eq others standIn x tag ▸ firmAt f x tag le_rfl⟩ ⟨lendsAt formed standIn tag, taking_eq others standIn x tag ▸ lendsAt f x tag⟩
    ⟨(apartAt standIn tag formed).1, taking_eq others standIn x tag ▸ (apartAt x tag f).1⟩ ⟨(apartAt standIn tag formed).2, taking_eq others standIn x tag ▸ (apartAt x tag f).2⟩
    (fun i m => ⟨fun _ y => Troupe.Fits.met (C := (staff (J := K) i.1).tagged) (x := x.at i.1) (m := m) y, Troupe.Fits.met (C := (staff (J := K) i.1).tagged) (x := (standIn.1.1 i.1, (x.at i.1).2)) (m := m) ((Keyed.Proof.fits (formed i.1).1.1 (staff (J := K) i.1) ..).2 (Rooms.Proof.fitted (staff (J := K) i.1) ⟨m.1, m.2.1⟩ (standIn.1.1 i.1, (x.at i.1).2) [] (quiet i.1 m.1) (PublicFiles.idle _))),
      ((Keyed.Proof.fits (formed i.1).1.1 (staff i.1) ..).2 (Rooms.Proof.fitted (staff i.1) ⟨m.1, m.2.1⟩ (standIn.at i.1) [] (quiet i.1 m.1) (PublicFiles.idle _))).met⟩)
    ⟨fun i => (room.batches i.1).1, ⟨(room.batches J.first).2.2.1, (room.batches J.first).2.2.1⟩, fun g => ⟨(room.batches (J.keeper g.1)).2.2.1, (room.batches (J.keeper g.1)).2.2.1⟩⟩ (by show 2 ^ 24 + 2 ^ 24 + 2 ≤ 2 ^ 26; norm_num) (by norm_num)
    (fun i k c => show 2 * effort (((J.site i.1).provider.troupe.best.room k).online c) ≤ _ by have := Rooms.Proof.work (J.site i.1).provider k; dsimp only at this; cases c <;> omega)
    (fun i => le_trans (by simp [Index.pieces, Index.counts, List.length_flatMap]; exact le_rfl) (le_add_self.trans (Rooms.Proof.steady (staff i.1)).2.2.1)) ⟨⟨(J.first, [])⟩, fun i => ⟨(staff i.1).someTagged⟩⟩
    ⟨(le_max_left ..).trans (room.batches J.first).2.2.2, fun g => (le_max_right ..).trans (room.batches (J.keeper g.1)).2.2.2⟩ ⟨(lightAt formed standIn tag room (J.first, [])).1, fun g => (lightAt formed standIn tag room (J.keeper g.1, g.2)).2 _ _⟩ (fun i => (room.batches i.1).2.1)
    (fun side => (room.tails _).1) ⟨(room.tails none).2, fun g => (room.tails (some g.1)).2⟩
omit room quiet
omit others standIn in
theorem meekAt (x : J.Secrets) : Keys.Meek (provers x tag) 0 (3 * 2 ^ 48 + (6 * 2 ^ 24 + 2 * 2 ^ 53 + 6)) :=
  Camp.meek (steadyAt formed x tag · |>.1) (firmAt formed x tag le_rfl) (by show 2 ^ 24 + 2 ^ 24 + 2 ≤ 2 ^ 26; norm_num)
    (fun i k c => show effort (((J.site i.1).provider.troupe.best.room k).online c) ≤ _ by have := Rooms.Proof.work (J.site i.1).provider k; dsimp only at this; cases c <;> omega)
    (fun i => le_trans (by simp [Index.pieces, Index.counts, List.length_flatMap]; exact le_rfl) (le_add_self.trans (Rooms.Proof.steady (staff i.1)).2.2.1)) _
end KL.Final.Joining.Proof
