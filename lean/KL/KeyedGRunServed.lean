-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunServed.lean: completeness of the provider as it runs, for one setup and for rooms, where the one-time indexes are held. -/
import KL.KeyedGRunServes
noncomputable section
namespace KL.Keyed.AsRun
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing
open Keyed.Once (tagged heldLinks)
open Lifetime (turns)
open scoped ENNReal Classical
variable [Lifetime]
namespace OneSetup.Proof
open Keyed.OneSetup (PublicParameters)
open Keyed.OneSetup.Proof Final.Proof
variable {pp : PublicParameters} {passes : pp.Passes} {seating} (run : Run passes seating) (made : Stamps)
theorem opened : Opens (modes := pp.files.tagged) (part := pp.files.safeguardPart) (provider run made) := AsRun.opens fun i => Keyed.Once.OneSetup.Proof.opens (run.rules i) made
theorem inOrder (rule : Keyed.OneSetup.Rule passes) : InOrder (Keyed.Once.OneSetup.provider rule made) := inOrder_ofHonest fun _ _ _ _ _ => rfl
theorem complete (formed : pp.files.FormedOnce) : CommitAndProve.Preprocessing.Completeness (tagged pp.key (fun _ : _ × Tag => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) (HasRoom pp.files.Admitted ·.1) id)
    (heldLinks (modes := pp.files.tagged) pp.files.outer pp.files.safeguardPart (fun _ => pp.files.WellFormed) (provider run) pp.key id made).argument (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most
  refine AsRun.completeness (modes := Paths.held pp.files.tagged (pp.files.outer.direct made)) (part := Paths.Direct.part (pp.files.outer.direct made true) pp.files.safeguardPart)
    (p := fun i => Keyed.Once.OneSetup.provider (run.rules i) made) (budget := budget pp) (admits := fun _ _ _ => (pp.files.Admitted ·.1)) rfl (fun i => Keyed.Once.OneSetup.Proof.starts (run.rules i) made)
    (fun i => Keyed.Once.OneSetup.Proof.opens (run.rules i) made) (fun i => inOrder made (run.rules i)) ⟨passes.requests.1, by omega⟩ (fun _ w s _ _ _ room => run.dealer.fits w s _ _ room)
    (fun _ _ _ => ⟨(passes.first, someTag), Keyed.OneSetup.Proof.idle _⟩) (fun _ _ _ _ valid => valid.1) (fun _ w s _ _ _ _ valid => (oneVerdict passes.setup w s valid.1).unique) fun i w s => ?_
  obtain ⟨P, same⟩ := served passes w
  exact Keyed.Once.OneSetup.Proof.servesBy (setup := passes.setup) formed P same (run.rules i).routine (renews same) w s made _
end OneSetup.Proof
namespace Rooms.Proof
open Keyed.Rooms (PublicParameters)
open Indexed.Rooms (Tagged place modes)
variable {pp : PublicParameters} {passes : pp.Passes} {seating} (run : Run passes seating) (made : Stamps)
section
variable (rule : passes.Rule)
theorem serving_eq (some) : Keyed.Once.Rooms.serving passes rule made = Keyed.Once.Rooms.provider (rule some) made := dif_pos some
theorem starts : Starts (Keyed.Once.Rooms.serving passes rule made) := fun w => (serving_eq made rule ⟨w⟩ ▸ Keyed.Once.Rooms.Proof.starts (rule ⟨w⟩) made : Starts (Keyed.Once.Rooms.serving passes rule made)) w
theorem inOrder : InOrder (Keyed.Once.Rooms.serving passes rule made) := fun w => (serving_eq made rule ⟨w⟩ ▸ inOrder_ofHonest fun _ _ _ _ _ => rfl : InOrder (Keyed.Once.Rooms.serving passes rule made)) w
theorem opens : Opens (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) (Keyed.Once.Rooms.serving passes rule made) := fun w =>
  (congrArg (Opens (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart)) (serving_eq made rule ⟨w⟩)).mpr (Keyed.Once.Rooms.Proof.opens (rule ⟨w⟩) made) w
/-- The staff whose service it is. -/
abbrev own (w : pp.Weights) (s : pp.Safeguard) : passes.rooms.Staff := Final.Rooms.Proof.adopting ((rule ⟨w⟩).routine w s)
theorem service (budget w s) : ((Keyed.Once.Rooms.serving passes rule made).service w s).within budget = (own rule w s).bareAt budget made (w, s) := by
  rw [serving_eq made rule ⟨w⟩, ← Final.Rooms.Once.At.adopted]; rfl
omit made in
theorem fit (w s) (m : pp.Mode) (l) (k : pp.Admitted m l) : (own rule w s).troupe.Fits (w, s) m l := Final.Rooms.Proof.fitted (own rule w s) m (w, s) l (absurd · k.1) k.2
omit made in
theorem fitTagged (formed : passes.rooms.FormedOnce) (w s) (m : Tagged passes.rooms) (l) (k : pp.Admitted (flat passes m) l) : (own rule w s).tagged.Fits (w, s) m l :=
  (Final.Keyed.Proof.fits formed.1 ..).2 (fit rule w s (flat passes m) l k)
end
theorem opened : Opens (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) (provider run made) := AsRun.opens fun i => opens made (run.rules i)
theorem complete (formed : passes.rooms.FormedOnce) : let Y : Paths.Outer (Indexed.paired (modes passes.rooms) (place _)) := passes.rooms.outer
    CommitAndProve.Preprocessing.Completeness (tagged pp.key (pp.Valid <| flat passes ·) (pp.IsVerdict <| flat passes ·) (HasRoom pp.Admitted <| flat passes ·) (place passes.rooms))
    (heldLinks Y (pp.room 0).safeguardPart (fun m : Tagged passes.rooms => (pp.room m.1).WellFormed) (provider run) pp.key (place passes.rooms) made).argument (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most
  intro Y; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩
  refine AsRun.completeness (modes := Paths.held (modes rooms) (rooms.outer.direct made)) (part := Paths.Direct.part (rooms.outer.direct made true) (pp.room 0).safeguardPart)
    (p := fun i => Keyed.Once.Rooms.serving passes (run.rules i) made) (budget := budget) (admits := fun i w s => (own (run.rules i) w s).tagged.Fits (w, s)) rfl (fun i => starts made (run.rules i))
    (fun i => opens made (run.rules i)) (fun i => inOrder made (run.rules i)) ⟨passes.requests.1, by omega⟩
    (fun i w s _ _ _ room r le => (run.dealer.fits w s _ _ room r le).imp_left (fitTagged (run.rules i) formed w s _ _))
    (fun i w s => ⟨place rooms (passes.first, someTag), fitTagged (run.rules i) formed w s _ _ ⟨(Final.Rooms.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun i w s => ?_
  rw [running, service]
  exact Keyed.Once.Rooms.Proof.serves (Valid := (pp.Valid <| flat passes ·)) (IsVerdict := (pp.IsVerdict <| flat passes ·)) formed made (own (run.rules i) w s) (turns + 1) (fun _ _ _ ⟨_, v⟩ => v) fun _ _ _ _ v => ⟨passes.toAreRooms, v⟩
end Rooms.Proof
end KL.Keyed.AsRun
