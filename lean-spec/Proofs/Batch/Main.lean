-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Files
import Proofs.Verdicts.Equiv

/-! The page's held provers write the same files as the tagged form of a `Staff`'s or a `Provider`'s. -/

noncomputable section
namespace Proofs.Batch
open Statements Proofs.Prover Proofs.Witnesses HashCore.F128
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {T : Tables files}
open Proofs.Plans (tapesOf)
open Top (tapeOf)

variable (files) in
abbrev taggedPlaces (m : files.iop.held.BatchLayout) := files.rooms.named.symm (files.placementEquiv m.1, m.2)

set_option maxHeartbeats 1000000 in
theorem staff_batches [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree) {batches} {staff : files.rooms.Staff} (of : OfStaff staff.plans T batches staff)
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts)) (alone classes secrets)
    (ρ : Bool → RandomTape) (ρ' : Option (Bool → RandomTape)) (drawn)
    (c : ∀ s, Copies files.format (T.matrix secrets) (ρ'.getD ρ) s ((files.rooms.setup 0).kernel.at s) (staff.planned 0)
      (src secrets).1.1 (staff.tables.load s (src secrets)).2.1 drawn) :
    TroupeBatches (T.provers staff.plans alone classes).held secrets staff.tagged.best (src secrets) tapeOf (taggedPlaces files)
      (batches secrets ·.1) ρ ρ' drawn := by
  rintro ⟨p, tag⟩ texts good t
  obtain ⟨requests, rfl⟩ := texts_onto texts
  have adm := admitted _ _ _ good
  have met := met_tagged (fun i => (KL.Final.Keyed.Proof.roomsFree files.roomsFormed staff i).1) (KL.Final.Keyed.Proof.roomPlansFree staff)
    files.rooms.fronts tag (of.met secrets p requests good)
  have accepted := accepted_of_rooms (files := files) staff.accepted
  obtain ⟨D, steers, -, ruled⟩ := tagged_facts accepted p.1 p.2 (R := staff.troupe.room p.1) (KL.Final.Rooms.Proof.room_eq files.rooms p.1)
    (m := files.placeEquiv p.1 p.2) .rfl (H := staff.troupe.plan p.1) (accepted.fit p.1) (Plans.ruled_of_meets staff.meets false) (files.rooms.fronts p.1) tag
  refine runs_tagged (C := staff.troupe) (i := p.1) (m := files.placeEquiv p.1 p.2) (front := files.rooms.fronts) (Φ := pointed (files.parameters p.1) (tag.1.drop 32)) (p := p.2) (x := src secrets)
    (Valid := files.iop.ValidOutput secrets.1) (verdictAt := files.iop.bitsAt p secrets.1 secrets.2 (KL.System.texts requests))
    (tables := T.batch p secrets (KL.System.texts requests))
    D rfl steers (KL.Final.Keyed.Proof.steady files.roomsFormed staff).1 (by rw [one_div, ENNReal.inv_lt_one]; norm_num) requests (of.once secrets).branch ruled met t
    (fun text m => ?_) (not_valid_nil _ _) (fun slot lt => ?_) drawn c fun s => ?_
  · exact (valid_iff O adm _ text m).trans (KL.Final.Rooms.Proof.relation_iff staff _ p.1 _ _ _).symm
  · exact V.verdictAt (files.fillerFits (.inr staff.accepted)) p secrets.1 secrets.2 _ _ rfl rfl _ (files.placeEquiv_same p.1 p.2) _ adm.1 slot lt
  · refine .trans ?_ (congrArg₂ (Function.update · KL.guardWts ·) (of.batch p secrets _ s) ((of.once secrets).rows s)).symm
    exact (Function.update_eq_self_iff.2 (of.settled secrets p _ good s).rows.symm).symm

section single
variable [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree) {provider : KL.Final.Provider (files.rooms.setup 0)}
  (of : OfProvider contents T provider) {μ : files.iop.BatchLayout → (files.rooms.setup 0).Places}
  (hμ : ∀ p, μ ⟨0, p⟩ = files.placeEquiv 0 p)
include O V of hμ

omit O V hμ in
theorem meets_tagged : (files.rooms.setup 0).taggedKernel.Meets ((contents 0).plans (files.contents 0).schedules.pair) (provider.tables.tagged _) :=
  of.plans ▸ provider.meets.pointed (files.formed 0).1.free (KL.Final.Keyed.Proof.plansFree provider)

omit O V hμ in
theorem begins_tagged : let S := (files.rooms.setup 0).taggedKernel; let H := (contents 0).plans (files.contents 0).schedules.pair
    Begins S H (provider.tables.tagged _) ∧ (KL.Klv.honestLinks (files.contents 0).schedules (contents 0) →
      Begins S.atLink (S.after H ((contents 0).links (files.contents 0).schedules.pair)) ((provider.tables.tagged _).atLink S)) := by
  obtain ⟨most, -, honest⟩ := ((accepted_of_one of.one (of.plans ▸ provider.accepted)).sane 0).honest
  have v := KL.Spun.vouched_tagged (front := (files.contents 0).schedules.describe.length) (Setup.vouched (files.rooms.setup 0)) (files.formed 0).1.free (files.formed 0).1.none
  exact ⟨begins {} v honest (meets_tagged of), begins_link {} v honest (meets_tagged of)⟩

theorem provider_batches [files.Faithful] {trees} (enough : Enough (files.contents 0).schedules.pair trees) (alone classes secrets)
    (ρ : Bool → RandomTape) (ρ' : Option (Bool → RandomTape)) (drawn) :
    let S := (files.rooms.setup 0).kernel; let H := (contents 0).plans (files.contents 0).schedules.pair
    (∀ s, Copies files.format (T.matrix secrets) (ρ'.getD ρ) s (S.at s) H (src secrets).1.1 (provider.tables.load s (src secrets)).2.1 drawn) →
    SpunBatches (T.provers contents alone classes).held secrets (files.rooms.setup 0).taggedKernel H (provider.tables.tagged _) (src secrets) trees tapeOf (fun m => (μ m.1, m.2))
      (fun m texts => files.iop.Admitted m.1 (requestsOf texts)) ρ ρ' drawn := by
  rintro S H c ⟨⟨i, p⟩, tag⟩ texts adm t
  obtain rfl := files.room_eq_zero i of.one
  obtain ⟨requests, rfl⟩ := texts_onto texts
  dsimp only
  rw [hμ]
  have accepted : Accepted files contents := accepted_of_one of.one (of.plans ▸ provider.accepted)
  have meets : S.Meets H provider.tables := by have := provider.meets; rwa [of.plans] at this
  have admits : provider.tables.admits (files.placeEquiv 0 p) requests := (provider.admits _ _).2 (admitted_texts adm)
  have fillers := files.fillerFits (X := fun _ => provider.plans) (first := fun _ => false) (.inl ⟨of.one, provider.accepted⟩)
  obtain ⟨D, steers, r, ruled⟩ := tagged_facts accepted 0 p rfl .rfl rfl (Plans.ruled_of_meets meets false) (files.contents 0).schedules.describe.length tag
  replace meets := meets_tagged of
  have k := runs_kernel (Valid := files.iop.ValidOutput secrets.1) (verdictAt := files.iop.bitsAt ⟨0, p⟩ secrets.1 secrets.2 (KL.System.texts requests))
    (tables := T.batch ⟨0, p⟩ secrets (KL.System.texts requests)) D rfl steers r ((provider.tables.tagged _).at · (src secrets)) (provider.tables.load · (src secrets))
    requests (fun _ => (of.once secrets).branch) ruled (fun s => meets.2.2 s _ _ _ (.inl admits)) t
    (fun _ text m => (valid_iff O adm _ text m).trans (KL.Final.Proof.relation_iff (files.rooms.setup 0) (src secrets).1 _ _ _).symm) (not_valid_nil _ _)
    (fun _ slot lt => (V.verdictAt fillers ⟨0, p⟩ secrets.1 secrets.2 _ _ rfl rfl _ (files.placeEquiv_same 0 p) _ adm.1 slot lt).trans
      (provider.verdicts _ (src secrets).1 (src secrets).2 _ _).symm) drawn (fun s => ⟨(c s).1, (c s).2, (c s).3, (c s).4⟩)
    (fun s => .trans (Function.update_eq_self_iff.2 (of.settled secrets ⟨0, p⟩ _ adm s).rows.symm).symm
      (congrArg₂ (Function.update · KL.guardWts ·) (of.batch p secrets _ s) ((of.once secrets).rows s)).symm) enough
  exact ⟨k.entry, k.plays, k.accepts⟩

end single
end Proofs.Batch
