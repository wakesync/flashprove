-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.Prover.Hides
import Proofs.Prover.Source
import Proofs.Setup.Admitted
import Proofs.Witnesses.Room

/-! The page's services for checked files against those of the implementation's provider and staff, given that the provers agree. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Prover
open Statements
open Proofs.Wrapper (SameViews)
open Proofs.Witnesses (src requestsOf)

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} (O : files.OutputsAgree) (V : files.VerdictsAgree)
  {H : HonestProvers files.iop} {secrets : files.iop.Secrets} {Good : files.iop.BatchLayout → Texts → Prop}

include O in
theorem tokensAgree : files.TokensAgree := ⟨fun i => let ⟨_, k⟩ := O.plays i; congrArg List.length k.one, O.tokens, O.firstToken⟩

theorem meets_twenty (r : DecodedRequest) (c : r.score = 20) (gap) : r.MeetsScore gap := by
  have card : (Finset.Ico (r.promptLength - 1) (r.text.length - 1)).card ≤ r.text.length - r.promptLength := by
    rw [Nat.card_Ico]; omega
  dsimp only [DecodedRequest.MeetsScore, scoreNumbers]
  rw [c]
  refine ⟨(Finset.sum_le_card_nsmul _ _ 2816 fun _ _ => min_le_right ..).trans ?_, (Finset.card_filter_le ..).trans (by simpa using card), by simp⟩
  rw [show [0, 4, 8, 16, 32, 64].getD (20 % 7) 2816 = 2816 from rfl, nsmul_eq_mul]
  omega

theorem widest (w) : Widest files.iop w := fun _ _ v => ⟨⟨show 20 < 42 by decide, v.1.2⟩, meets_twenty _ rfl _⟩

theorem admitted_nonceless {p requests} (h : files.iop.Admitted p requests) : files.iop.Admitted p (nonceless requests) := by
  refine ⟨⟨(List.length_map _).trans_le h.1.1, fun i x m => ?_⟩, fun x m => ?_⟩
  · obtain ⟨y, e, rfl⟩ := Option.mem_map.1 (List.getElem?_map ▸ m)
    exact h.1.2 i y e
  · obtain ⟨y, e, rfl⟩ := List.mem_map.1 m
    exact h.2 y e

section
variable {p : files.iop.BatchLayout} {requests : List ClientRequest} (admitted : files.iop.Admitted p requests)
include admitted

theorem admitted_classed : (files.rooms.setup p.1).Admitted (files.placeEquiv p.1 p.2) (classed H secrets.1 requests) :=
  (files.src_admitted_iff p.1 p.2 _).2 (by
    rw [show ((classed H secrets.1 requests).map fun r => (⟨r.prompt.tail, r.output, 0⟩ : ClientRequest)) = nonceless requests from
      List.map_map ..]
    exact (admitted_nonceless admitted).1)

theorem few_of_admitted : requests.length ≤ files.iop.maxBatchSize p := by
  refine admitted.1.1.trans ?_
  show (if _ then _ else _) ≤ _
  split
  exacts [Nat.div_le_self _ _, le_rfl]

include O in
theorem valid_at [files.Faithful] {r} (m : r ∈ requests) (w c) :
    (files.rooms.setup p.1).ValidOutput ((files.weightsEquiv w).at p.1) (c :: r.prompt) r.output ↔
      files.iop.ValidOutput w (c :: r.prompt) r.output :=
  (O.validOutput_room_iff w _ _ _).trans (and_iff_right_of_imp fun v => ((tokensAgree O).wellFormed_iff_of_admitted admitted m c).1 v.1)

include O in
theorem suits_of [files.Faithful] (some : 0 < (files.contents p.1).schedules.slots) (good : Good p (H.scored secrets.1 requests)) {relation}
    (same : ∀ a b, relation a b ↔ (files.rooms.setup p.1).ValidOutput ((files.weightsEquiv secrets.1).at p.1) a b) :
    Suits H secrets Good relation (files.contents p.1).schedules.slots p requests :=
  ⟨good, few_of_admitted admitted, some, rfl, fun text m => by
    obtain ⟨r, mem, rfl⟩ := List.mem_map.1 m
    exact (same _ _).trans (valid_at O admitted mem _ _)⟩

include V in
theorem verdicts_at [files.Faithful] (filler : ∀ i, Verdicts.FillerFits (files.contents i).schedules.terms) :
    ((List.range (files.contents p.1).schedules.slots).map fun slot => (files.rooms.setup p.1).shownAt slot
      ((files.rooms.setup p.1).wholeVerdict (files.placeEquiv p.1 p.2) ((files.weightsEquiv secrets.1).at p.1)
        ((files.safeguardEquiv secrets.2).at p.1) (KL.System.texts (classed H secrets.1 requests)) slot)) =
    (List.range (files.iop.maxBatchSize p)).map (files.iop.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 requests)) := by
  rw [KL.System.texts, texts_classed]
  exact List.map_congr_left fun slot m => (V.verdictAt filler p _ _ _ _ rfl rfl _ (files.placeEquiv_same p.1 p.2) _
    (by rw [unscored]; exact (admitted_nonceless admitted).1) slot (List.mem_range.1 m)).symm
end

section Staff
variable (staff : files.rooms.Staff) {admits : files.iop.BatchLayout → List ClientRequest → Prop}
  (admitted : ∀ p requests, admits p requests → files.iop.Admitted p requests)
  (good : ∀ p requests, admits p requests → Good p (H.scored secrets.1 requests))
include O admitted good

theorem staff_suits [files.Faithful] (p requests) (a : admits p requests) : Suits H secrets Good
    (staff.provers.relation (src secrets) (files.placementEquiv p)) (staff.troupe.best.firstAt (files.placementEquiv p)).slots p requests :=
  suits_of O (admitted p requests a) ((Witnesses.accepted_of_rooms staff.accepted).sane p.1).slots (good p requests a) (KL.Final.Rooms.Proof.relation_iff staff (files.weightsEquiv secrets.1) p.1 _)

theorem staff_suits_tagged [files.Faithful] (p requests) (a : admits p requests) (tag) : let m := files.rooms.named.symm (files.placementEquiv p, tag)
    Suits H secrets Good ((staffProvers staff).relation (src secrets) m) (staff.tagged.best.firstAt m).slots p requests :=
  staff_suits O staff admitted good p requests a
end Staff

section Provider
variable (provider : KL.Final.Provider (files.rooms.setup 0)) (one : files.last = 0)
  {μ : files.iop.BatchLayout → (files.rooms.setup 0).Places} (place : ∀ p, μ ⟨0, p⟩ = files.placeEquiv 0 p)
  (good : ∀ p requests, files.iop.Admitted p requests → Good p (H.scored secrets.1 requests))
include one

include place

include O provider good in
theorem provider_suits [files.Faithful] (p requests) (a : files.iop.Admitted p requests) : Suits H secrets Good
    ((files.rooms.setup 0).kernel.relation (files.weightsEquiv secrets.1) (μ p)) (files.contents 0).schedules.slots p requests := by
  obtain ⟨i, p⟩ := p
  obtain rfl := files.room_eq_zero i one
  exact suits_of O a (Witnesses.sane_of_planned provider.accepted).slots (good _ _ a) fun _ _ => KL.Final.Proof.relation_iff ..

include V in
theorem provider_verdicts [files.Faithful] (p requests) (a : files.iop.Admitted p requests) :
    (files.rooms.setup 0).kernel.reports provider.tables (src secrets) (μ p) (classed H secrets.1 requests) =
      (List.range (files.iop.maxBatchSize p)).map (files.iop.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 requests)) := by
  obtain ⟨i, p⟩ := p
  obtain rfl := files.room_eq_zero i one
  rw [← verdicts_at V a (files.fillerFits (X := fun _ => provider.plans) (first := fun _ => false) (.inl ⟨one, provider.accepted⟩)), place]
  exact List.map_congr_left fun slot _ => provider.verdicts ..

end Provider

end Proofs.Prover
