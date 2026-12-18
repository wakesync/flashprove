-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Main
import Proofs.Serves.Source

/-! Checked files and the implementation's provider or staff meet the hypotheses of `Source`. -/

noncomputable section
namespace Proofs.Serves
open Statements Proofs.Prover Proofs.Witnesses
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope}

/-- Class 20 allows any gaps. -/
theorem meets_twenty (r : DecodedRequest) (c : r.score = 20) (gap) : r.MeetsScore gap := by
  have card : (Finset.Ico (r.promptLength - 1) (r.text.length - 1)).card ≤ r.text.length - r.promptLength := by
    rw [Nat.card_Ico]; omega
  dsimp only [DecodedRequest.MeetsScore, scoreNumbers]
  rw [c]
  refine ⟨(Finset.sum_le_card_nsmul _ _ 2816 fun _ _ => min_le_right ..).trans ?_, (Finset.card_filter_le ..).trans (by simpa using card), by simp⟩
  rw [show [0, 4, 8, 16, 32, 64].getD (20 % 7) 2816 = 2816 from rfl, nsmul_eq_mul]
  omega

theorem parameters_scored (Φ : Parameters) (w prompt output) :
    (Φ.WellFormed (0 :: prompt) output → Φ.ValidOutput w (20 :: prompt) output) ∧
      ∀ c, Φ.ValidOutput w (c :: prompt) output → Φ.WellFormed (0 :: prompt) output :=
  ⟨fun wf => ⟨⟨show 20 < 42 by decide, wf.2⟩, meets_twenty _ rfl _⟩, fun _ v => ⟨show 0 < 42 by decide, v.1.2⟩⟩

theorem scored {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) (w) : Scored files.iop w :=
  parameters_scored { files.parameters 0 with longest := Finset.univ.sup fun i => (files.parameters i).longest } w

/-- Admission looks at neither nonces nor classes. -/
theorem admitted_scored (H : HonestProvers files.iop) (w p requests) :
    admittedTexts files.iop.Admitted p (H.scored w requests) ↔ files.iop.Admitted p requests := by
  rw [admittedTexts_scored]
  refine and_congr (and_congr (by rw [List.length_map]) (forall_congr' fun i => ?_)) List.forall_mem_map
  rw [List.getElem?_map]
  exact Option.forall_mem_map

/-- A well-formed text in an admitted batch is well formed in the batch's room. -/
theorem wellFormed_in_room {p : files.iop.BatchLayout} {texts : Texts} (ok : files.iop.Admitted p (requestsOf texts)) {t} (m : t ∈ texts)
    (wf : files.iop.WellFormed t.1 t.2) : (files.parameters p.1).WellFormed t.1 t.2 := by
  obtain ⟨_ | ⟨c, x⟩, y⟩ := t
  · exact absurd wf.2.2.2.1 (Nat.lt_irrefl 0)
  · exact (files.wellFormed_iff_at ok (List.mem_map_of_mem m) c).1 wf

theorem valid_in_room [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree) {secrets : files.iop.Secrets} {p : files.iop.BatchLayout} {texts : Texts}
    (ok : files.iop.Admitted p (requestsOf texts)) {t} (m : t ∈ texts) (valid : files.iop.ValidOutput secrets.1 t.1 t.2) :
    (files.rooms.setup p.1).ValidOutput ((files.weightsEquiv secrets.1).at p.1) t.1 t.2 ∧
      ∀ v, (files.rooms.setup p.1).meaning.IsRight (arrayOf secrets.1.1) (arrayOf secrets.2.1) t.1 t.2 v →
        v = files.iop.bits p secrets.1 secrets.2 t.1 t.2 := by
  have here := (O.validOutput_room_iff secrets.1 p.1 t.1 t.2).2 ⟨(O.wellFormed_room ..).1 (wellFormed_in_room ok m valid.1), valid⟩
  refine ⟨here, fun v right => (V.isVerdict p secrets.1 secrets.2 ((files.weightsEquiv secrets.1).at p.1) ((files.safeguardEquiv secrets.2).at p.1)
    rfl rfl t.1 t.2 ?_ v).1 ((KL.Final.Proof.right_iff ..).1 right)⟩
  exact here.1.2.2.more (KL.Final.Proof.facts (files.rooms.setup p.1)).2.2.2.1.2.1

theorem some_slots {T proofs X} (h : Sane T proofs X) : 0 < T.slots := by
  obtain ⟨_, -, k⟩ := h.honest
  exact (of_decide_eq_true (Bool.and_eq_true_iff.1 k).2).1.1

theorem src_admitted {p : files.iop.BatchLayout} {texts : Texts} (ok : files.iop.Admitted p (requestsOf texts)) :
    (files.rooms.setup p.1).Admitted (files.placeEquiv p.1 p.2) (requestsFor texts) :=
  (files.src_admitted_iff p.1 p.2 _).2 (by rw [List.map_map]; exact ok.1)

theorem few_admitted {p : files.iop.BatchLayout} {texts : Texts} (ok : files.iop.Admitted p (requestsOf texts)) :
    texts.length ≤ files.iop.maxBatchSize p := by
  have (F : KL.Final.PublicFiles) (m l) (h : F.Admitted m l) : l.length ≤ F.schedules.slots := by
    obtain ⟨_, _, _ | _⟩ := F <;> exact h.1
  exact (List.length_map _).ge.trans (this _ _ _ (src_admitted ok))

variable (O : files.OutputsAgree) (V : files.VerdictsAgree) (secrets : files.iop.Secrets) {Good : files.iop.BatchLayout → Texts → Prop}
  (admitted : ∀ p texts, Good p texts → files.iop.Admitted p (requestsOf texts)) {H : HonestProvers files.iop}
include O V admitted

open KL.Cards.Rooms (honestSide renewals) in
theorem staff_claims [files.Faithful] (staff : files.rooms.Staff)
    (fits : ∀ p texts, Good p texts → staff.troupe.Fits (src secrets) (files.placementEquiv p) (requestsFor texts)) (blank) :
    Claims (P := files.iop.held) secrets (Batch.taggedPlaces files) (Good ·.1) (honestSide staff.tagged staff.someTagged blank) (src secrets) (staff.tagged.best.right (src secrets))
    (staff.tagged.best.Met (src secrets)) where
  some m := some_slots ((accepted_of_rooms staff.accepted).sane m.1.1)
  few m texts g := few_admitted (admitted m.1 texts g)
  admitted m texts g := ((KL.Final.Keyed.Proof.fits files.roomsFormed staff ..).2 (fits m.1 texts g)).met
  valid := fun (p, _) texts g t m valid => by
    obtain ⟨here, verdict⟩ := valid_in_room O V (admitted p texts g) m valid
    refine ⟨(KL.Final.Rooms.Proof.relation_iff staff _ p.1 (files.placeEquiv p.1 p.2) ..).2 here, fun v right => verdict v ?_⟩
    exact (congrFun₃ (congrFun₂ (KL.Final.Rooms.Proof.same (KL.Final.Rooms.Proof.own staff p.1) (m := files.placeEquiv p.1 p.2)
      (m' := files.placeEquiv p.1 p.2) .rfl (w := files.weightsEquiv secrets.1) (w' := (files.weightsEquiv secrets.1).at p.1) rfl).2 _ _) ..).mp right

theorem provider_claims [files.Faithful] (one : files.last = 0) (provider : KL.Final.Provider (files.rooms.setup 0)) (trees : ℕ)
    {μ : files.iop.BatchLayout → (files.rooms.setup 0).Places} (places : ∀ p, μ ⟨0, p⟩ = files.placeEquiv 0 p) (first) :
    let S := (files.rooms.setup 0).taggedKernel; let W := provider.tables.tagged (files.contents 0).schedules.describe.length
    Claims (P := files.iop.held) secrets (fun m => (μ m.1, m.2)) (Good ·.1) (S.dressed provider.planned W first trees) (src secrets)
      (fun mode => S.IsRight mode (src secrets).1.1 (src secrets).2.1) W.admits := by
  have zero {Q : files.iop.held.BatchLayout → Prop} (h : ∀ p tag, Q (⟨0, p⟩, tag)) : ∀ p, Q p := by
    rintro ⟨⟨i, p⟩, tag⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
    exact h p tag
  refine ⟨zero fun p _ => some_slots (sane_of_planned provider.accepted), fun m texts g => few_admitted (admitted m.1 texts g),
    zero fun p _ texts g => ?_, zero fun p _ texts g t m valid => ?_⟩ <;> dsimp only <;> rw [places]
  · exact (provider.admits ..).2 (src_admitted (admitted _ texts g))
  · obtain ⟨here, verdict⟩ := valid_in_room O V (admitted _ texts g) m valid
    exact ⟨(KL.Final.Proof.relation_iff (files.rooms.setup 0) ..).2 here, verdict⟩

end Proofs.Serves
