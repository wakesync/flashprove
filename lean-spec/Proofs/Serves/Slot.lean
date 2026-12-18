-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Long.Verdicts
import Proofs.Serves.Files

/-! The bits at a client's slot are the bits of its request. -/

namespace Proofs.Serves
open Statements Proofs.Witnesses

open KL KL.Final in
/-- With plans that pass, the bits at the slot of a valid request are its verdict. A restricted variant has whole slots. -/
theorem slotRight {kinds} (rooms : Rooms kinds) (planned : ∃ plans first, rooms.last = 0 ∧ (rooms.setup 0).Planned (plans 0) ∨ rooms.Planned plans first)
    (w : rooms.Weights) (s : rooms.Safeguard) (i m requests) (ok : (rooms.setup i).Admitted m requests) (slot) (lt : slot < requests.length) :
    let text := (System.texts requests).getD slot ([], []); let S := rooms.setup i
    S.ValidOutput (w.at i) text.1 text.2 → S.IsVerdict (w.at i) (s.at i) text.1 text.2 (S.shownAt slot (S.wholeVerdict m (w.at i) (s.at i) (System.texts requests) slot)) := by
  intro text S valid
  have few {F : PublicFiles} {m l} (h : F.Admitted m l) : l.length ≤ F.schedules.slots := by obtain ⟨_, _, _ | _⟩ := F <;> exact h.1
  obtain ⟨X, first, ⟨one, planned⟩ | planned⟩ := planned
  · obtain rfl : i = 0 := Fin.ext (by have : i.1 < rooms.last + 1 := i.2; show i.1 = 0; omega)
    obtain ⟨P, -⟩ := ((nothingIsEmpty (rooms.setup 0)).2.2.2.2.2 _ planned).2.2 ⟨w⟩ fun _ => []
    exact (shownVerdict_isTheVerdict P _ _ m requests ok slot (lt.trans_le (few ok))).2 valid
  by_cases f : first i
  · have whole : ¬S.shared := by
      have k := ((Rooms.Proof.sizes planned).2 i).2
      rw [f] at k; replace k := (of_decide_eq_true k).2
      split at k <;> exact (of_decide_eq_true k).2.2.1
    rw [PublicFiles.shownAt_eq _ (Final.Proof.unclassified S whole)]
    exact (shownVerdict_atWholeSlots S whole _ _ m _ slot).2 valid.1
  obtain ⟨C, ⟨-, e, -⟩, -⟩ := Rooms.nothingIsEmpty X first planned (.inr ⟨w⟩) fun _ => []
  have fits := Rooms.Proof.fitted C ⟨i, m⟩ (w, s) requests (absurd · (e ▸ f)) ok
  have r := (Rooms.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each i
  have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch i w) (fits.met []) (lt.trans_le (fits.met []).1)
  have e := (r.2 i (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m w.1
  erw [Guarded.bare_full (S := C.troupe.S) s] at e
  have right : C.troupe.best.right (w, s) ⟨i, m⟩ text.1 text.2 _ := Eq.mp (congrFun₃ e _ _ _).symm (shown ((Rooms.Proof.relation_iff C w i m _ _).2 valid))
  exact (Final.Proof.right_iff _ (w.at i) (s.at i) ..).1 ((congrFun₃ (congrFun₂ (Rooms.Proof.same (Rooms.Proof.own C i) (m := m) (m' := m) .rfl (w := w) (w' := w.at i) rfl).2 w.1 s.1) ..).mp right)

theorem slot_verdict {scope} [Proofs.KnownOutputs scope] (V : ParsedVerifierDescription scope) [k : V.Faithful] {w g p c x y} {texts : List (List ℕ × List ℕ)} {s : ℕ} (a : V.iop.Admitted p (texts.map fun t => ⟨t.1.tail, t.2, 0⟩))
    (text : texts[s]? = some (c :: x, y)) (ok : V.iop.ValidOutput w (c :: x) y) : s < V.iop.maxBatchSize p ∧ V.iop.bitsAt p w g texts s = V.iop.bits p w g (c :: x) y := by
  have lt : s < V.iop.maxBatchSize p := (List.getElem?_eq_some_iff.1 text).1.trans_le (few_admitted a)
  have here := (valid_in_room V.full_outputsAgree V.verdicts (secrets := (w, g)) a (List.mem_of_getElem? text) ok).1
  have src := src_admitted a
  have e : KL.System.texts (requestsFor texts) = texts := texts_requestsFor texts
  have k := slotRight V.rooms k.planned (V.weightsEquiv w) (V.safeguardEquiv g) p.1 _ _ src s ((List.getElem?_eq_some_iff.1 text).1.trans_eq (by simp [requestsFor]))
  rw [e, List.getD_eq_getElem?_getD, text] at k
  refine ⟨lt, .trans ?_ ((V.verdicts.isVerdict p w g _ _ rfl rfl _ _ (here.1.2.2.more (KL.Final.Proof.facts (V.rooms.setup p.1)).2.2.2.1.2.1) _).1 (k here))⟩
  dsimp only [ParsedVerifierDescription.iop]
  refine (withSecrets_eq ((V.weightsEquiv w).at p.1) ((V.safeguardEquiv g).at p.1) _).trans ?_
  erw [show KL.Final.PublicFiles.readPlaces _ _ = some (V.placeEquiv p.1 p.2) from V.placeEquiv_same p.1 p.2]; rfl

end Proofs.Serves
