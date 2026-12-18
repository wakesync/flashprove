-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalLong
import Proofs.Setup.Facts

/-! The shapes of batches that accepted files can have. -/

open Statements
open PlacementEq (shape)

namespace Proofs.Setup
variable (S : KL.Final.Setup)

open KL KL.Bridge KL.Klv KL.Final KL.Final.Proof in
theorem classified_iff : S.classifier.isSome ↔ S.shared ∧ S.schedules.spans = 0 := by
  refine ⟨fun h => ⟨(KL.Final.Proof.behind S h).1, (KL.Final.Proof.behind S h).2.1⟩, fun ⟨s, z⟩ => ?_⟩
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, F, _⟩, yes, _⟩ := S; cases s
  replace z : T.spans = 0 := z
  show (F.bind fun _ => T.terms.prompted).isSome
  have h := (before_ok ((congrFun (ahead_eq _) ()).symm.trans (Option.some_get yes).symm)).2.2.2.2
  rcases F with _ | ⟨F, a⟩ <;> have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
  · replace r : sharedFaults T.unfed L once batch = [] := r
    obtain ⟨-, -, -, ⟨s, -⟩, -⟩ := of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1)
    have : T.unfed.spans = 0 := z
    omega
  · replace r : F.sharedFaults T.thin.unfed L once batch = [] := r
    unfold Says.Further.sharedFaults at r; rw [if_pos (show T.thin.unfed.spans = 0 from z)] at r
    exact Option.isSome_of_any
      (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2)).2.2.2

theorem clients : 0 < (shape S).usableSlots ∧
    ((shape S).usableSlots ≠ (shape S).slots ↔ S.further.isSome ∧ (shape S).classifier.isSome) := by
  have e : (S.further.isSome ∧ (shape S).classifier.isSome) ↔ S.classifier.isSome := by
    unfold KL.Final.PublicFiles.classifier; cases S.further <;> simp [batchShapeOf]
  rw [e, show (shape S).slots = S.schedules.slots from rfl]
  by_cases c : S.classifier.isSome
  · have half := (KL.Final.Proof.behind S c).2.2.1
    rw [show (shape S).usableSlots = S.schedules.slots / 2 from if_pos ((classified_iff S).1 c)]
    exact ⟨half, iff_of_true (by omega) c⟩
  · have n := (classified_iff S).not.1 c
    rw [show (shape S).usableSlots = S.schedules.slots from if_neg n]
    refine ⟨?_, iff_of_false (by simp) c⟩
    by_cases s : S.shared
    exacts [(KL.Final.Proof.bySpans S s fun z => n ⟨s, z⟩).2.1.1, KL.Final.Proof.someSlot S s]

theorem tracks (many : (shape S).track ≠ 1) :
    S.layout.lineup.spread = false ∧ 32 ≤ (shape S).track ∧ 8 * (shape S).track ∣ (shape S).slots := by
  have k : S.shared ∧ S.schedules.spans ≠ 0 := by_contra fun k => many (if_neg k)
  obtain ⟨-, ⟨-, d⟩, l, near, -⟩ := KL.Final.Proof.bySpans S k.1 k.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at l
  rw [show (shape S).track = S.schedules.spans from if_pos k, Nat.mul_comm]
  exact ⟨near, by omega, Nat.dvd_of_mod_eq_zero d⟩

theorem earliest (j) (lt : j < (shape S).track) :
    (shape S).earliest j = if j < 32 ∨ 64 < (shape S).track then 0 else if j < 48 then 24 else 32 := by
  by_cases k : S.shared ∧ S.schedules.spans ≠ 0; swap
  · rw [show (shape S).track = 1 from if_neg k] at lt
    exact (if_neg k).trans (if_pos (.inl (by omega))).symm
  obtain ⟨s, z⟩ := k
  obtain ⟨zero, lengthy, some⟩ := (PlacementEq.sizes S s).2 z
  obtain ⟨f, ⟨pos, d⟩, -, near, least⟩ := KL.Final.Proof.bySpans S s z
  rw [shape, s, PlacementEq.track_is z] at lt ⊢
  by_cases b : 64 < S.schedules.spans
  · have r : KL.Bridge.reach S.schedules S.layout = S.schedules.spans := by
      simp [KL.Bridge.reach, near, b, lengthy b, show ¬S.schedules.spans ≤ 1 by omega]
    rw [if_pos (.inr b), ← Nat.le_zero, PlacementEq.earliest_le z]
    intro q m
    have := Nat.le_of_dvd pos (Nat.dvd_of_mod_eq_zero d)
    have := (f.2.resolve_left z j (by omega)).2 q m
    rwa [Nat.mod_eq_of_lt lt, zero j (by omega)] at this
  · obtain ⟨q, m⟩ := List.exists_mem_of_ne_nil _ some
    have e (q m) := least q m j lt (by omega)
    simp only [KL.Spec.least, KL.Spec.Reach.short_spans] at e
    simp only [b, or_false]
    exact le_antisymm ((PlacementEq.earliest_le z _ _).2 fun q m => (e q m).le)
      ((e q m).ge.trans ((PlacementEq.earliest_le z _ _).1 le_rfl q m))

/-- The first `R` slots of each track are one run, and each other slot is alone. -/
def firstRuns (B : BatchShape) (R : ℕ) (pos : 0 < B.track) (early : ∀ j < B.track, B.earliest j ≤ if j < R then 0 else j) :
    BatchLayout B where
  start k := if k < B.slots ∧ k % B.track < R then B.track * (k / B.track) else k
  runs k := by
    have := Nat.div_add_mod k B.track
    by_cases c : k < B.slots ∧ k % B.track < R; swap
    · exact .inl (if_neg c)
    by_cases z : k % B.track = 0
    · exact .inl ((if_pos c).trans (by omega))
    obtain ⟨a, b⟩ := PlacementEq.pred_parts pos z
    exact .inr ⟨c.1, z, by rw [if_pos c, if_pos ⟨by omega, by omega⟩, a]⟩
  late k lt := (early _ (Nat.mod_lt _ pos)).trans (by by_cases c : k % B.track < R <;> simp [c])

theorem fullBatches : ∃ p : BatchLayout (shape S), ∀ requests : List ClientRequest, requests.length ≤ (shape S).usableSlots →
    (∀ k, ∀ r ∈ requests[k]?, ((shape S).track ∣ k →
      (request (0 :: r.prompt) r.output).Fits (shape S).tokens ((shape S).longestIn (shape S).reach) (shape S).firstToken) ∧
      (¬(shape S).track ∣ k → r.output = [])) → p.Admits requests := by
  have early := earliest S; have many := tracks S
  have few : (shape S).usableSlots ≤ (shape S).slots := by simp only [batchShapeOf]; split <;> omega
  generalize shape S = B at *
  have pos : 0 < B.track := by by_cases o : B.track = 1; omega; have := (many o).2.1; omega
  let R := if 64 < B.track then B.track else 32
  refine ⟨firstRuns B R pos fun j lt => by rw [early j lt]; simp only [R]; split_ifs <;> omega, fun l le h => ⟨le, fun k r m => ?_⟩⟩
  obtain ⟨first, other⟩ := h k r m
  dsimp only; split
  · next o => have := first (o ▸ one_dvd k); rwa [BatchShape.reach, if_pos o] at this
  next o =>
  intro takes
  obtain ⟨-, wide, whole⟩ := many o
  have d : B.track ∣ k := by_contra fun n => by have := takes.2.2.1; simp [request, other n] at this
  have reach : B.reach ≤ 32 * R := by
    rw [BatchShape.reach, if_neg o, Nat.count_eq_card_filter_range]
    refine Nat.mul_le_mul_left _ ((Finset.card_le_card fun j => ?_).trans_eq (Finset.card_range R))
    simp only [Finset.mem_filter, Finset.mem_range, R]
    rintro ⟨lt, e⟩; rw [early j lt] at e; split_ifs at e ⊢ <;> omega
  have short : ((request (0 :: r.prompt) r.output).text.length + B.question - 1) / 32 < R := by
    obtain ⟨-, -, a, b, -⟩ := first d; unfold BatchShape.longestIn at b; omega
  generalize ((request (0 :: r.prompt) r.output).text.length + B.question - 1) / 32 = x at short
  have inTrack : x < B.track := by simp only [R] at short; split_ifs at short <;> omega
  have lt : k < B.slots := ((List.getElem?_eq_some_iff.1 m).1.trans_le le).trans_le few
  have room := Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_of_mul_left_dvd whole) d)
  obtain ⟨g, rfl⟩ := d
  refine (if_pos ⟨by omega, by rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt inTrack]⟩).trans ?_
  rw [Nat.mul_add_div pos, Nat.div_eq_of_lt inTrack]; rfl

end Proofs.Setup
