-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commit proofs of integer functions show format and shape. -/
import Direct.Once
import Direct.TidyKey
import Direct.IndexStart
import Direct.BatchDoorKinds
import Direct.CommitProof
noncomputable section
namespace Readable.Direct
open KL KL.Klv KL.Bridge Model
section
variable [M : Outline] {f : Frame} {width file : ℕ} {oracles : List (List Shape × Kept)} {format} {C : Values → Prop}
omit M in
theorem stack_twin [Setting] {proof v limbs} (h : Starts f 1) (z : indexZ ∈ Setting.shown) (a : den .bare proof v) :
    den .bare (stackSteps (f.stack 1 width) (startIndex file) file proof limbs none)
      (stackSteps.V (f.stackV 1 width) (startIndex.V file ⟨⟨[2], Setting.start indexZ⟩, none⟩) file v limbs none) := by
  have := startIndex.den (ω := .bare) _ le_rfl _ _ (den_refl _ file) _ le_rfl _ _ (den_start (ns := [2]) z (by decide))
  exact den_app (den_app (den_app (den_app (den_app (den_app stackSteps.den (den_stack h)) this) (den_refl ..)) a) (den_refl ..)) .none
omit M in
theorem stack_proves {proof limbs} (cards : f.cards = 8) (cut : limbs = 1 ∨ 8 * limbs * width ∣ f.length)
    (h : ∀ [Setting], cardCount = 8 → ∃ v, den .bare proof v ∧ ∀ μ i (o : Oracles.V) s t, o.Fine μ s → Stand.IFine i μ o s →
      let z := { (default : Stack.V) with width, limbs, oracle := f.oracle 1 t }; o.stack[0]? = some z →
      wp (toTheEnd.V file v none) (i, o, s) fun t _ => Tied t z.oracle ∧ C (stackRows z)) :
    ProvesOnce ⟨.seldom f.cards true true, onStack f width file proof limbs⟩ f C := by
  refine ⟨⟨rfl, rfl⟩, _, rfl, fun _ e s z => ?_⟩
  have c : cardCount = 8 := by rw [cardCount, e]; exact cards
  obtain ⟨v, a, h⟩ := h c
  refine ⟨_, stack_twin s (z rfl) a, fun parted near => wp_then (wp_stackV parted) ?_⟩
  have fits : ∀ A ∈ matrices, A.Fits cardCount := c ▸ Matrix.listed_fit
  rintro _ _ ⟨rfl, new, t, rfl⟩
  refine wp_then (wp_startIndex fits rfl) ?_
  rintro ⟨y, i⟩ _ ⟨rfl, signs, deferred, begins, k⟩
  obtain ⟨indexes, fine⟩ := k (near rfl _ begins.code.2.2)
  refine wp_run' (wp_run' (h 0 _ _ _ t (fine_start start_fine (by rw [c, e]; exact ⟨by decide, .tail _ (.head _)⟩) ?_)
    ⟨⟨signs ▸ nofun, signs ▸ nofun, fun _ => deferred, deferred ▸ by simp⟩, begins.laid fits rfl indexes⟩ rfl))
  simp only [List.push_toArray, List.mem_toArray, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨⟨fun μ x s => ?_, rfl, rfl⟩, ⟨fun _ _ _ => by constructor; exact (absurd rfl ·); all_goals simp [default, Stack.blank.V], rfl, rfl⟩, ⟨fine, congrArg (·.tested) begins.new, congrArg (·.promised) begins.new⟩, by simp⟩
  obtain rfl | cut := cut; · exact new.1 ..
  exact { new.1 μ x s with oracle r := ((new.1 μ x s).oracle r).imp_right (.imp_right (.imp_left fun _ => c ▸ cut)), live _ := by simp [default, Stack.blank.V] }
theorem format_twin [Setting] {v} (a : den .bare oracles (plainly oracles)) (b : den .bare format v) :
    den .bare (proveFormat f oracles format fun _ _ => pure ()) (proveFormat.V f (plainly oracles) v fun _ _ => pure ()) := by twin
theorem commit_proves (sizes : M.cards = 8 ∧ f.cards = 8 ∧ 0 < f.randomness ∧ f.rows.sum ≠ 0)
    (h : ∀ [Setting], den .bare oracles (plainly oracles) ∧ ∃ v, den .bare format v ∧ States f oracles v C) :
    ProvesOnce (commitProof f width oracles format file) f C := stack_proves sizes.2.1 (.inl rfl) fun c => let ⟨a, _, b, st⟩ := h
  ⟨_, format_twin a b, fun _ _ _ _ _ fine index first => wp_toTheEnd st ⟨c.trans sizes.1.symm, sizes.2.1.trans sizes.1.symm⟩ fine index first
    ⟨rfl, sizes.2.2.1, one_pos, by simp [Frame.oracle, sizes]⟩ (Nat.sub_le ..)⟩
theorem guard_proves (fit : guardFits) (v : 0 < M.terms.vocabulary) (rows : guardFrame.rows.sum ≠ 0) :
    ProvesOnce (guardProof file) guardFrame fun s => RowsFit (rawAt s 0) (rawAt s 1) :=
  have c := (of_decide_eq_true fit).2.1.1
  commit_proves ⟨c, c, Nat.two_pow_pos 20, rows⟩ ⟨.cons guardRows.den .nil, _, guardFormat.den, states_guard fit v⟩
theorem guard_twinned : OnceTwinned (guardProof file) guardFrame :=
  ⟨⟨rfl, rfl, rfl⟩, _, rfl, fun h z => ⟨_, stack_twin h (z rfl) (format_twin (.cons guardRows.den .nil) guardFormat.den)⟩⟩
end
variable [M : Model] {file : ℕ}
theorem model_twinned : OnceTwinned (modelProof file) modelFrame :=
  ⟨⟨rfl, rfl, rfl⟩, _, rfl, fun h z => ⟨_, stack_twin h (z rfl) (format_twin den_modelRows Format.model.den)⟩⟩
theorem model_proves (fit : modelFits) (c : M.cards = 8) (rows : modelFrame.rows.sum ≠ 0) :
    ProvesOnce (modelProof file) modelFrame fun w => (Ends.Model.ofTen M.settings).Format (weightsIn w) :=
  commit_proves ⟨c, c, Nat.two_pow_pos 20, rows⟩ ⟨den_modelRows, _, Format.model.den, states_model fit⟩
/-- The meaning asks what the texts state. -/
structure AsStated (R : Meaning) : Prop where
  (fit : modelFits ∧ guardFits) (vocabulary : 0 < M.terms.vocabulary)
  (format : ∀ w, R.Format w ↔ (Ends.Model.ofTen M.settings).Format (weightsIn w)) (shaped : ∀ s, R.Shaped s ↔ RowsFit (rawAt s 0) (rawAt s 1))
theorem AsStated.proves {R file'} (h : AsStated R) (rows : modelFrame.rows.sum ≠ 0 ∧ guardFrame.rows.sum ≠ 0) :
    ProvesOnce (modelProof file) modelFrame R.Format ∧ ProvesOnce (guardProof file') guardFrame R.Shaped :=
  ⟨(model_proves h.fit.1 (of_decide_eq_true h.fit.2).2.1.1 rows.1).mono fun w => (h.format w).2,
    (guard_proves h.fit.2 h.vocabulary rows.2).mono fun s => (h.shaped s).2⟩
variable {T : Papers} {L : Bridge.Setup} {S : Ends.Model} {Y} (fit : modelFits ∧ guardFits) (laid : L.toLayout = laidOut)
  (one : Roll.Single L S Y) (format : ∀ B q, (S.at B q).Format = (Ends.Model.ofTen M.settings).Format) (same : Matches (S.at Ends.oneSlot T.terms.toManner))
  (ok : let D := S.at Ends.oneSlot T.terms.toManner; D.ok ∧ D.question ≠ 0) (v : 0 < M.terms.vocabulary)
include laid one format
theorem format_pair (w) : (pairMeaning T L).Format w ↔ (Ends.Model.ofTen M.settings).Format (weightsIn w) := by
  show Bridge.Whole L.toLayout _ w ↔ _; rw [laid, Bridge.pair, one.pair, ← format]; exact whole_iff ..
include fit same ok v
theorem stating_stock (none : M.terms.prompted = none) : AsStated (pairMeaning T L) := ⟨fit, v, format_pair laid one format,
  fun s => guards_iff fit.2 s (laid ▸ only_guard :) (one.pair ..) same ok none⟩
/-- Further settings that make no number and no pattern public. -/
theorem stating_further {X : Says.Further} (k : X.toFacts.ok (S.at Ends.oneSlot T.terms.toManner) (Says.Further.cut T L))
    (bare : X.steps.shown = [] ∧ X.reads.getD 0 none = none ∧ X.thresholds.getD 0 none = none ∧ X.counts.getD 0 none = none ∧ X.first = none) :
    AsStated (X.meaning T L) := by
  refine ⟨fit, v, fun w => (and_iff_left ?_).trans (format_pair laid one format w), fun s =>
    shaped_iff fit.2 s (laid ▸ only_guard :) (one.pair ..) same ok k bare.1 bare.2⟩
  have := one.late Ends.oneSlot 0; unfold Says.Further.Fixed Ends.Lineup.late at *
  cases e : L.lineup.whole Ends.oneSlot 0; exacts [trivial, by simp [e] at this]
end Readable.Direct
