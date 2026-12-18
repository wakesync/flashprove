-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The terms on addresses close. -/
import Direct.Twins.Pages
import Direct.TilesLabels
import Direct.QueriesCloseHonest
import Direct.SheetSettle
import Direct.StageRowsTwo
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Sumcheck Deferred
variable [Setting] {terms : List Addressed.V} {n : ℕ} {o : Oracles.V} {s : State}
theorem once_pageLabels {x : Paged} {r} (long : List.length r = x.bits) : AtOnce (Paged.labelsAt.V x r) fun w => w.shape = [x.pages] ∧
    ∀ p < x.pages, w [p] = ∑ a ∈ range (2 ^ x.bits), eqAtV r a * x.labelIs p a := by
  refine once_word.bind fun w h => (AtOnce.pure (p := (· = _)) rfl).bind ?_; rintro _ rfl
  refine (AtOnce.mapM_eq fun _ _ => .pure rfl).bind ?_; rintro _ rfl
  refine AtOnce.vector.mono fun _ => .imp_right fun g p lt => (g p lt).trans ?_
  have := labelAt_eq (fun b e => wordOf x.name (2 * (x.bits * p + b) + e)) r 0
  simp only [long, zero_add] at this
  refine .trans (congrArg _ (List.map_map.trans (List.map_congr_left fun q m => ?_))) this
  have : q.2 < x.bits := by simpa [long] using List.snd_lt_of_mem_zipIdx m
  refine (if_pos (InBox.in (.cons lt .nil))).trans ?_
  simp only [onFirst_cons, onNone_nil]
  exact sum_congr rfl fun e u => (mul_comm ..).trans <| congrArg _ <| (if_pos (InBox.in (.cons lt (.cons this (.cons (mem_range.1 u) .nil))))).trans (h.2 _ (digits_lt (digits_lt lt this) (mem_range.1 u)))
/-- The move, and what follows it. -/
theorem closeAddressed_eq (fits : ∀ x ∈ terms, x.Fits) : terms = [] ∧ closeAddressed.V terms n = pure () ∨ ∃ ss Y rest,
    closeAddressed.V terms n = moving ss Y >>= rest ∧ valueAll ss Y = (terms.map (·.worth)).sum ∧ ∀ [Judge] out o (s : State), s.Fine → Moved ss out.point out.left →
      wp (rest out) (o, s) fun _ p => p.1 = o ∧ Gains s p.2 fun _ => owedAll ss Y out.left := by
  unfold closeAddressed.V; split; · exact .inl ⟨List.isEmpty_iff.1 ‹_›, rfl⟩
  refine .inr ⟨_, fun n _ => terms[n]?.elim 0 (·.operand), _, (bind_assoc ..).symm, ?_, fun out o s fine moved => ?_⟩
  · rw [valueAll, List.length_map, sum_range, ← List.sum_ofFn]
    refine congrArg _ (List.ext_getElem (by simp) fun k _ lt => ?_)
    obtain ⟨a, b, -, e, -⟩ := fits _ (List.getElem_mem (by simpa using lt : k < terms.length))
    simp [Summand.V.value, Summand.dense.V, stacked, e, overAll, List.range_succ, Addressed.V.worth]
  have left := List.forall₂_iff_zip.1 (List.forall₂_map_left_iff.1 moved.left)
  refine wp_then (wp_forGainsO (fun q _ => q.2.owed (Direct.plain q.1.weights.toArrV) fun _ => q.1.operand) fine fun ⟨x, r⟩ m s fine => ?_) fun _ p ⟨e, g⟩ =>
    wp_bind (wp_lift (wp_point_all fun _ _ _ _ _ => wp_pure ⟨e, (g.to_at ..).congr fun _ => ?_⟩))
  · obtain ⟨a, b, d, e, j⟩ := fits x (List.of_mem_zip m).1
    obtain ⟨is, -, rounds, -⟩ := left.2 m
    have w := is.weights 2; have p := is.points
    simp [Summand.placed.V, Summand.masked.V, Summand.dense.V, stacked, e, Summand.V.weight, Summand.V.eq, Summand.rounds.V, Dim.point.V] at w p rounds
    refine wp_bind (wp_lift (wp_define fun v _ hv => wp_bind (wp_lift (wp_mono ((once_pageLabels (by simp [p]; omega)).gives _) ?_))))
    rintro z _ ⟨rfl, -, hz⟩
    refine wp_bind (wp_lift (wp_mono (wp_addKnown fine) fun _ _ g => wp_pure ⟨rfl, rfl, g.congr fun _ => ?_⟩))
    rw [sum_congr rfl fun k m => by rw [hv _ (.cons (mem_range.1 m) .nil), hz k (j ▸ mem_range.1 m)]]
    simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, Direct.plain, Summand.dense.V, stacked, e, d, j, p, overAll, List.range_succ, Addressed.V.operand,
      mul_sum, sum_mul, sum_comm (t := range x.region.labels.pages), sum_comm (s := range (2 ^ _))]
    iterate 3 refine sum_congr rfl fun _ _ => ?_
    refine sum_congr rfl fun k m => ?_
    rw [show Reduced.eq.V r 2 k = _ from by simpa [Reduced.eq.V] using w.2 k (mem_range.1 m), ← eqAtV_take (by omega), List.drop_zero]; ring
  · rw [owedAll, List.length_map, sum_range, ← List.sum_ofFn]
    refine congrArg _ (List.ext_getElem (by simp [left.1]) fun k _ lt => ?_)
    simp at lt
    simp [left.1 ▸ lt]; rfl
variable (fits : ∀ x ∈ terms, x.Fits)
include fits
theorem spec_closeAddressed {μ} : Spec (closeAddressed.V terms n) μ o s (terms.map (·.worth)).sum 0 fun _ _ _ _ => True := fun r fine => by
  obtain ⟨rfl, e⟩ | ⟨ss, Y, rest, e, value, last⟩ := closeAddressed_eq (n := n) fits <;> rw [e]
  · exact wp_pure ⟨μ, later_refl, fine, trivial, (⟨·, trivial⟩)⟩
  refine wp_bind (wp_bind (wp_lift (wp_ghost ((spec_move Y).use r fine fun a μ₁ o₁ s₁ l f ⟨_, _, m⟩ b => wp_mono (last a o₁ s₁ f.state.1 m) ?_))))
  rintro _ ⟨_, _⟩ ⟨rfl, g⟩
  exact ⟨μ₁, later_trans l (fine_gains f g).2, (fine_gains f g).1, trivial, fun z => value ▸ b (by simpa using (holds_gains f g).1 z)⟩
attribute [-instance] Readable.Direct.decoded in
theorem serves_closeAddressed {A : Aim} {L} : Serves A (closeAddressed.V terms n) o s L (fun _ _ => (terms.map (·.worth)).sum) 0 fun _ _ _ _ => True :=
  serves_of fun sure => by
  let _ := A.judge
  obtain ⟨rfl, e⟩ | ⟨ss, Y, rest, e, value, last⟩ := closeAddressed_eq (n := n) fits <;> rw [e]
  · exact hp_pure ⟨.refl sure, trivial⟩
  refine hp_bind (serves_moving.use sure fun a o₁ s₁ L₁ w ⟨_, _, m⟩ => let ⟨_, _, f⟩ := w.sure.shape; hp_of (last a o₁ s₁ f.state.1 m) ?_)
  rintro _ ⟨_, _⟩ ⟨rfl, g⟩
  exact ⟨value ▸ w.trans (went_gains w.sure g), trivial⟩
end Readable.Direct
