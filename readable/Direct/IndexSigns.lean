-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The signs are committed. -/
import Direct.IndexStage
import Direct.IndexLayer
import Direct.Sheet
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State}
theorem spec_newSigns : Spec newSigns.V μ o s 0 0 fun x _ o' s' => Quiet o o' ∧ x.2.Picks ∧ Even x.2.key ∧ s'.Fixed x.2.key ∧
    x.2.shape = [cardCount, period] ∧ x.2.Stops [period] := fun r fine => by
  unfold newSigns.V
  wp_use spec_newSheet r fine
  rintro sheet ⟨o₁, s₁⟩ ⟨_, l1, f1, ⟨rfl, q1, y, m, -⟩, h1⟩
  wp_use spec_add_stops (r + 0) f1
  rintro x ⟨o₂, s₂⟩ ⟨_, l2, f2, ⟨stops, rfl, q2, picks, even, -, key, shape⟩, h2⟩
  wp_step; refine wp_ghost ?_
  wp_use spec_commit (r + 0) f2
  rintro _ ⟨o₃, s₃⟩ ⟨μ₃, l3, f3, ⟨q3, fixed⟩, h3⟩
  wp_use spec_hold (r + 0) f3
  rintro _ ⟨o₄, s₄⟩ ⟨_, l4, f4, ⟨rfl, rfl, q4⟩, h4⟩
  obtain ⟨y', m', e, -⟩ := l2.sheets _ y m
  simp only [Pi.zero_apply, add_zero, and_true] at h1 h2 h3 h4
  refine wp_pure ⟨_, later_trans l1 (later_trans l2 (later_trans l3 l4)), f4, ⟨q1.trans (q2.trans (q3.trans q4)), picks, even,
    ?_, shape, stops⟩,
    by simpa using h1 ∘ h2 ∘ h3 ∘ h4⟩
  rw [key, Direct.key, getElem!_def, m, ← e]; rwa [Direct.key, getElem!_def, m'] at fixed
variable {x : IndexState.V}
theorem signed (h : x.Fine s) (no : x.signs.isNone) {q : Sheet × SecretV} {s'} (new : Even q.2.key ∧ s'.Fixed q.2.key ∧
    q.2.shape = [cardCount, period] ∧ q.2.Picks) (stops : q.2.Stops [period]) : let y := { x with signs := some q }
    y.Fine s' ∧ ∀ μ μ', y.owed μ' = x.owed μ ∧ x.Debts μ := by
  have := h.early (Option.isNone_iff_eq_none.1 no)
  exact ⟨{ h with signs := by rintro _ ⟨⟩; exact new
                  stops := by rintro _ ⟨⟩; exact stops
                  early := nofun },
    fun _ _ => ⟨by simp [IndexState.V.owed, this], fun u => by simp_all⟩⟩
theorem wp_indexSigns (fine : o.Fine μ s) (h : x.Fine s) (r : F) : wp commitSigns.V (x, o, s) fun _ p => ∃ μ',
    o.Later μ s μ' p.2.1 p.2.2 ∧ p.2.1.Fine μ' p.2.2 ∧ p.1.Fine p.2.2 ∧ p.1 = { x with signs := p.1.signs } ∧ p.1.signs.isSome ∧
      Quiet o p.2.1 ∧
    (p.2.1.Holds μ' p.2.2 (r + p.1.owed μ') ∧ p.1.Debts μ' → o.Holds μ s (r + x.owed μ) ∧ x.Debts μ) := by
  unfold commitSigns.V
  refine wp_bind (wp_get (wp_ite (fun no => ?_) fun yes => wp_pure ⟨μ, later_refl, fine, h, rfl, by
    simpa [Option.isSome_iff_ne_none] using yes,
    .refl, id⟩))
  wp_use spec_newSigns (r + x.owed μ) fine
  rintro q ⟨o', s'⟩ ⟨μ', later, fine', ⟨quiet, a, b, d, e, stops⟩, holds⟩
  obtain ⟨u, v⟩ := signed h no ⟨b, d, e, a⟩ stops
  exact wp_modifyGet ⟨μ', later, fine', u, rfl, rfl, quiet, fun w => ⟨by simpa using holds (by simpa [(v μ μ').1] using w.1),
    (v μ μ).2⟩⟩
/-- **A deferred term is owed.** -/
theorem wp_deferOnIndex [Judge] {y : Owed.V} {p : PointOfU.V} (h : x.Fine s) (signs : x.signs.isSome) (fits : y.A.Fits cardCount)
    (sides : p.high.shape[0]! ≤ 2) (le : p.high.shape[1]! * block ≤ y.A.places) : wp (deferOnIndex.V y p) (x, o, s) fun _ q =>
    q.2 = (o, s) ∧ q.1.Fine s ∧ q.1 = { x with deferred := q.1.deferred } ∧ ∀ μ, let c := cardCount
      let row side i := y.A.dot y.W (y.A.signed Setting.string c (x.σ μ) side i)
      q.1.owed μ = x.owed μ + (∑ s ∈ .range p.high.shape[0]!, ∑ b ∈ .range p.high.shape[1]!, ∑ card ∈ .range c,
        ∑ l ∈ .range (block / c),
        p.high [s, b] * p.low [block / c * card + l] * row s (block * b + block / c * card + l) +
        (prime / 2 : ℕ) * y.weight [] * ∑ s ∈ .range p.high.shape[0]!, ∑ i ∈ .range y.A.places, row s i) := by
  obtain ⟨a, e, shape, term⟩ := deferOnIndex_eq fits le
  rw [e]
  refine wp_state.2 (wp_pure ⟨rfl,
    { h with early := fun u => by simp_all, terms := fun t m => (Array.mem_push.1 m).elim (h.terms t) ?_ }, rfl, fun μ => ?_⟩)
  · rintro rfl; exact ⟨fits, shape ▸ sides⟩
  · simp only [← term, IndexState.V.owed, Array.toList_push, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, shape]; rfl
end Readable.Direct
