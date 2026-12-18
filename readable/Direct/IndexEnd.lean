-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The end of the index is sound. -/
import Direct.BooksSound
import Direct.IndexEndPlaces
import Direct.Batching
import Direct.SheetFrame
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL hiding State Mind
open Finset Direct
variable [Setting] {x : IndexState.V} {μ : Meanings} {o : Oracles.V} {s : State} {signs : SecretV}
local notation "c" => Setting.parameters.cards
theorem wp_squareSigns [Judge] (fine : s.Fine) (picks : signs.Picks) (stops : signs.Stops [period]) (μ) (r : F) :
    wp (squareSigns.V signs) s fun _ s' => ∃ δ, Gains s s' δ ∧
    (∀ μ, SquareToOne c (signs.at μ) → δ μ = 0) ∧ (Sure → r + δ μ = 0 → SquareToOne c (signs.at μ)) := by
  obtain ⟨ι, e⟩ := picks
  have two μ l : signs.at μ 2 l = signs.at μ 1 l ^ 2 := by simp [SecretV.at, e]
  let gap μ card i := signs.at μ 1 [card, i] ^ 2 - 1
  unfold squareSigns.V coinsByCard.V; wp_step
  refine wp_coinArray_if (J := Fin period) (fun _ => r) (fun i card => gap μ card i) fun w _ _ _ luck => ?_
  wp_step
  refine wp_eqCoins_if (J := Unit) (fun _ => r) (fun _ i => ∑ card ∈ range c, w [card] * gap μ card i) fun v _ _ _ _ luck' => ?_
  wp_use wp_claim ((fine.at _ _).at _ _) (Lin.sum fun _ _ => .sum fun _ _ => .left _ (by simpa only [e] using .at _ .id)) fun _ y y' u =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ m => congrArg (HMul.hMul _) (stops _ _ (.cons (mem_range.1 m) .nil) y y' u)
  rintro _ _ ⟨g, -⟩
  refine wp_mono (wp_addKnown g.fine) fun _ _ g' => ⟨fun μ => ∑ i ∈ range period, v [i] * ∑ card ∈ range c, w [card] * gap μ card i,
    (g.trans g').at.at.congr fun μ => ?_, fun μ h => sum_eq_zero fun i m => ?_, fun sure z card lt i lt' =>
      sub_eq_zero.1 ((luck sure (fun i => luck' sure (fun _ => z) () i i.2) ⟨i, lt'⟩).2 card lt)⟩
  · simp only [Pi.add_apply, two, gap, mul_sum, ← sub_eq_add_neg, ← sum_sub_distrib]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · rw [sum_eq_zero fun card m' => by simp only [gap, h card (mem_range.1 m') i (mem_range.1 m), sub_self, mul_zero], mul_zero]
theorem distinct : (l : List Matrix) → l.eraseDups.Nodup
  | [] => .nil
  | a :: l => have := List.length_filter_le (!· == a) l; List.eraseDups_cons (a := a) ▸ List.nodup_cons.2 ⟨by simp, distinct _⟩
termination_by l => l.length
/-- The books pay what the layer owes. -/
theorem pays_owed {known sheet first width a rows} (h : x.Fine s) (e : x.signs = some (sheet, signs)) (ks : known signs)
    (holds : IndexHolds (2 ^ 27) width x.kept a) (same : a.Agrees rows) : let used := bySize (x.deferred.toList.map (·.A))
    (first, .planes used) ∈ x.kept → let k := Indexed.layout.V (.planes used) first c (2 ^ 27) width
    ∀ B : Books known k (k.tensor (2 ^ 27 / c) rows), B.Owes x.owed (toPlanes.V k used x.deferred.toList signs) fun _ y => y = 0 := by
  intro used m k B
  have shape : signs.shape = _ := (h.signs _ e).2.2.1
  have mem A : A ∈ used ↔ ∃ t ∈ x.deferred, t.A = A := by simp [used, bySize, List.mem_sortBy]
  refine B.cast (toPlanes_owes B 0 ⟨ks, shape⟩ ((List.sortBy_perm ..).nodup_iff.2 (distinct _))
    (fun t u => ⟨(mem _).2 ⟨t, by simpa using u, rfl⟩, (h.terms t (by simpa using u)).2⟩) ?_) fun μ => ?_
  · rintro ⟨A, i⟩ u side lt l
    obtain ⟨hi, rfl⟩ : ∃ hi, used[i] = A := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 u)
    obtain ⟨t, mt, et⟩ := (mem _).1 (List.getElem_mem hi)
    have fits : used[i].Fits c := et ▸ (h.terms t mt).1
    obtain ⟨sized, planes⟩ := holds.planes same m hi fits lt
    refine ⟨fits, planes, fun t u => ?_, fun j hj t u => ?_⟩
    · obtain ⟨_, u', v, -⟩ := (sized 0 (by omega)).1
      cases u.symm.trans u'; exact v
    · obtain ⟨_, u', v, -⟩ := (sized (1 + j) (by omega)).1
      rw [← add_assoc] at u'; cases u.symm.trans u'
      rw [v, Matrix.planeShapes, gathers_eq fits]; interval_cases j <;> rfl
  · refine .trans (congrArg List.sum (List.map_congr_left fun t u => ?_)) (zero_add _).symm
    have fits := (h.terms t (by simpa using u)).1
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ a => sum_congr rfl fun _ b => ?_
    simp only [Matrix.dot, Matrix.signed, fun σ : Values => (placeAt_ok fits (mem_range.1 a) (mem_range.1 b) σ).2, IndexState.V.σ, e,
      Option.elim, SecretV.boxed]
    rw [if_pos (shape ▸ .cons (mem_range.1 a) (.cons (Nat.mod_lt _ (by decide)) .nil))]
theorem picks_linear (h : signs.Picks) : signs.Linear := let ⟨_, e⟩ := h; Lin.pi fun _ => by simpa only [e] using .at _ .id
theorem _root_.Readable.Direct.wp_closeIndex (fine : o.Fine μ s) (h : x.Fine s) (laid : x.Laid o) (r : F) :
    wp closeIndex.V (x, o, s) fun _ p => ∃ μ', o.Later μ s μ' p.2.1 p.2.2 ∧ p.2.1.Fine μ' p.2.2 ∧ p.1 = { x with signs := none, deferred := #[] } ∧
      p.2.1.stack = o.stack ∧ p.2.1.ending = o.ending ∧ (p.2.1.Holds μ' p.2.2 r → o.Holds μ s (r + x.owed μ) ∧ x.Debts μ) := by
  unfold closeIndex.V; wp_step
  refine wp_elim (fun _ => by wp_step) fun ⟨sheet, signs⟩ e => ?_
  wp_step
  refine wp_keepInIndex fun first m shut => ?_
  obtain ⟨k, index⟩ := indexed laid shut (.planes (bySize (x.deferred.toList.map (·.A)))) first
  obtain ⟨a, rows, holds, agrees, good⟩ := exists_rows index
  obtain ⟨-, fixed, -, picks⟩ := h.signs _ e
  rw [k.length] at k holds ⊢
  wp_use wp_squareSigns fine.state.1 picks (h.stops _ e) μ (s.worth μ + o.worth μ + (r + x.owed μ))
  rintro _ s₁ ⟨δ, g, zero, luck⟩
  wp_use pays_owed h e ⟨picks_linear picks, fixed⟩ holds agrees m (sound μ s k good) μ o s₁ r (g.toKeeps μ) rfl (fine_gains fine g).1
  rintro _ ⟨o₂, s₂⟩ ⟨μ', _, l, f, alike, rfl, back⟩
  wp_step
  refine (Exact.spec μ' (exact_held (· - 1))).use r f ?_
  rintro _ _ _ _ l' f' ⟨rfl, rfl, rfl⟩ back'
  refine ⟨_, later_trans (later_trans (fine_gains fine g).2 l) l', f', rfl, alike.1, alike.2, fun u => ?_⟩
  have := (holds_gains fine g).1 (back (back' (by simpa using u)).1)
  have square := luck sure (by linear_combination this.1)
  rw [zero μ square, add_zero] at this
  exact ⟨this, fun _ => by simpa only [IndexState.V.σ, e, Option.elim] using square⟩
end Readable.IndexEnd
