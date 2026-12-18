-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The move and the ring, in the descent's words. -/
import Direct.FloorDrawn
import Direct.DescentTerms
import Direct.Move
import Direct.StageRing
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
variable [Setting] {ss : List Summand.V} {y : ℕ → Operands} {θ : Tabs F} {μ : Meanings} {o : Oracles.V} {s : State} {r left}
def totals (ss : List Summand.V) (y : ℕ → Operands) : Rider := fun θ => (ss.mapIdx fun n s => s.total (y n) θ).sum
def rests (ss : List Summand.V) (left : List Reduced.V) (y : ℕ → Operands) : Rider := fun θ => ((ss.zip left).mapIdx fun n q => q.1.rest q.2 (y n) θ).sum
theorem totals_eq : totals ss y θ = valueAll ss (y · · θ) := by simp only [totals, sum_mapIdx, total_value, valueAll]
theorem rests_eq (h : Moved ss r left) : rests ss left y θ = owedAll ss (y · · θ) left := by
  have len := h.left.length_eq
  rw [rests, sum_mapIdx, List.length_zip, ← len, min_self]
  exact sum_congr rfl fun n m => by have := mem_range.1 m; simp [rest_eq, Reduced.V.owed, this, ← len]
theorem Sumcheck.Moved.leaves (h : Moved ss r left) : List.Forall₂ (Leaves' (drawnAt r.length (ss.any (·.lanes.isSome)) (pointOf r)) r.length) ss left :=
  List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 h.left).imp_right fun a x u m => by
    obtain ⟨p, q, -, kept, ne, ops, lanes⟩ := a m
    exact leaves_of_isLeft rfl p q kept ne ops lanes fun c => List.any_eq_true.2 ⟨x, (List.of_mem_zip m).1, c⟩)
/-- Floor.move, for the claim. -/
theorem spec_floorMove : Spec (move.V ss none false 1) μ o s (ss.mapIdx fun n x => x.total (y n) θ).sum
    (fun out _ => ((ss.zip out.left).mapIdx fun n q => q.1.rest q.2 (y n) θ).sum) fun x _ o' _ => Still o o' ∧ ∃ D : Drawn, List.Forall₂ (Leaves' D x.point.length) ss x.left := fun r h =>
  wp_mono (spec_move (y · · θ) r h) fun _ _ ⟨μ', a, b, d, e⟩ => ⟨μ', a, b, ⟨d.1, _, d.2.2.leaves⟩, by beta_reduce at e; rwa [← totals_eq, ← rests_eq d.2.2] at e⟩
/-- Floor.move, with luck. -/
theorem wp_floorMove {J} (keys) (a : J → Values) (fine : o.Fine μ s) : wpS (move.V ss none false 1) o s fun x o' s' => ∃ μ',
    o.Later μ s μ' o' s' ∧ o'.Fine μ' s' ∧ Still o o' ∧ ∃ D : Drawn, List.Forall₂ (Leaves' D x.point.length) ss x.left ∧ D.Shows keys a := by
  obtain ⟨G, ρ, low, zero, ne, shows⟩ := shows_of_nonzero (roundsOf ss 1) (ss.any (·.lanes.isSome)) keys a
  exact wp_mono (wp_move_nonzero fine (by convert low) zero ne) fun _ _ ⟨μ', l, f, still, len, moved, g⟩ =>
    ⟨μ', l, f, still, _, moved.leaves, len ▸ shows _ g⟩
variable {wholes : List (Atom.V × ℕ)} {ys : List Readable.Whole} {z : Operands}
theorem ringTerm_eq {x} : ringTerm ys z x θ = Ring.left ys (z · θ [·, ·, ·, ·]) x := by rw [ringTerm, sum_mapIdx]; rfl
/-- Bounds on the wholes are bounds on the ring's tensors. -/
theorem Tested.each (h : Tested wholes ys z) {P : ℕ → ℕ → F → Prop} (zero : ∀ a b, P a b 0) :
    Ring.Each ys (z · θ [·, ·, ·, ·]) cardCount (fun i => P ys[i]!.bits ys[i]!.reach) ↔
    ∀ a ∈ wholes, ∀ η, InRange η → P a.2 a.1.reach (a.1.val θ (a.1.axes.map η)) := by
  have len : ys.length = wholes.length := by simpa using congrArg List.length h.bits
  rw [List.forall_mem_iff_forall_getElem]
  refine forall_congr' fun i => (imp_congr_left (by rw [len])).trans (forall_congr' fun lt => ?_)
  have lt' : i < ys.length := len ▸ lt
  have bits : ys[i].bits = wholes[i].2 := by simpa [lt, lt'] using congrArg (·[i]?) h.bits
  have reach : ys[i].reach = wholes[i].1.reach := by simpa [lt, lt'] using congrArg (·[i]?) h.reach
  beta_reduce; rw [h.all i _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lt') θ _ (zero ..), getElem!_pos ys i lt', bits, reach]
  exact ⟨by rintro k _ (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ⟨⟩⟩⟩⟩⟩); exact k _ a _ b _ c _ d,
    fun k _ a _ b _ c _ d => k _ (.cons a (.cons b (.cons c (.cons d .nil))))⟩
/-- Rings: a true claim bounds the wholes. -/
theorem spec_floorRing (h : Tested wholes ys z) : Spec (ringTest.V ys) μ o s 0 (fun x _ => ringTerm ys z x θ) (fun x _ _ _ => x.2.1.length = ys.length)
    fun _ _ => ∀ a ∈ wholes, ∀ η, InRange η → Small (2 ^ a.1.reach) (a.1.val θ (a.1.axes.map η)) := fun r f =>
  wp_mono (spec_ringTest (z · θ [·, ·, ·, ·]) r f) fun _ _ ⟨μ', a, b, d, e⟩ => ⟨μ', a, b, d, fun k => (e (by beta_reduce; rwa [← ringTerm_eq])).imp_right
    (h.each (P := fun _ n => Small (2 ^ n)) fun _ _ => ⟨0, by simp, by simp, by simp⟩).1⟩
end Readable.Direct
