-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The move, in the descent's words. -/
import Modular.FloorDrawn
import Modular.DescentTerms
import Modular.Move
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open KL hiding State
open Finset Sumcheck
variable [Setting] {ss : List Summand.V} {y : ℕ → Operands} {θ : Tabs F} {μ : Meanings} {o : Oracles.V} {s : State} {r left eps}
def totals (ss : List Summand.V) (y : ℕ → Operands) : Rider := fun θ => (ss.mapIdx fun n s => s.total (y n) θ).sum
def rests (ss : List Summand.V) (left : List Reduced.V) (y : ℕ → Operands) : Rider := fun θ => ((ss.zip left).mapIdx fun n q => q.1.rest q.2 (y n) θ).sum
theorem totals_eq : totals ss y θ = valueAll ss (y · · θ) := by simp only [totals, sum_mapIdx, total_value, valueAll]
theorem rests_eq (h : Moved eps ss r left) : rests ss left y θ = owedAll ss (y · · θ) left := by
  have len := h.left.length_eq
  rw [rests, sum_mapIdx, List.length_zip, ← len, min_self]
  exact sum_congr rfl fun n m => by have := mem_range.1 m; simp [rest_eq, Reduced.V.owed, this, ← len]
theorem Sumcheck.Moved.leaves (h : Moved eps ss r left) : List.Forall₂ (Leaves' (drawnAt r.length (ss.any (·.lanes.isSome)) (pointOf r)) r.length) ss left :=
  List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 h.left).imp_right fun a x u m => by
    obtain ⟨p, q, -, g, pad, -, fits⟩ := a m
    obtain ⟨kept, ne, -, -, ops, -, lanes, -⟩ := of_decide_eq_true fits
    exact leaves_of_isLeft rfl p q (by simpa using kept) ne (fun z c => (ops z (List.mem_append_right _ c)).1)
      (fun i c => by rw [Option.mem_def.1 c] at lanes; exact (of_decide_eq_true lanes).2) fun c => List.any_eq_true.2 ⟨x, (List.of_mem_zip m).1, c⟩)
theorem gains_scale (c) : (s.scale c).gains.map (· []) = gained (s.gains.map (· [])) c := by simp [State.scale, gained]
variable [Large] (fine : s.Fine) (pools : o.Fine) (plain : ∀ x ∈ ss, x.veilsAll = false)
include fine pools plain
/-- Aging.move, for the claim. -/
theorem spec_floorMove (y θ μ r) : wpS (move.V ss none false 1) o s fun x o' s' => ∃ c, After ss 1 o s c x o' s' ∧
    (∃ D : Drawn, List.Forall₂ (Leaves' D x.point.length) ss x.left) ∧
    (s'.worth μ + c * r + rests ss x.left y θ = 0 → s.worth μ + r + totals ss y θ = 0) :=
  wp_mono (spec_move fine pools plain μ r (y · · θ)) fun _ _ ⟨c, a, e⟩ => let ⟨_, m⟩ := a.moved
    ⟨c, a, ⟨_, m.leaves⟩, by rwa [totals_eq, rests_eq m]⟩
/-- Aging.move, with luck. -/
theorem wp_floorMove {J} (keys) (a : J → Values) : wpS (move.V ss none false 1) o s fun x o' s' => ∃ c, After ss 1 o s c x o' s' ∧
    ∃ D : Drawn, List.Forall₂ (Leaves' D x.point.length) ss x.left ∧ D.Shows keys a := by
  obtain ⟨G, ρ, low, zero, ne, shows⟩ := shows_of_nonzero (roundsOf ss 1) (ss.any (·.lanes.isSome)) keys a
  exact wp_mono (wp_move_nonzero fine pools plain (by convert low) zero ne) fun _ _ ⟨⟨c, k⟩, g⟩ => let ⟨_, m⟩ := k.moved
    ⟨c, k, _, m.leaves, k.rounds ▸ shows _ g⟩
end Readable.Direct.Mod
