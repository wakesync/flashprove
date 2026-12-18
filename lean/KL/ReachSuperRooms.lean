-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperRooms.lean: the rules on the rooms are those of the model's shape. After HybridRooms. -/
import KL.ReachSuperBody
import KL.HybridRooms
namespace KL.Super.Hybrid.Far
open Finset Function Spec
open KL.Reach (Deal)
variable {i : ℕ} {w : Tensors} {W : World} {k : String}
abbrev bytesOf (w : Tensors) (i : ℕ) : Bytes := ⟨topOf w i 37⟩
abbrev live [Menu.Depth] [Deal] (w : Tensors) (i : ℕ) : List Part := @parts (shapeOf w) (bytesOf w i) Menu.Depth.reach (Menu.fold room) _ i
theorem parts_to [Menu.Depth] [D : Deal] (ok : Deal.ok) : (roomy i).map (fun P => P.to ((under i P.kind).sized (topOf w i))) = live w i := by
  rcases i with _ | i
  · unfold roomy live parts Hybrid.parts
    simp -implicitDefEqProofs only [List.map_cons, List.map_nil, List.cons.injEq, Part.to, Part.mk.injEq, and_true, true_and, Site.others, Site.root, first, closing, site_room]
    (repeat' apply And.intro) <;> as_aux_lemma => same_terms
  unfold roomy live parts mixerPart
  generalize Menu.Depth.reach = R; obtain ⟨_ | _⟩ := R <;> obtain ⟨n⟩ := D <;> rcases ok with h | h | h | h <;> obtain rfl : n = _ := h <;> cases i <;>
    simp -implicitDefEqProofs only [List.map_cons, List.map_nil, List.cons.injEq, Part.to, Part.mk.injEq, and_true, true_and, ending, Site.others, Site.root, ExpertRules.others, mixing, attended, gathered, closing, site_room, small_room] <;> (repeat' apply And.intro) <;> as_aux_lemma => same_terms
theorem onces_to : (@onces rooms ⟨2⟩ i).map (fun q => (q.1, q.2.to ((under i q.1).sized (topOf w i)))) = @onces (shapeOf w) (bytesOf w i) i := by same_terms
theorem top_is {m} (h : m ∈ masks i) : topOf w i m.axis.name = m.live w - 1 := by
  have := live_le (w := w) m
  rw [show topOf w i m.axis.name = min (m.live w - 1) m.axis.top by simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl]; omega
theorem lives (h : ∀ m ∈ masks i, m.axis.name ∈ axesOf k → m.Runs W.weights ∧ 0 < m.live W.weights) : (under i k).Lives (topOf W.weights i) W := List.forall_mem_map.2 fun m c => by
  obtain ⟨c, y⟩ := List.mem_filter.1 c
  obtain ⟨r, p⟩ := h m c (of_decide_eq_true y); have := live_le (w := W.weights) m
  rw [top_is c]; exact ⟨by dsimp only; omega, fun j hj => (r.2 j hj).trans (if_congr (by omega) rfl rfl)⟩
end KL.Super.Hybrid.Far
