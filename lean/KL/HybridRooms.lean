-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridRooms.lean: the rules on the rooms are those of the model's shape. -/
import KL.HybridBody
import KL.SuperTiles
namespace KL.Super.Hybrid
open Finset Function Spec
open Lean Elab Tactic Meta in
/-- The kernel alone compares both sides. -/
elab "same_terms" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  g.assign (← mkEqRefl a)
variable {B : Batch} {i : ℕ} {w : Tensors} {W : World} {k : String}
def Part.to (P : Part) (s : Var → Var) : Part := ⟨P.kind, P.tabs.map (·.to s), P.others.to s, P.promised.to s⟩
abbrev bytesOf (w : Tensors) (i : ℕ) : Bytes := ⟨topOf w i 37⟩
abbrev live [Menu.Depth] (w : Tensors) (B : Batch) (i : ℕ) : List Part := @parts (shapeOf w) (bytesOf w i) Menu.Depth.reach (Menu.fold B) B i
theorem site_room [Shape] (j s C a b) : (site j s C a b).C.room = C.room := rfl
theorem small_room (i) : (ExpertRules.small i).C.room = Experts.latentCut.room := rfl
theorem parts_to [Menu.Depth] : (roomy B i).map (fun P => P.to ((under i P.kind).sized (topOf w i))) = live w B i := by
  rcases i with _ | i
  · unfold roomy live parts
    simp -implicitDefEqProofs only [List.map_cons, List.map_nil, List.cons.injEq, Part.to, Part.mk.injEq, and_true, true_and, Site.others, Site.root, first, closing, site_room]
    (repeat' apply And.intro) <;> as_aux_lemma => same_terms
  unfold roomy live parts mixerPart MambaRules.tabs MambaRules.ownTabs MambaRules.hashed MambaRules.stateRules MambaRules.marksTab MambaRules.gateTab MambaRules.scan MambaRules.pairs MambaRules.ahead
    AttentionRules.tabs AttentionRules.others
  obtain ⟨a, b, c, p⟩ := B; generalize Menu.Depth.reach = R; obtain ⟨_ | _⟩ := R <;>
  rcases more_is (B := ⟨a, b, c, p⟩) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> cases p <;> cases i <;>
    simp -implicitDefEqProofs only [List.map_cons, List.map_nil, List.cons.injEq, Part.to, Part.mk.injEq, and_true, true_and, ending, Site.others, Site.root, ExpertRules.others, mixing, attended, gathered, closing, site_room, small_room] <;> (repeat' apply And.intro) <;> as_aux_lemma => same_terms
theorem Part.to_rules (P : Part) (s) : (P.to s).rules = P.rules.to s := by simp [Part.rules, Part.to, Rules.all, Rules.to, Tab.to, List.map_flatMap, List.flatMap_map]
theorem onces_to : (@onces rooms ⟨2⟩ i).map (fun q => (q.1, q.2.to ((under i q.1).sized (topOf w i)))) = @onces (shapeOf w) (bytesOf w i) i := by same_terms
theorem live_le (m : Menu.Mask) : m.live w ≤ m.axis.top + 1 := (card_filter_le ..).trans_eq (card_range _)
theorem top_is {m} (h : m ∈ masks i) : topOf w i m.axis.name = m.live w - 1 := by
  have := live_le (w := w) m
  rw [show topOf w i m.axis.name = min (m.live w - 1) m.axis.top by simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl]; omega
theorem lives (h : ∀ m ∈ masks i, m.axis.name ∈ axesOf k → m.Runs W.weights ∧ 0 < m.live W.weights) : (under i k).Lives (topOf W.weights i) W := List.forall_mem_map.2 fun m c => by
  obtain ⟨c, y⟩ := List.mem_filter.1 c
  obtain ⟨r, p⟩ := h m c (of_decide_eq_true y); have := live_le (w := W.weights) m
  rw [top_is c]; exact ⟨by dsimp only; omega, fun j hj => (r.2 j hj).trans (if_congr (by omega) rfl rfl)⟩
end KL.Super.Hybrid
