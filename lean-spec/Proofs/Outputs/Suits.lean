-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalProof

namespace Proofs.Outputs
open KL KL.Final KL.Klv KL.Bridge KL.Ends

/-- Accepted files have passed the tests of their function's settings. -/
theorem suits_at (S : KL.Final.Setup) : S.layout.lineup.suits (unshared S.schedules S.layout) ∨ S.layout.lineup.suits (packedBatch S.schedules) := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, _ | _⟩, yes, _⟩ := S <;> obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes <;>
    have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
  · exact .inl (flat_facts T.unfed _ (pair_parts _ _ r).1).1.2.1.1
  · have c : sharedFaults T.unfed L once batch = [] := r
    obtain ⟨-, -, -, -, z, -⟩ := (packed_facts _ _ c).1
    exact .inr z.1
  · exact .inl (flat_facts (Says.Further.full T.thin.unfed) _ (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1).1.2.1.1
  · replace r : X.sharedFaults T.thin.unfed L once batch = [] := r
    unfold Says.Further.sharedFaults at r; split at r
    · exact .inl (flat_facts (Says.Further.full T.thin.unfed) _ (Says.Further.behind_facts r).1).1.2.1.1
    obtain ⟨⟨-, -, -, -, z, -⟩, -⟩ := packed_sizes _ _ (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2
    exact .inr z.1

theorem suits (S : KL.Final.Setup) : ∃ B, S.layout.lineup.suits B := (suits_at S).elim (⟨_, ·⟩) (⟨_, ·⟩)

/-- The slots of a class have one of three lengths. -/
theorem menu_spans (S : KL.Final.Setup) {G D} (h : S.layout.lineup = .menu G D) (near : G.far = false := by rfl) : Bridge.reach S.schedules S.layout ∈ [32, 128, 256] := by
  have seats {B} (k : S.layout.lineup.suits B) : @Menu.seats B G.reach := by
    rw [h] at k; exact (of_decide_eq_true (Bool.and_eq_true_iff.1 (Lineup.suits_ok k (.inl near))).1).1
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  obtain k | k := suits_at S <;> have := seats k
  · exact this.imp_right (·.2)
  replace : S.schedules.spans = 32 ∨ _ ∧ (S.schedules.spans = 128 ∨ S.schedules.spans = 256) := this
  rw [Bridge.reach, if_neg (by rw [h]; simp only [Lineup.spread, near, Bool.false_eq_true, false_or]; omega)]
  split <;> omega

theorem menu_checked (S : KL.Final.Setup) {G D} (h : S.layout.lineup = .menu G D) (near : G.far = false := by rfl) : ∃ B, @Menu.checked G D B := by
  obtain ⟨B, k⟩ := suits S
  rw [h] at k
  exact ⟨B, (Bool.and_eq_true_iff.1 (Lineup.suits_ok k (.inl near))).1⟩

end Proofs.Outputs
