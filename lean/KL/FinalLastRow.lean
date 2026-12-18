-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalLastRow.lean: what the shut row costs a request. -/
import KL.FinalMore
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
/-- **At most the last row is shut.** Requests may use all rows of the setup, or all but the last. -/
theorem atMostTheLastRowIsShut (setup : Setup) : let terms := setup.schedules.terms
    (terms.shut = 0 ∨ terms.shut + 1 = setup.longest) ∧ ∀ rows < setup.longest, terms.upTo rows = rows := by
  intro terms
  suffices k : terms.shut = 0 ∨ terms.shut + 1 = setup.longest from ⟨k, fun _ _ => by unfold Terms.upTo; split <;> omega⟩
  obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pair setup.schedules setup.layout) Lineup.length_members.1
  obtain ⟨⟨some, -⟩, -, same⟩ := (Proof.facts setup).2.2.2
  have shut : P.ends.shut = terms.shut := congrArg (·.shut) (same P m)
  have rows : min P.ends.rows (32 * P.ends.toBatch.longest) = setup.longest := congrArg (·.rows) (same P m)
  replace some : 32 ≤ setup.longest := some
  simp only [pair, pairAt, Bridge.Setup.members, Lineup.members, List.mem_append, List.mem_map, Option.mem_toList] at m
  generalize unshared _ _ = B at m; have := B.longest_is
  obtain ⟨M, -, rfl⟩ | ⟨_, k, rfl⟩ := m
  · replace shut : (if M.closes = 32 * B.longest then M.closes - 1 else 0) = _ := shut
    replace rows : min (32 * B.spans) (32 * B.longest) = _ := rows
    split at shut <;> omega
  obtain ⟨X, x, rfl⟩ | ⟨_, -, rfl⟩ | ⟨X, x, rfl⟩ := Lineup.late_cases k; swap; · exact .inl shut.symm
  all_goals
    obtain rfl : X.B = B := by revert x; cases setup.layout.lineup <;> rintro ⟨⟩; rfl
    replace shut : (if X.Z.bound ∧ X.Z.turns = 32 * X.B.longest then X.Z.turns - 1 else 0) = _ := shut
    replace rows : min (32 * X.B.spans) (32 * X.B.longest) = _ := rows
    split at shut <;> omega
end KL.Final
