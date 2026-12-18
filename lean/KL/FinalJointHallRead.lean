-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJointHallRead.lean: klq's count of links gives a seat's room on a master of its own. -/
import KL.FinalJointHallCheck
namespace KL.Final
open KL.Klv
/-- Two links under the count that klq prints, the skipped entries of either master's tail cover the places of this seat. -/
theorem Seat.points_le (s : Seat) (few : s.budget.links + 2 ≤ s.plans.spare s.papers.pair / Scrolls.reads s.papers.pair) (guard) : s.points guard + 2 ≤ (s.half guard).reach := by
  have one : 0 < Scrolls.reads s.papers.pair := Nat.pos_of_ne_zero fun e => by rw [e, Nat.div_zero] at few; omega
  have all := (Nat.le_div_iff_mul_le one).1 few
  have link : asked ((s.papers.pair.side guard).link false).moves given ≤ Scrolls.reads s.papers.pair := by cases guard <;> simp [Scrolls.reads, KL.most]
  have room : s.plans.spare s.papers.pair ≤ (s.half guard).reach - asked ((s.papers.pair.side guard).offline false).moves given := by
    cases guard; exacts [(min_le_left ..).trans (Nat.sub_le_sub_left (Nat.le_add_left ..) _), (min_le_right ..).trans (Nat.sub_le_sub_left (Nat.le_add_left ..) _)]
  have := Nat.mul_le_mul_left s.budget.links link
  rw [Nat.add_mul] at all; simp only [points]; omega
end KL.Final
