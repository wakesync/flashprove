-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestShut.lean: the rows that a request may use beside a shut row. -/
import KL.Request
namespace KL.Ends
theorem Terms.le_upTo {Z : Terms} {n rows} : n ≤ Z.upTo rows ↔ n ≤ rows ∧ (Z.shut ≠ 0 → n ≤ Z.shut) := by unfold upTo; split_ifs <;> simp [*]
theorem Terms.upTo_le (Z : Terms) (rows) : Z.upTo rows ≤ rows := (le_upTo.1 le_rfl).1
theorem Terms.upTo_mono (Z : Terms) {a b} (h : a ≤ b) : Z.upTo a ≤ Z.upTo b := le_upTo.2 ⟨(Z.upTo_le a).trans h, (le_upTo.1 le_rfl).2⟩
/-- With its question, a valid request stays within these rows. -/
theorem Request.Valid.upTo {r : Request} {Z : Terms} (v : r.Valid Z) (q : Z.question ≠ 0) : r.length + Z.question ≤ Z.upTo Z.rows :=
  Terms.le_upTo.2 ⟨v.2.2.2.2.2.1.trans_eq (congrArg (_ + ·) (if_neg q)), fun k => le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _) (v.2.2.2.2.2.2 k)⟩
end KL.Ends
