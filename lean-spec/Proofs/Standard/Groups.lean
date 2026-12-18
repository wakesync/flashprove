-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Requests
import Statements.Groups
import Proofs.Earlier.Digests
import Proofs.Standard.Basic

/-! Written-out forms of definitions. -/
noncomputable section
open scoped Classical
namespace Statements

def sampleOf_old (group : KL.Final.Record) (τ : ℕ) :
    List KL.Final.Line :=
  let records := (group.lines.zipIdx 1).filter fun (r, _) =>
    !r.probe ∧ r.temperature ∈ [0, 256]
  let lot (i : ℕ) : List ℕ :=
    let digits := "".pushn '0' (8 - (toString i).length) ++ toString i
    let text := "pick\n" ++ group.salt ++ "\nrequest-" ++ digits ++ "\t"
    (concreteHash text.toUTF8.toList).map (·.toNat)
  (records.filter fun (r, i) => r.temperature = τ ∧ ∀ s ∈ records,
    group.label s.1.prompt = group.label r.prompt →
      lot i ≤ lot s.2).map (·.1)

theorem sampleOf_eq_old : @sampleOf = @sampleOf_old := by
  unfold sampleOf sampleOf_old; simp only [Standard.leftpad_eq]

end Statements
