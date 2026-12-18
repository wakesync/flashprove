-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/QuietTest.lean: a test that the revealed bits read the text and the patterns alone, and the bits that such settings give. -/
import KL.CardsTold
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends Spec
variable (X : Further) (T : Papers) (L : Setup)
/-- The names whose bits a revealed value reads. -/
def heard : List String := X.shown.flatMap (StatementLanguage.Policy.named X.flags · |>.names) ++ (X.policy.toList.flatMap (·.names) ++ [X.last])
/-- The highest bit, or that of a pattern. -/
abbrev textual (E : Model) (b : ℕ) : Prop := b = E.flags - 1 ∨ E.many + 2 ≤ b ∧ b < E.upper
/-- **No revealed value reads the weights.** -/
def quiet : Bool := T.terms.prompted = none ∧ ∀ P ∈ pair T L, P.ends.question ≠ 0 ∧ ∀ x ∈ X.heard, textual P.ends (X.place x)
/-- **Nor a secret of the safeguard**: the patterns that are read are public. -/
def plain : Bool := X.quiet T L ∧ L.laid ≠ [] ∧ (∀ P ∈ pairAt T L oneSlot, T.terms.vocabulary ≤ P.ends.lines) ∧
  ∀ P ∈ pair T L, ∀ x ∈ X.heard, X.place x = P.ends.flags - 1 ∨ (X.place x - P.ends.many - 2) / 2 ∈ X.steps.shown
/-- What the programs print. -/
def reach : String := if X.plain T L then "the text alone" else if X.quiet T L then "the text and the safeguard's secret patterns, not the weights" else "the weights or other proofs"
instance {g p l} : Decidable (Model.Finds g p l) := by unfold Model.Finds; infer_instance
instance {S : Model} {r} : Decidable (S.Highest r) := by unfold Model.Highest; infer_instance
/-- Such a bit, from the patterns' steps. -/
def textBit (E : Model) (g : Tensors) (r : Request) (b : ℕ) : Bool :=
  if b = E.flags - 1 then E.Highest r else Model.Finds g ((b - E.many - 2) / 2) (if (b - E.many) % 2 = 0 then r.text.take r.promptLength else r.text.drop r.promptLength)
def textBits (g : Tensors) (prompt reply : List ℕ) : ℕ := (pair T L).head?.elim 0 fun P => number (X.bits (textBit P.ends g (request prompt reply) <| X.place ·))
/-- The steps in the public file. -/
def publicSteps : Tensors := fun _ _ l => (pairAt T L oneSlot).head?.elim 0 fun P => X.steps.worth (X.steps.step P.ends (l.getD 1 0) (l.getD 2 0) (l.getD 0 0))
end KL.Says.Further
