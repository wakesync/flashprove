-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslGuards.lean: how the rules read the committed numbers of the constraints, and where each bit lies. -/
import KL.Computing
import KL.BridgeKlv
import KL.DslTranslate
namespace KL.Dsl
open KL.Ends
open Value (isWord)
namespace Safeguards
variable (guards : Safeguards)
def probes : List Probe := let all := (guards.ofKind ["Probe"]).map (·.2); let mean (x : Value) := isWord (x.field "pool") "mean"
  let windows := ((all.filter (!mean ·)).map (·.field "window" |>.number)).eraseDups; let least := windows.min?.getD 1
  all.zipIdx.map fun (x, j) => ⟨["after_question", "any_token", "last_token", "mean"].findIdx (isWord (x.field "pool")), if j = 0 ∧ mean x ∨ windows.length ≤ 1 then least else (x.field "window").number,
    ["sum_at_least", "mean_at_least", "mean_at_most"].findIdx (isWord (x.field "compare")), x.field "bias" = .secret⟩
/-- A power of two from two on; none only for small vocabularies. -/
def patterns (vocabulary : ℕ) : ℕ := Ends.padded (if 3775 < vocabulary then 2 else 0) guards.slots
/-- Bounds on logits, true for upper ones. -/
def bounds : List (Bool × ℤ) := (guards.ofKind ["Logit"]).map fun x => if isWord (x.2.field "at_most") "none" then (false, (x.2.field "at_least").integer) else (true, (x.2.field "at_most").integer)
/-- The length of a classifier's prompt. -/
def prompted : Option ℕ := if guards.ofKind ["Classifier"] ≠ [] then some guards.ahead else none
/-- **How the committed numbers of the constraints are read**: the probes with their pools and tests (one if there is none), question, prompt, the expected tokens and the number of expressions. -/
def manner (vocabulary : ℕ) (clamps : Bool) : Manner := let first := guards.probes.headD ⟨2, 1, 0, false⟩; let clear := if guards.ofKind ["Question"] = [] ∧ 3775 < vocabulary then 3775 else guards.sum "Question" "expect"
  let classes := guards.ofKind ["Classifier"] ≠ []
  { question := guards.asked, marked := true, pool := first.pool, strict := true, clamps, prompted := guards.prompted
    test := { window := first.window, compared := first.compared, biased := first.biased, clear, patterns := guards.patterns vocabulary, bounds := guards.bounds, more := guards.probes.tail, behind := if classes then guards.sum "Classifier" "expect" ^^^ clear else 0, bare := guards.bare } }
/-- A bit's place among all: probes, the answer, saturation, two for each expression, bounds on logits, a classifier's, and the mark of a piece. Public expressions follow the private ones. -/
def place (vocabulary : ℕ) (name : String) : ℕ := let many := max 1 guards.probes.length; let n := guards.patterns vocabulary; let rule := (guards.bits.lookup name).getD default
  match rule with
  | .node "Probe" _ => (guards.ofKind ["Probe"]).findIdx (·.1 = name) | .node "Question" _ => many | .node "Saturation" _ | .node "Zero" _ => many + 1 | .node "Classifier" _ => many + 2 + 2 * n + guards.bounds.length
  | .node "Logit" _ => many + 2 + 2 * n + (guards.ofKind ["Logit"]).findIdx (·.1 = name)
  | .node "Regex" _ => many + 2 + (isWord (rule.field "on") "reply").toNat + 2 * match rule.field "pattern" with
    | .automaton id _ => id | _ => automata guards.bits + guards.spoken.idxOf (rule.field "pattern", rule.field "control")
  | _ => many + 2 + 2 * n + guards.bounds.length + (guards.ofKind ["Classifier"]).length
/-- **The revealed bits as one number**, from all bits. -/
def shown (vocabulary all : ℕ) : ℕ := Says.number (guards.revealed.map (·.holds (all.testBit <| guards.place vocabulary ·)))
end Safeguards
end KL.Dsl
