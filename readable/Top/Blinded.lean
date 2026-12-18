-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Programs without what rests on a class's words. -/
import Protocol.Key
namespace Readable
open KL Std
def Step.rest (d : HashSet ℕ) : Step → HashSet ℕ | .define id _ body => if (ids body).any (· ∈ d) then d.insert id else d | _ => d
/-- The words, and the arrays that are defined from them. -/
def resting (l : List Step) : HashSet ℕ := l.foldl Step.rest {wordsNumber}
def Step.stays (d : HashSet ℕ) : Step → Bool | .define id .. => id ∉ d | _ => true
def Program.blinded (P : Program) : Program := let d := resting P.steps
  { P with steps := P.steps.filter (·.stays d), circuit := P.circuit.map ({ · with words := none }) }
def Key.blinded (K : Key) : Key := { K with weights.commit := K.weights.commit.blinded, batch := K.batch.blinded }
end Readable
