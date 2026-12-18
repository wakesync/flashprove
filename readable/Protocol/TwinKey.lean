-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The verifier's programs for a same-weights proof: the weights' commitment, the root's, and the twin. -/
import Protocol.Verifier
namespace Readable

/-- The root is laid as the weights are, in a code of so many symbols. Its commit proof is a link. The one request has a text of
two tokens below 3, and there is no random string. -/
def twinKey (x : Inputs) (weights : Committed) (symbols : ℕ) (choices : String → Choices) : Except String Key := do
  let f := (← x.texts).modelFrame; let root := linkText { f with n := symbols }
  pure {
    weights, batch := ← (twinText f symbols).expand (choices "twin")
    safeguard := { weights with
      symbols, copySymbols := symbols, commit := ← root.expand (choices "root"), link := ← root.expand (choices "root-link") }
    kinds := weights.commit.kinds, strings := [], slots := 1, spans := 1, verdicts := 1, scores := 0, hottest := 0
    terms := { question := 0, vocabulary := 3, rows := 1 } }
end Readable
