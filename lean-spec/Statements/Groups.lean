-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Bar
import KL.FinalRule
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Record groups and record samples.** A _client record_ describes one output. It has a seed, which is a byte string, a temperature, the prompt's tokens, the output, and a _termination note_ on how the output ended. It may also have three numbers, meant as score parameters (`numbersOfScore`). It may be marked as cut short, as too long, or as a _trial record_, whose output isn't to be judged.

A _record group_ (`KL.Final.Record`) consists of a list of client records, a string, a bound on lengths, and a _prompt label_ for each token sequence.
The _record sample_ at a temperature $\tau$ is a sublist of the client records, selected as follows.

1. Consider the client records at the temperatures $0$ and $256$ that aren't trial records.
2. Each has a _sampling hash_, which is the concrete hash (`concreteHash`) of a string of a fixed form that contains the record group's string and the record's position in the list. The position is counted from $1$ and written with at least $8$ decimal digits.
3. Among the client records whose prompts have the same prompt label, at either temperature, select those whose sampling hash is lexicographically least.
4. The record sample consists of the selected records that have temperature $\tau$. -/
def sampleOf (group : KL.Final.Record) (τ : ℕ) :
    List KL.Final.Line :=
  let counts : KL.Final.Line × ℕ → Bool
    | (r, _) => !r.probe ∧ r.temperature ∈ [0, 256]
  let records := (group.lines.zipIdx 1).filter counts
  let lot (i : ℕ) : List ℕ :=
    let digits := (toString i).leftpad 8 '0'
    let text := "pick\n" ++ group.salt ++ "\nrequest-" ++ digits ++ "\t"
    (concreteHash text.toUTF8.toList).map (·.toNat)
  let picked : KL.Final.Line × ℕ → Bool
    | (r, i) => r.temperature = τ ∧ ∀ s ∈ records,
      let (r', i') := s
      group.label r'.prompt = group.label r.prompt → lot i ≤ lot i'
  (records.filter picked).map Prod.fst

/-! **Output tokens.** For a list $S$ of client records, we write $M(S)$ for the number of tokens in their outputs, and $|S|$ for the number of client records. -/
def outputTokens (S : List KL.Final.Line) : ℕ :=
  (S.map (·.reply.length)).sum

end Statements
