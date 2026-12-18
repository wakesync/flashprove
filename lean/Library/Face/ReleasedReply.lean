-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ReleasedReply.lean: the numbers of a mode, the scores and gaps of words, and the classes of an output.
BLAKE2b with a 64-byte digest stands here as a fixed function; nothing here says that its numbers are uniform.
-/
import Face.LanguageModel
import Face.Noise

set_option autoImplicit false

namespace FlashProve
open Finset

/-- The numbers of a mode. Greedy reads the first three, sampled the first four and "keys", the score all. The noise is plainNoise's value in units of
2^-noiseBits, each taken as one logit unit. The clip and the edges of the end count in logit units. How the edges, the shift, the pad and the span make limits is in IsWithinClasses. -/
structure ReleasedNumbers where
  (startWord vocabulary longestText noiseBits : ℕ)
  clip : ℤ
  (shift pad span : ℕ)
  (sumEdges countEdges endEdges : List ℕ)
  /-- Whether the mode takes keys of 256 bits or seeds of 64 bits (Face/Noise). No mode takes both. Below, "seed" is said of either. -/
  keys : Bool

section
variable (numbers : ReleasedNumbers) (model : LanguageModel) (noise : Option (ℕ × ℕ)) (text output : List ℕ)

/-- The scores of the words that may follow a text: the logits at its last position plus, in logit units, the noise of the seed at that position (the
entry is not counted) times the temperature, rounded down. -/
def scoresUnder : Row := fun word =>
  model.logits text (text.length - 1) word + model.logitUnit *
    (noise.elim 0 fun seedAt => plainNoise numbers.noiseBits (seedCode numbers.keys 256 seedAt.1) (text.length - 1) word * seedAt.2 / 256 : ℕ)

/-- The gap of a word: the largest lead of a word in use over it, where the lead of an earlier word counts 1 more. So an earlier word wins a tie, and
among the words in use the gap is 0 exactly at the first one with the best score. -/
def gapUnder (word : ℕ) : ℤ :=
  largest model.usedVocabulary fun other =>
    scoresUnder numbers model noise text other - scoresUnder numbers model noise text word + if other < word then 1 else 0

/-- The output is within a class of the sum and a class of the count, numbered from 0 here; Face/Classes and the printed score number them from 1. Its
gaps, each cut off at the clip, add up to at most edge · (length + pad) · 2^shift / 2^14 logit units, rounded down, for the edge of the first class; and at
most edge · (1 + length / span) of them, the quotient rounded down, are above the clip, for the edge of the second. The class after the last edge has no
limit. The pad leaves room in a short output: a limit may be more than the clip allows at all (Score.rowOne_saysNothing). -/
def IsWithinClasses (sumClass countClass : ℕ) : Prop :=
  let gapAt (i : ℕ) := gapUnder numbers model noise (text ++ output.take i) (output.getD i 0)
  (∀ edge ∈ numbers.sumEdges[sumClass]?, ∑ i ∈ range output.length, min (gapAt i) (model.logitUnit * numbers.clip) ≤
    model.logitUnit * (edge * (output.length + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ)) ∧
  ∀ edge ∈ numbers.countEdges[countClass]?,
    #{i ∈ range output.length | gapAt i > model.logitUnit * numbers.clip} ≤ edge * (1 + output.length / numbers.span)

end

end FlashProve
