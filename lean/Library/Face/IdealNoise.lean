-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part.
Face/IdealNoise.lean: the sampling noise read from any source of 32-bit numbers, and a model of the noise in which these numbers are independent and uniform.
The rules read noiseNumber (the numbers cut from BLAKE2b, a fixed function). Nothing here states that it behaves as this model does.
BLAKE2b cannot do so in full: 2^256 keys give at most 2^256 tables of numbers, and nine 32-bit numbers already have 2^288 values. The model stands for it only through a uniform random function in its place.
-/
import Face.ReleasedReply
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

namespace FlashProve
open Finset

/-- The value of plainNoise at the 32-bit number w, in units of 2^-bits nat. -/
def noiseOfNumber (bits w : ℕ) : ℕ :=
  let x := if w < 2 ^ 31 then w else 2 ^ 32 - 1 - w
  let fromEnd (k : ℕ) := if x < 2 ^ 30 then k else 2 ^ 31 - 1 - k
  let unit := 2 ^ (bitLength (fromEnd x) - 11)
  let least := fromEnd x / unit * unit
  (gumbel (fromEnd least) + gumbel (fromEnd (least + unit - 1))) / 2 / 2 ^ (48 - bits)

/-- The model whose logits include the noise of the numbers source position word at the temperature t / 256, as scoresUnder adds it. -/
def LanguageModel.withNoise (model : LanguageModel) (bits : ℕ) (source : ℕ → ℕ → ℕ) (temperature : ℕ) : LanguageModel :=
  { model with logits := fun tokens position word =>
      model.logits tokens position word + model.logitUnit * (noiseOfNumber bits (source position word) * temperature / 256 : ℕ) }

/-- The outputs of n words in use that are within two classes. -/
def outputsWithin (numbers : ReleasedNumbers) (model : LanguageModel) (text : List ℕ) (n sumClass countClass : ℕ) : Set (List ℕ) :=
  {output | output.length = n ∧ (∀ word ∈ output, word < model.usedVocabulary) ∧
    IsWithinClasses numbers model none text output sumClass countClass}

/-- The mean of a function of the source, over independent uniform 32-bit numbers at the first positions and words; the source is 0 elsewhere. -/
noncomputable def idealMean (positions vocabulary : ℕ) (f : (ℕ → ℕ → ℕ) → ℝ) : ℝ :=
  (∑ source : Fin positions → Fin vocabulary → Fin (2 ^ 32), f fun position word =>
    if h : position < positions ∧ word < vocabulary then source ⟨position, h.1⟩ ⟨word, h.2⟩ else 0) / (2 ^ 32) ^ (positions * vocabulary)

open Classical in
/-- The probability of an event under the same numbers. -/
noncomputable def idealProbability (positions vocabulary : ℕ) (event : (ℕ → ℕ → ℕ) → Prop) : ℝ :=
  idealMean positions vocabulary fun source => if event source then 1 else 0

/-- The probability that the sampled rule under these numbers continues a text with a word: it is the first word in use with the best score. -/
noncomputable def idealSampled (positions vocabulary : ℕ) (numbers : ReleasedNumbers) (model : LanguageModel) (temperature : ℕ)
    (text : List ℕ) (word : ℕ) : ℝ :=
  idealProbability positions vocabulary fun source =>
    firstMaximum model.usedVocabulary (scoresUnder numbers (model.withNoise numbers.noiseBits source temperature) none text) = word

/-- For a tilt λ per nat, the free parameter of the exponential-moment bound, with λ · t > 256: e^(1/192 + 1/(64 t)) · λ T / (λ T - 1) at T = t / 256. -/
noncomputable def tokenFactor (temperature : ℕ) (tilt : ℝ) : ℝ :=
  Real.exp (1 / 192 + 1 / (64 * temperature)) * (tilt * temperature / (tilt * temperature - 256))

/-- The part of a word's bound that does not depend on its probability; the clip is in nats. -/
noncomputable def tokenRest (temperature : ℕ) (clip tilt countTilt : ℝ) : ℝ :=
  countTilt * Real.exp (-(tilt * clip)) + (1 + tokenFactor temperature tilt) / 2 ^ 31

/-- A tilt s of the count, from 0 to 1, with a limit f: s = 1 asks nothing; a smaller s asks that the class of the count has an edge whose limit at n words is at most f; s = 0 asks f = 0. -/
def CountTilt (numbers : ReleasedNumbers) (countClass n : ℕ) (s : ℝ) (f : ℕ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ (0 < s ∨ f = 0) ∧ (s = 1 ∨ ∃ edge ∈ numbers.countEdges[countClass]?, edge * (1 + n / numbers.span) ≤ f)

/-- The bound on the mean number of outputs; the limit of the sum is in nats. At the tilt 0 of the count, where CountTilt asks for the limit 0, the power is 1. -/
noncomputable def idealBound (vocabulary n temperature : ℕ) (clip sumLimit : ℝ) (countLimit : ℕ) (tilt countTilt : ℝ) : ℝ :=
  Real.exp (tilt * sumLimit) * (1 / countTilt) ^ countLimit *
    (tokenFactor temperature tilt + vocabulary * tokenRest temperature clip tilt countTilt) ^ n

end FlashProve
