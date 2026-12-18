-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Reply.lean: which replies count as the model's. One rule covers every mode: greedy, sampled under a seed, within a
margin of either, and with classes of margins, one of which the number in the seed's place may claim. A list in a seed's place is taken only at a mode of its own. At a mode with classes, without price classes and
without lists, that says so (temperatures) a request with a seed or a key may name a temperature. At a mode with keys a key stands there, under any claims, or no noise is asked; no seed or seed at a temperature is taken, a list only where the mode takes lists.
-/
import Face.LanguageModel
import Face.Noise
import Face.Classes

set_option autoImplicit false

namespace FlashProve
open Finset

/-- A reply mode. The gap of a word is how far its score is below the best one. A reply passes if its gaps, each cut off at
"clip", add up over the n counted words to at most allowance + average · n, if at most cap + n · growth / span (rounded down) of them are above
"clip", and if all are below the hard limit; at a mode with a near end, the gap of the last counted word must be at most endLimit. These numbers and the noise count in the model's logit unit. If the mode has prices, the reply also keeps the budget or
has the best word everywhere. -/
structure ReplyRule where
  /-- With sampling, the first entry of a prompt is no word: 0 asks for no noise, s + 1 for the noise of the seed, seed at a temperature, key or list s. -/
  sampled : Bool
  /-- Only the words below "noisedWords" get noise. -/
  (noiseBits noisedWords : ℕ)
  (clip average allowance : ℤ)
  cap : ℕ
  /-- After n counted words the cap is cap + n · growth / span, rounded down. -/
  growth : ℕ := 0
  span : ℕ := 1
  /-- A near end: the last counted word has a gap of at most endLimit, whatever the request claims. -/
  nearEnd : Bool := false
  hardLimit : Option ℤ
  prices : Option PriceList := none
  /-- Every text begins with this word, if there is one, has at most this length, and has its words below "vocabulary". -/
  startWord : Option ℕ
  (longestText vocabulary : ℕ)
  /-- Whether s may also stand for a list of entries (Face/Noise), and if so of which shape. Lists are on only
  at a mode of its own. -/
  lists : Option ListShape := none
  /-- With classes, without price classes, without lists and with "temperatures", s may also stand for a seed, or at a mode with keys for a key, at a temperature from 1/256 to 320/256 (Face/Noise). With classes, s may also claim one, and the gaps, each cut off at "clip", add up to at most its sum's limit, and at most its far limit are above "clip"; where the classes have them, the claim also says whether the gap of the last counted word may be above endLimit, and which budget the reply keeps. -/
  classes : Option Classes := none
  /-- Whether a request with a seed or a key may name a temperature (Face/Noise); it does so only with classes, without price classes and without lists. -/
  temperatures : Bool := false
  /-- Sets endLimit: at 0 the limit is "clip"; otherwise the gap is below 2^endBits logit units. -/
  endBits : ℕ := 0
  /-- Whether s stands for a key of 32 bytes (Face/Noise). Then no seed or seed at a temperature is taken. -/
  keys : Bool
  /-- Whether the numbers of a score with an end class say that its batches may share the beginnings of prompts. capNumber and CapIsNamed read it, so the named numbers do at a rule with classes, and an identifier where it holds them (that an identifier's bytes hold these numbers at every setup is not stated), and through the identifier a key made from a nonce or shares. -/
  shared : Bool

variable (rule : ReplyRule) (M : LanguageModel)

/-- The words of a prompt, or of a prompt with words after it. -/
def ReplyRule.text (tokens : List ℕ) : List ℕ := if rule.sampled then tokens.tail else tokens

/-- Its seed, seed at a temperature, key or list, if it has one. -/
def ReplyRule.seed (tokens : List ℕ) : Option ℕ :=
  if rule.sampled ∧ tokens.headD 0 ≠ 0 then some (tokens.headD 0 - 1) else none

/-- The scores of the next word: logits plus noise. The last position of the window has no noise. -/
def scores (tokens : List ℕ) : Row := fun word =>
  let position := (rule.text tokens).length - 1
  M.logits (rule.text tokens) position word + match rule.seed tokens with
    | some seed =>
      if position + 1 < M.positions ∧ word < rule.noisedWords then M.logitUnit * noise rule.noiseBits seed position word else 0
    | none => 0

/-- The model's next word: the first one with the best score. -/
def nextToken (tokens : List ℕ) : Option ℕ :=
  if rule.text tokens ≠ [] ∧ (rule.text tokens).length ≤ M.positions ∧ ∀ word ∈ rule.text tokens, word < rule.vocabulary then
    some (firstMaximum M.usedVocabulary (scores rule M tokens))
  else none

end FlashProve
