-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/RoundForm.lean: what the compiler needs of the form of a protocol, so that its hash inputs can be told apart and parsed.
No condition here speaks of soundness, but the bound on the errors at one state of the transcript.
-/
import Face.RoundByRound

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α Secret Weights Safeguard Verdict : Type}

/-- An untagged leaf has even length, unlike tagged inputs; a leaf in parts is cut evenly into at most eight. -/
def TreeShape.Regular (shape : TreeShape) : Prop :=
  match shape.rule with
  | .salted _ _ => True
  | .whole => Even shape.leafLength
  | .parts count => count ≤ 8 ∧ count ∣ shape.leafLength

/-- The cell has a hash input of its own, after so many coins were taken from the state. -/
def Cell.Fresh (taken : ℕ) : Cell → Prop
  | .coin index => taken ≤ index ∧ index < 2 ^ 64
  | .place index => index < 2 ^ 64
  | .bits stream index => stream < 2 ^ 32 ∧ index < 2 ^ 64

/-- The next move is a toss. -/
def Rounds.Tosses : Rounds Name α → Prop
  | .coins _ _ | .draw _ _ => True
  | _ => False

/-- On every path: trees are regular, cells are fresh, a query names a place once, a proof of work has at most 256 bits and
a toss follows it, and the errors of the tosses that come from one state of the transcript add up to at most the bound. The last two
arguments are the coins taken and the error spent at this state. -/
def Rounds.Regular (bound : ℝ≥0∞) : Rounds Name α → List ℝ≥0∞ → ℕ → ℝ≥0∞ → Prop
  | .accept _, _, _, _ | .reject, _, _, _ => True
  | .message length next, errors, taken, spent => ∀ message,
    if length = 0 then (next message).Regular bound errors taken spent else (next message).Regular bound errors 0 0
  | .oracle _ shape next, errors, _, _ => shape.Regular ∧ next.Regular bound errors 0 0
  | .coins count next, errors, taken, spent => taken + count ≤ 2 ^ 64 ∧ spent + errors.headD 0 ≤ bound ∧
    ∀ coins, (next coins).Regular bound errors.tail (taken + count) (spent + errors.headD 0)
  | .draw cells next, errors, taken, spent => (∀ cell ∈ cells, cell.Fresh taken) ∧ spent + errors.headD 0 ≤ bound ∧
    ∀ values, (next values).Regular bound errors.tail 0 0
  | .query _ places marked next, errors, taken, spent => places.Nodup ∧ ∀ found,
    if marked then (next found).Regular bound errors 0 0 else (next found).Regular bound errors taken spent
  | .work bits next, errors, _, _ => bits ≤ 256 ∧ next.Tosses ∧ next.Regular bound errors 0 0

/-- Trees and rounds are regular, and a letter of a label is one byte. -/
def Committed.Regular (part : Committed Name Secret) (bound : ℝ≥0∞) (errors : Bytes → List ℝ≥0∞) : Prop :=
  part.anchor.2.Regular ∧ part.copy.2.Regular ∧ (∀ string options, (part.rounds string options).Regular bound (errors options) 0 0) ∧
    ∀ label ∈ [part.label, part.sampleLabel], label.length < 2 ^ 32 ∧ ∀ letter ∈ label.toList, letter.toNat < 256

/-- Among the prompts that fit, no head begins another, and head and text fix the sealed prompt. -/
structure PromptForm.Parses (form : PromptForm) (Fits : List Token → Prop) : Prop where
  head : ∀ prompt other, Fits prompt → Fits other → form.head prompt <+: form.head other → form.head prompt = form.head other
  sealed : ∀ prompt other, Fits prompt → Fits other → form.head prompt = form.head other → form.text prompt = form.text other →
    form.sealed prompt = form.sealed other

/-- The premise of the compiler's theorems beside round-by-round soundness: the three proofs are regular at the error lists, with
the bound error.round, the sample's error is at most that, and requests, masks and labels can be parsed. -/
structure Protocol.RoundByRound.Regular {protocol : Protocol Weights Safeguard Verdict} {extract extract' goal} {error : Errors}
    (sound : protocol.RoundByRound extract extract' goal error) : Prop where
  model : protocol.model.Regular error.round sound.modelErrors
  safeguard : ∀ part ∈ protocol.safeguard, part.Regular error.round sound.safeguardErrors
  /-- A committer can try many roots, so the sample is paid per query. -/
  sample : sound.sampleError ≤ error.round
  batch : ∀ string options data data', (protocol.rounds string options data data').Regular error.round (sound.batchErrors options) 0 0
  /-- The options fix the length of a client's masks, one of two, so that the hashed request of a slot can be parsed before the outcome
  is known. -/
  masks : ∃ short long, ∀ options, ∃ length ∈ [short, long], ∀ string data data' oracles,
    (protocol.rounds string options data data').Enforces (protocol.maskLength · = length) oracles []
  /-- A request that passes a test fits the fields in which it is hashed, and its prompt is among those that can be parsed. -/
  words : ∃ Fits, protocol.prompts.Parses Fits ∧ ∀ textOnly outcome slot masks replyMask prompt output,
    protocol.holds textOnly outcome slot masks replyMask prompt output → Fits prompt ∧
      ∀ word ∈ (protocol.prompts.text prompt).length :: output.length :: protocol.prompts.text prompt ++ output, word < 2 ^ 32
  label : protocol.label.length < 2 ^ 32 ∧ ∀ letter ∈ protocol.label.toList, letter.toNat < 256
  labels : (protocol.label :: protocol.model.label :: protocol.model.sampleLabel ::
    protocol.safeguard.toList.flatMap fun part => [part.label, part.sampleLabel]).Nodup
  /-- The Lean proofs use this limit. -/
  pieces : ∀ piece ∈ protocol.randomString, piece.length ≤ 62

/-- The extractor reads the secret off the honest anchor with the honest answer, at every point. -/
def Committed.Opens (part : Committed Name Secret) (extract : Oracle → Option Secret) : Prop :=
  part.anchor.2.Regular ∧ ∀ string secret randomness,
    let anchor := (List.range part.anchor.2.leaves).map fun place => (part.leaf string secret randomness place).2
    part.anchor.2.Holds anchor ∧ ∀ point, point.length = 32 →
      let answer := (part.answer string secret randomness point).2
      answer.length = part.answerLength ∧ extract (sampled (point ++ answer) anchor) = some secret

end FlashProve.Compiler
