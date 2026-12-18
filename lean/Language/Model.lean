-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Model.lean: the two kinds of inner forms: models, which are closed programs, and statements.
-/
import Language.Safeguards
import Language.Decoding

set_option autoImplicit false

namespace StatementLanguage

/-- A closed program. -/
structure Model where
  architecture : Architecture
  safeguards : Safeguards := {}
  policy : Option Policy := none
  deriving DecidableEq, Repr, Inhabited

/-- Real numbers, and the formats of the prover: integers, and bfloat16 with exact sums, with rounded sums, and for long requests. -/
inductive FormatKind | real | integers | bfloat16Exact | bfloat16Rounded | bfloat16Far
  deriving DecidableEq, Repr, Inhabited

/-- The number format, and a digest of the names of its public settings. -/
structure FormatName where
  kind : FormatKind
  /-- Part of the name: 16 for bfloat16, otherwise 0. No rule of the meaning reads it. -/
  bits : Nat
  constants : String
  deriving DecidableEq, Repr, Inhabited

/-- A variable of the frame with its least and largest value. -/
structure Bound where
  name : String
  (low high : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Requests share `chains` slots, each of `chunksPerChain` runs of 2^`chunkBits` positions. Each run is a place. These aren't the chunks
of a mask. -/
structure Chunks where
  (chains chunksPerChain chunkBits : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A batch has room for `places` requests. -/
structure BatchShape where
  places : Nat
  chunks : Option Chunks := none
  deriving DecidableEq, Repr, Inhabited

/-- What a party can learn beyond the statement. The admission of requests, the forming of batches, renewals of commitments and time
have no word. No theorem here shows a list of these words complete. -/
inductive Learned
  /-- The prompts and outputs of its own requests. -/
  | ownRequests
  /-- Which of several programs proved each batch. -/
  | mode
  /-- The number of batches. -/
  | batchBound
  /-- The numbers of its own requests in their batch. -/
  | orderInBatch
  /-- The score, or class of gaps, of each of its own requests. -/
  | ownScores
  /-- For each place, the bits of the detectors. -/
  | bits
  /-- Where each request of a batch lies, in spans of positions; where batches differ in it, the length of the slots. -/
  | otherLengthClasses
  /-- The list says nothing. -/
  | unstated
  /-- Which requests are turns of one chat. -/
  | otherChats
  /-- The value of the policy on each request. -/
  | policyBit
  /-- The bits that the verifier learns, on its own requests, if they are handed to it. -/
  | ownBits
  /-- The bits of these detectors on each request. -/
  | bitsOf (names : List String)
  deriving DecidableEq, Repr, Inhabited

/-- **A statement.** All of it is public. What its holes stand for is committed, and so are the numbers that the format doesn't make public. -/
structure Statement where
  format : FormatName
  /-- The variables of the patterns. -/
  frame : List Bound
  /-- Patterns. -/
  (architecture safeguards : Term)
  batch : Option BatchShape := none
  /-- The decoding rule. -/
  decoding : Decoding
  /-- Over the names of the model's detectors; admission does not compare it with the model's own policy. -/
  policy : Option Policy := none
  /-- What a client learns beyond the statement, and which bits are shown. -/
  (clientLearns bitsShown : List Learned)
  /-- Formulas that stand among the shown bits (Policy.named). -/
  flags : List Policy := []
  deriving DecidableEq, Repr, Inhabited

end StatementLanguage
