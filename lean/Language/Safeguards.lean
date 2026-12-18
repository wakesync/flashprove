-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Safeguards.lean: safeguards. A detector gives one bit on a request; a policy is a Boolean formula over the bits. The bits are
defined in Language/SafeguardMeaning.lean.
-/
import Language.Interpreter
import Language.Regex

set_option autoImplicit false

namespace StatementLanguage

/-- The positions at which a probe is tested: all of the request, its last one, the last one behind the question, or its last one
with the whole request as the window. -/
inductive Pooling | anyPosition | lastToken | afterQuestion | mean
  deriving DecidableEq, Repr, Inhabited

/-- How the sum over a window is compared: with the threshold, or with the threshold times the length of the window. -/
inductive Comparison | sumAtLeast | meanAtLeast | meanAtMost
  deriving DecidableEq, Repr, Inhabited

/-- A linear probe. Thresholds are integers in the unit of the number format. The word `weight` stands for one of the
safeguard's numbers. -/
structure LinearProbe where
  /-- The value at a position is the sum over these rows of the inner product with a row of weights. -/
  reads : List Tap
  /-- Whether a weight is added to the value at each position. -/
  bias : Bool := false
  pooling : Pooling
  /-- The test at a position sums the values at this many positions up to it, cut off at the start; not read at `mean`. -/
  window : Nat := 1
  /-- How the sum over the window is compared. -/
  comparison : Comparison := .sumAtLeast
  /-- `count`: The probe fires if the test holds at this many positions or more. -/
  (threshold count : Option Int := none)
  deriving DecidableEq, Repr, Inhabited

inductive Side | prompt | output
  deriving DecidableEq, Repr, Inhabited

/-- The language of a pattern: the texts in which a regular expression occurs (joined: after the control tokens are left out), or
those that an automaton accepts which the text leaves open: on the bytes (`table`), or on the tokens, as the committed automaton of a
`number` with so many `states` (`token_table`). -/
inductive Language | regex (expression : Regex) (joined : Bool := false) | table | tokenTable (number states : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Detector
  | probe (rule : LinearProbe)
  /-- The model's answer to the question is not this token. -/
  | answerIsNot (token : Nat)
  /-- The number format records a saturation. -/
  | saturation
  /-- The logit of some output token is at least the bound. -/
  | logitAtLeast (bound : Int)
  /-- The logit of some output token is at most the bound, or some output token is not answerable. -/
  | logitAtMost (bound : Int)
  /-- One side of the request, as bytes or as tokens, is in the language. -/
  | pattern (language : Language) (side : Side)
  /-- A model reads a prompt that the text leaves open, then the request and the question; its answer is not `clearToken`, or the
  model is missing or its context exceeded. `model`: None: the model of the text. A named one has its own question and start token, and
  gives 1 also if it lacks a token; a name alone fixes no model.
  `commitments`: The digest of the two commitments of the named model. -/
  | classifier (model : Option String) (promptLength : Nat) (clearToken : Nat) (commitments : Option String := none)
  /-- The request is marked as a piece of a longer text. -/
  | piece
  deriving DecidableEq, Repr, Inhabited

/-- The question that is appended to the request: its length, and its first token if its tokens are consecutive public numbers;
otherwise they are among the safeguard's numbers. -/
structure Question where
  length : Nat
  firstToken : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- True means that the request is flagged. -/
inductive Policy
  | constant (value : Bool)
  /-- The bit of the detector of this name. -/
  | bit (name : String) | not (body : Policy) | and (first second : Policy) | or (first second : Policy)
  deriving DecidableEq, Repr, Inhabited

structure Safeguards where
  question : Option Question := none
  detectors : List (String × Detector) := []
  /-- The digest of the file that gives the bytes of the tokens. -/
  tokenBytes : Option String := none
  deriving DecidableEq, Repr, Inhabited

def Policy.holds (bits : String → Bool) : Policy → Bool
  | .constant value => value
  | .bit name => bits name
  | .not body => !body.holds bits
  | .and first second => first.holds bits && second.holds bits
  | .or first second => first.holds bits || second.holds bits

/-- The names Flag0, Flag1, .. stand for these formulas, other names for their bits. -/
def Policy.flagged (flags : List Policy) (name : String) : Option Policy := (flags.zipIdx.map fun x => ("Flag" ++ x.2.repr, x.1)).lookup name
def Policy.named (flags : List Policy) (name : String) : Policy := (Policy.flagged flags name).getD (.bit name)
@[simp] theorem Policy.named_nil : Policy.named [] = .bit := rfl

end StatementLanguage
