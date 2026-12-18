-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/RoundByRound.lean: round-by-round knowledge soundness of a protocol. No hash function occurs in it.
What the compiler needs beside it stands in Face/RoundForm.
-/
import Face.Compiler

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α Secret Weights Safeguard Verdict : Type}

/-! ## 1. One interactive proof -/

/-- The probability of an event when each name gets 32 uniform bytes, independently; a repeated name repeats its bytes. -/
def chance {Label : Type} (names : List Label) (event : List Bytes → Prop) : ℝ≥0∞ :=
  eventProbability (PMF.uniformOfFintype ({name // name ∈ names} → Digest))
    {value | event (names.attach.map fun name => digestBytes (value name))}

/-- An oracle: the contents of its leaves. -/
abbrev Oracle : Type := List Bytes

def TreeShape.Holds (shape : TreeShape) (oracle : Oracle) : Prop :=
  oracle.length = shape.leaves ∧ ∀ leaf ∈ oracle, leaf.length = shape.leafLength

/-- None if a name or a place is missing; the compiled verifier then rejects. -/
def answers [DecidableEq Name] (oracles : List (Name × Oracle)) (names : List Name) (places : List ℕ) : Option (List (List Bytes)) :=
  names.mapM fun name => (oracles.lookup name).bind fun oracle => places.mapM fun place => oracle[place]?

/-- The state function, on the rounds that are left and the oracles sent so far: the largest set of points of the interaction such
that no move of the prover leaves it, the i-th toss of coins from here leaves it with probability at most the i-th error (0 beyond
the list), and within it the verifier accepts only results of which the claim holds. With a false claim these are the doomed states.
A toss behind a proof of work of b bits may leave it with up to 2 ^ b times its error: the list holds the error with the work credited. -/
def Rounds.Enforces [DecidableEq Name] (claim : α → Prop) : Rounds Name α → List (Name × Oracle) → List ℝ≥0∞ → Prop
  | .accept result, _, _ => claim result
  | .reject, _, _ => True
  | .message length next, oracles, errors => ∀ message, message.length = length → (next message).Enforces claim oracles errors
  | .oracle name shape next, oracles, errors =>
    ∀ oracle, shape.Holds oracle → next.Enforces claim ((name, oracle) :: oracles) errors
  | .coins count next, oracles, errors =>
    chance (List.range count) (fun coins => ¬ (next coins).Enforces claim oracles errors.tail) ≤ errors.headD 0
  | .draw cells next, oracles, errors =>
    chance cells (fun values => ¬ (next values).Enforces claim oracles errors.tail) ≤ errors.headD 0
  | .query names places _ next, oracles, errors =>
    ∀ found, answers oracles names places = some found → (next found).Enforces claim oracles errors
  | .work bits next, oracles, errors => next.Enforces claim oracles (errors.modifyHead (2 ^ bits * ·))

/-! ## 2. A protocol -/

/-- An anchor with its sample, as extractors read it: the point and the answer stand before the leaves. -/
def sampled (sample : Bytes) (anchor : Oracle) : Oracle := sample :: anchor

/-- The one-time proof at an anchor and a point, whatever the options, the rest of the seal and the copies are: every copy whose values pass the test is
tied to the anchor with its sample. Answer and copies are fixed before the proof's first coin. The proof queries no copy, so what a tie says of
a copy can only be conditional: if the copy fits its values, which the batch has to check. -/
def Committed.TiesAt [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (errors : Bytes → List ℝ≥0∞)
    (tied : Oracle → Bytes × Bytes → Oracle → Prop) (anchor : Oracle) (point : Bytes) : Prop :=
  ∀ options root answer (copies : ℕ → Oracle), root.length = 32 → answer.length = part.answerLength → (∀ copy, part.copy.2.Holds (copies copy)) →
    (part.rounds string options).Enforces (fun index => index.length = part.indexLength → ∀ copy values, 1 ≤ copy →
      copy ≤ part.copies → part.linked index copy values → tied (sampled (point ++ answer) anchor) (index, values) (copies copy))
      [(part.anchor.1, anchor), (part.sealName, [root ++ (point ++ answer)])] (errors options)

/-- Whatever the anchor holds, the point that is drawn after it has the property, but for the error. -/
def Committed.Samples (part : Committed Name Secret) (Separates : Oracle → Bytes → Prop) (error : ℝ≥0∞) : Prop :=
  ∀ anchor, part.anchor.2.Holds anchor → chance (List.range 1) (fun point => ¬ Separates anchor point.flatten) ≤ error

/-- What a slot holds before the proof of the batch begins. The prompt is in the form of sealedPrompt, else the goals are empty. -/
structure Sealed where
  (masks replyMask verdictMasks : Bytes)
  (prompt output : List Token)

/-- Bounds on the sum of the errors of the tosses from one state of the transcript and on the error of a sample (tested only in Face/RoundForm), on
the sum over all three proofs and two samples (two also without a safeguard), and on the chance of a bad random string. -/
structure Errors where
  (round total string : ℝ≥0∞)

variable (protocol : Protocol Weights Safeguard Verdict)

/-- What a batch is to enforce at each slot, of the extracted weights, the extracted safeguard if any, and the outcome. -/
abbrev Protocol.Goal : Type := Weights → Option Safeguard → protocol.Outcome → ℕ → Sealed → Prop

/-- The prompt as a slot seals it. A slot whose prompt is of no such form has an empty goal; a compiled client's check opens one only by a
collision of the hash, since it writes no other form (part of compilerSound). -/
def Protocol.sealedPrompt (prompt : List Token) : List Token :=
  protocol.prompts.sealed prompt

/-- For every prompt whose seal is the slot's prompt: if the test of the reply passes there, the relation `claim` holds of that prompt
and the output. At a protocol that seals as FlashProve's does, these are the same prompt with
any class claimed, or none; the slot does not seal the class, so the goal asks for all of them at once. -/
def Protocol.replyGoal (claim : Weights → List Token → List Token → Prop) : protocol.Goal := fun weights _ outcome slot sealed =>
  ∀ prompt, protocol.sealedPrompt prompt = sealed.prompt →
    protocol.holds false outcome slot sealed.masks sealed.replyMask prompt sealed.output → claim weights prompt sealed.output

/-- If the client's test passes at a prompt that is sealed as the slot's, with any mask of the reply or none, a verdict read at the
slot is right of that prompt. -/
def Protocol.verdictGoal (textOnly : Bool) (IsRight : Weights → Safeguard → List Token → List Token → Verdict → Prop) :
    protocol.Goal := fun weights found outcome slot sealed =>
  ∀ prompt replyMask, protocol.sealedPrompt prompt = sealed.prompt →
    protocol.holds textOnly outcome slot sealed.masks replyMask prompt sealed.output →
    ∀ verdict ∈ protocol.verdict outcome slot sealed.verdictMasks,
      ∃ safeguard ∈ found, IsRight weights safeguard prompt sealed.output verdict

/-- **Round-by-round knowledge soundness** for a goal, with extractors that read the two anchors with their samples. At a good random string and at points that separate, the
one-time proofs tie each copy to what is extracted, and then the proof of a batch enforces the goal at every slot. Unlike the usual
definition: an extractor is a function of the first oracle and its sample alone and need not be efficient; three proofs follow a public random
string; queries may come between rounds; the errors credit proofs of work; the prompt is not fixed before the interaction, only its seal: the goals
ask for every prompt of that seal. A verifier that always rejects meets it, and so can an
extractor that ignores its argument; completeness excludes the first, Committed.Opens the second if the secret has two values. Opens does not
exclude an extractor that reads the answer alone; the commitment fixes the answer too. A verifier
that always accepts after a toss behind b bits of work meets it at 2^-b. -/
structure Protocol.RoundByRound (extract : Oracle → Option Weights) (extract' : Oracle → Option Safeguard) (goal : protocol.Goal)
    (error : Errors) where
  Good : List Bytes → Prop
  /-- Any relations of the string, the index and values, a copy and a secret. The batch enforces the goal for all secrets in them. -/
  Fixes : List Bytes → Bytes × Bytes → Oracle → Weights → Prop
  FixesSafeguard : List Bytes → Bytes × Bytes → Oracle → Option Safeguard → Prop
  /-- Any sets of good points, by anchor alone and not by the string. In list decoding: the points at which no two code words near the anchor
  agree. The definition asks only that a uniform point is good but for sampleError; no work is credited to it. At a good point different
  answers may give different secrets. -/
  (Separates SeparatesSafeguard : Oracle → Bytes → Prop)
  sampleError : ℝ≥0∞
  sample : protocol.model.Samples Separates sampleError ∧ ∀ part ∈ protocol.safeguard, part.Samples SeparatesSafeguard sampleError
  (modelErrors safeguardErrors batchErrors : Bytes → List ℝ≥0∞)
  string : chance protocol.randomString (¬ Good ·) ≤ error.string
  total : ∀ a b c, (sampleError + (modelErrors a).sum) + (sampleError + (safeguardErrors b).sum) + (batchErrors c).sum ≤ error.total
  model : ∀ string, Good string → ∀ anchor point, protocol.model.anchor.2.Holds anchor → point.length = 32 → Separates anchor point →
    protocol.model.TiesAt string modelErrors (fun anchor data copy => ∃ weights ∈ extract anchor, Fixes string data copy weights) anchor point
  /-- The extraction of the safeguard may fail: verdictGoal excludes this where a verdict is read, replyGoal does not. -/
  safeguard : ∀ string, Good string → ∀ part ∈ protocol.safeguard, ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 →
    SeparatesSafeguard anchor point →
    part.TiesAt string safeguardErrors (fun anchor data copy => FixesSafeguard string data copy (extract' anchor)) anchor point
  batch : ∀ string, Good string → ∀ options data data' copy copy' (slots : ℕ → Sealed),
    protocol.model.copy.2.Holds copy → (∀ part ∈ protocol.safeguard, part.copy.2.Holds copy') →
    (protocol.rounds string options data data').Enforces
      (fun outcome => ∀ weights found, Fixes string data copy weights →
        (protocol.safeguard.isSome → FixesSafeguard string data' copy' found) →
        ∀ slot < protocol.slots, goal weights found outcome slot (slots slot))
      ((protocol.model.copy.1, copy) :: protocol.safeguard.toList.map fun part => (part.copy.1, copy')) (batchErrors options)

end FlashProve.Compiler
