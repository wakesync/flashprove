-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Iop.lean: public-coin interactive oracle proofs of one shape (committed words with a sample, copies, slots, a safeguard), with round-by-round knowledge
soundness and completeness. No tree, salt, label or proof of work occurs.
Limits: errors are bare, the credit for work comes with the layout; every field is a free function and may hold values of a real hash function;
symbols and messages are strings of bytes, and a coin is a uniform string of 32 bytes; decoders need not be efficient;
the notions do not say what Separates and decode are, beyond what the properties ask of them;
a link that always rejects meets every notion of this file; completeness with links stands in Face/IopLinks, and no notion says what a link hides.
-/
import Face.RoundValue
import Face.CompilerComplete

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Iop
open VerifiableInference
open Compiler (Bytes Oracle Sealed Coins chance mean answers)

variable {Name α β Secret Weights Safeguard Verdict : Type}

/-! ## 1. One proof -/

/-- The number of symbols of an oracle and their length. -/
structure Size where
  (symbols symbolLength : ℕ)

def Size.Holds (size : Size) (word : Oracle) : Prop := word.length = size.symbols ∧ ∀ symbol ∈ word, symbol.length = size.symbolLength

inductive Verifier (Name α : Type) : Type
  | accept (result : α)
  | reject
  | message (length : ℕ) (next : Bytes → Verifier Name α)
  | oracle (name : Name) (size : Size) (next : Verifier Name α)
  | toss (count : ℕ) (next : List Bytes → Verifier Name α)
  | query (names : List Name) (places : List ℕ) (next : List (List Bytes) → Verifier Name α)

/-- The prover ends in a private result and a bit that says whether it keeps the attempt. -/
inductive Prover (Name α : Type) : Type
  | done (result : α) (kept : Bool)
  | message (bytes : Bytes) (next : Prover Name α)
  | oracle (name : Name) (size : Size) (symbols : ℕ → Bytes) (next : Prover Name α)
  | toss (count : ℕ) (next : List Bytes → Prover Name α)
  | answer (names : List Name) (places : List ℕ) (next : Prover Name α)

/-- The state function, on the verifier that is left and the oracles so far: the largest set of points of the interaction such that no move
of the prover leaves it, the i-th toss from here leaves it with probability at most the i-th error (0 beyond the list), and within it the
verifier accepts only results of which the claim holds. -/
def Verifier.Enforces [DecidableEq Name] (claim : α → Prop) : Verifier Name α → List (Name × Oracle) → List ℝ≥0∞ → Prop
  | .accept result, _, _ => claim result
  | .reject, _, _ => True
  | .message length next, oracles, errors => ∀ message, message.length = length → (next message).Enforces claim oracles errors
  | .oracle name size next, oracles, errors => ∀ word, size.Holds word → next.Enforces claim ((name, word) :: oracles) errors
  | .toss count next, oracles, errors =>
    chance (List.range count) (fun coins => ¬ (next coins).Enforces claim oracles errors.tail) ≤ errors.headD 0
  | .query names places next, oracles, errors =>
    ∀ found, answers oracles names places = some found → (next found).Enforces claim oracles errors

/-- At all coins the attempt is dropped. -/
def Prover.Drops : Prover Name α → Prop
  | .done _ kept => ¬kept
  | .message _ next | .oracle _ _ _ next | .answer _ _ next => next.Drops
  | .toss count next => ∀ coins, Coins count coins → (next coins).Drops

abbrev Words (Name : Type) : Type := List (Name × Size × (ℕ → Bytes))

variable [DecidableEq Name] (mayDrop : Prop) (agree : β → α → Prop) in
/-- At all coins the verifier follows the prover's schedule and accepts with a result that agrees, unless the attempt may be and is dropped.
Only the symbols that are queried are tested for their length. -/
def Verifier.Accepts (verifier : Verifier Name α) (prover : Prover Name β) (words : Words Name) : Prop :=
  (mayDrop ∧ prover.Drops) ∨ match prover with
  | .done result _ => ∃ outcome, verifier = .accept outcome ∧ agree result outcome
  | .message bytes next => ∃ rest, verifier = .message bytes.length rest ∧ (rest bytes).Accepts next words
  | .oracle name size symbols next => ∃ rest, verifier = .oracle name size rest ∧ rest.Accepts next ((name, size, symbols) :: words)
  | .toss count next => ∃ rest, verifier = .toss count rest ∧ ∀ coins, Coins count coins → (rest coins).Accepts (next coins) words
  | .answer names places next => ∃ rest, ∃ opened : List (Size × (ℕ → Bytes)), verifier = .query names places rest ∧
      names.map (words.lookup ·) = opened.map some ∧
      (∀ word ∈ opened, ∀ place ∈ places, place < word.1.symbols ∧ (word.2 place).length = word.1.symbolLength) ∧
      (rest (opened.map fun word => places.map word.2)).Accepts next words

/-! ## 2. Protocols -/

/-- One committed secret. It is encoded in a word; then a point is drawn and answered, which is to single out one message near the word. The
offline proof, and later a link, ties word and sample to copies and fixes an index; a batch queries one copy, which comes with values
that are tested against the index. The argument of type List Bytes is the verifier's first message, a random string. -/
structure Scheme (Name Secret : Type) where
  (word copy : Name × Size)
  Randomness : Type
  /-- The symbol of the honest word at a place. -/
  encode : List Bytes → Secret → Randomness → ℕ → Bytes
  answerLength : ℕ
  /-- The honest answer at the point of the out-of-domain sample. -/
  answer : List Bytes → Secret → Randomness → (point : Bytes) → Bytes
  /-- The points at which no two messages near the word have the same answer. -/
  Separates : Oracle → (point : Bytes) → Prop
  /-- The message near the word that has this answer at this point. -/
  decode : (point answer : Bytes) → Oracle → Option Secret
  /-- They query the word. The bit names the attempt. -/
  (offline link : List Bytes → (second : Bool) → (point answer : Bytes) → Verifier Name Bytes)
  (copies indexLength valuesLength : ℕ)
  fits : (index : Bytes) → (copy : ℕ) → (values : Bytes) → Bool

def Scheme.proof (scheme : Scheme Name Secret) (linking : Bool) := if linking then scheme.link else scheme.offline

/-- A model, possibly a safeguard, and one online proof for a batch, which has one slot for each request. -/
structure Protocol (Weights Safeguard Verdict : Type) where
  (Name Outcome : Type)
  [names : DecidableEq Name]
  stringLength : ℕ
  model : Scheme Name Weights
  safeguard : Option (Scheme Name Safeguard)
  slots : ℕ
  /-- The part of a prompt that its slot fixes before the proof begins. -/
  fixed : List Token → List Token
  /-- By two bytes of options and the index and values of both secrets. It queries the copies. -/
  online : List Bytes → (options : Bytes) → Bytes × Bytes → Bytes × Bytes → Verifier Name Outcome
  maskLength : Outcome → ℕ
  /-- A client's decision, on the text only or on the reply too, at its slot, with its masks, the mask of the reply if given, prompt and output. -/
  holds : Bool → Outcome → ℕ → Bytes → Option Bytes → List Token → List Token → Bool
  verdictMaskLength : ℕ
  /-- The bit check's decision at a slot, with its masks. -/
  verdict : Outcome → ℕ → Bytes → Option Verdict

attribute [instance] Protocol.names

variable (protocol : Protocol Weights Safeguard Verdict)

/-! ## 3. Round-by-round knowledge soundness -/

/-- Whatever the word is, the point that is drawn after it separates, but for the error. -/
def Scheme.Samples (scheme : Scheme Name Secret) (error : ℝ≥0∞) : Prop :=
  ∀ word, scheme.word.2.Holds word → chance (List.range 1) (fun point => ¬ scheme.Separates word point.flatten) ≤ error

/-- At a point that separates, for every answer and all copies: the offline proof establishes a property of word and sample and ties each copy whose
values pass the test to what is decoded; a link ties it if the property holds. -/
def Scheme.Ties [DecidableEq Name] (scheme : Scheme Name Secret) (string : List Bytes) (errors : Bool → Bool → List ℝ≥0∞)
    (tied : Option Secret → Bytes × Bytes → Oracle → Prop) : Prop := ∃ Established : Oracle → Bytes → Bytes → Prop,
  ∀ word point answer (copies : ℕ → Oracle) second, scheme.word.2.Holds word → point.length = 32 → scheme.Separates word point →
    answer.length = scheme.answerLength → (∀ copy, scheme.copy.2.Holds (copies copy)) →
    let Tied index := index.length = scheme.indexLength → ∀ copy values, 1 ≤ copy → copy ≤ scheme.copies → scheme.fits index copy values →
      tied (scheme.decode point answer word) (index, values) (copies copy)
    (scheme.offline string second point answer).Enforces (fun index => Established word point answer ∧ Tied index) [(scheme.word.1, word)] (errors false second) ∧
    (scheme.link string second point answer).Enforces (fun index => Established word point answer → Tied index) [(scheme.word.1, word)] (errors true second)

/-- The decoder gives the secret at the honest word with the honest answer, at every point. -/
def Scheme.Decodes (scheme : Scheme Name Secret) : Prop := ∀ string secret randomness,
  let word := (List.range scheme.word.2.symbols).map (scheme.encode string secret randomness)
  scheme.word.2.Holds word ∧ ∀ point, point.length = 32 → let answer := scheme.answer string secret randomness point
    answer.length = scheme.answerLength ∧ scheme.decode point answer word = some secret

/-- What a batch is to enforce at each slot, of the decoded weights, the decoded safeguard if any, and the outcome. -/
abbrev Protocol.Goal : Type := Weights → Option Safeguard → protocol.Outcome → ℕ → Sealed → Prop

def Protocol.replyGoal (claim : Weights → List Token → List Token → Prop) : protocol.Goal := fun weights _ outcome slot entry =>
  ∀ prompt, protocol.fixed prompt = entry.prompt →
    protocol.holds false outcome slot entry.masks entry.replyMask prompt entry.output → claim weights prompt entry.output

def Protocol.verdictGoal (textOnly : Bool) (IsRight : Weights → Safeguard → List Token → List Token → Verdict → Prop) :
    protocol.Goal := fun weights found outcome slot entry =>
  ∀ prompt replyMask, protocol.fixed prompt = entry.prompt → protocol.holds textOnly outcome slot entry.masks replyMask prompt entry.output →
    ∀ verdict ∈ protocol.verdict outcome slot entry.verdictMasks, ∃ safeguard ∈ found, IsRight weights safeguard prompt entry.output verdict

/-- The errors of the random string, of a sample, and of each toss of each proof. -/
structure Errors where
  (string sample : ℝ≥0∞)
  (model safeguard : (linking second : Bool) → List ℝ≥0∞)
  online : (options : Bytes) → List ℝ≥0∞

/-- **Round-by-round knowledge soundness.** At a good string and at points that separate, offline proofs, and links where the offline proof's property holds, tie each copy whose values pass the test to what is
decoded, and the online proof enforces the goal, for the weights and safeguard that the copies fix, at every slot, whose entry is fixed before the first toss. Unlike the usual definition:
the decoder reads word and sample only, is unbounded, and finds the committed secret; copies and entries are fixed before the first toss and are
not moves; errors go by the number of the toss. A verifier that always rejects meets it, and so can a constant decoder; completeness and
Scheme.Decodes exclude them. -/
structure Protocol.RoundByRound (goal : protocol.Goal) (errors : Errors) where
  Good : List Bytes → Prop
  Fixes : List Bytes → Bytes × Bytes → Oracle → Weights → Prop
  FixesSafeguard : List Bytes → Bytes × Bytes → Oracle → Option Safeguard → Prop
  string : chance (List.range protocol.stringLength) (¬ Good ·) ≤ errors.string
  sample : protocol.model.Samples errors.sample ∧ ∀ scheme ∈ protocol.safeguard, scheme.Samples errors.sample
  model : ∀ string, Good string →
    protocol.model.Ties string errors.model fun decoded data copy => ∃ weights ∈ decoded, Fixes string data copy weights
  safeguard : ∀ string, Good string → ∀ scheme ∈ protocol.safeguard,
    scheme.Ties string errors.safeguard fun decoded data copy => FixesSafeguard string data copy decoded
  online : ∀ string, Good string → ∀ options data data' copy copy' (entries : ℕ → Sealed),
    protocol.model.copy.2.Holds copy → (∀ scheme ∈ protocol.safeguard, scheme.copy.2.Holds copy') →
    (protocol.online string options data data').Enforces
      (fun outcome => ∀ weights found, Fixes string data copy weights → (protocol.safeguard.isSome → FixesSafeguard string data' copy' found) →
        ∀ slot < protocol.slots, goal weights found outcome slot (entries slot))
      ((protocol.model.copy.1, copy) :: protocol.safeguard.toList.map fun scheme => (scheme.copy.1, copy')) (errors.online options)

/-! ## 4. Honest provers and completeness -/

/-- The copies are numbered from 1. An attempt gives the index and the values of each copy. -/
structure Scheme.Prover (scheme : Scheme Name Secret) where
  secret : Secret
  randomness : scheme.Randomness
  copy : List Bytes → ℕ → ℕ → Bytes
  attempt : List Bytes → (second : Bool) → (point : Bytes) → Iop.Prover Name (Bytes × (ℕ → Bytes))

structure Protocol.Committers where
  model : protocol.model.Prover
  safeguard : ∀ scheme, protocol.safeguard = some scheme → scheme.Prover

/-- An attempt names its options. -/
structure Protocol.Prover where
  copy : ℕ
  entry : ℕ → Sealed
  attempt : List Bytes → Bytes × Bytes → Bytes × Bytes → (second : Bool) → Bytes × Iop.Prover protocol.Name protocol.Outcome

/-- What a committer owes for one copy, at every point; the last argument is what is owed further. Only a first attempt may be dropped. -/
def Scheme.Accepts [DecidableEq Name] (scheme : Scheme Name Secret) (string : List Bytes) (prover : scheme.Prover) (copy : ℕ)
    (next : Words Name → Bytes × Bytes → Prop) : Prop :=
  1 ≤ copy ∧ copy ≤ scheme.copies ∧ ∀ point second, point.length = 32 →
    let answer := scheme.answer string prover.secret prover.randomness point
    answer.length = scheme.answerLength ∧ (scheme.offline string second point answer).Accepts (¬second)
      (fun (index, values) result => result = index ∧ index.length = scheme.indexLength ∧ (values copy).length = scheme.valuesLength ∧
        scheme.fits index copy (values copy) ∧ next [(scheme.copy.1, scheme.copy.2, prover.copy string copy)] (index, values copy))
      (prover.attempt string second point) [(scheme.word.1, scheme.word.2, scheme.encode string prover.secret prover.randomness)]

variable (committers : protocol.Committers) (prover : protocol.Prover)

/-- At every random string all proofs are accepted, and the outcome of the batch has the property. -/
def Protocol.AcceptsBatch (property : protocol.Outcome → Prop) : Prop :=
  ∀ string, Coins protocol.stringLength string → protocol.model.Accepts string committers.model prover.copy fun words model =>
    let batch more safeguard := ∀ second, let (options, attempt) := prover.attempt string model safeguard second
      options.length = 2 ∧ (protocol.online string options model safeguard).Accepts (¬second) (fun _ => property) attempt (words ++ more)
    (protocol.safeguard = none → batch [] ([], [])) ∧ ∀ scheme mem, Scheme.Accepts scheme string (committers.safeguard scheme mem) prover.copy batch

/-- **Completeness** for the client of a slot. -/
def Protocol.Accepts (slot : ℕ) : Prop := let entry := prover.entry slot
  slot < protocol.slots ∧ protocol.AcceptsBatch committers prover fun outcome => entry.masks.length = protocol.maskLength outcome ∧
    protocol.holds false outcome slot entry.masks (some entry.replyMask) entry.prompt entry.output

end FlashProve.Iop
