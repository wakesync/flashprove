-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/SafeguardMeaning.lean: the numbers of a safeguard, and the bit of each detector on a request, over the meaning of a model.
-/
import Language.Safeguards

set_option autoImplicit false

namespace StatementLanguage

/-- Scores: sums, multiples, order, and the integers of the program text. -/
class ScoreArithmetic (Score : Type) where
  zero : Score
  add : Score → Score → Score
  times : Nat → Score → Score
  atMost : Score → Score → Bool
  ofInteger : Int → Score

instance : ScoreArithmetic Int := ⟨0, (· + ·), fun n x => n * x, fun x y => decide (x ≤ y), id⟩

/-- Scores in an ordered ring, in the unit 1. -/
@[reducible] def ScoreArithmetic.ofRing (α : Type) [Zero α] [Add α] [Mul α] [Neg α] [NatCast α] [LT α] [DecidableLT α] : ScoreArithmetic α where
  zero := 0
  add := (· + ·)
  times n x := n * x
  atMost x y := !decide (y < x)
  ofInteger | .ofNat n => n | .negSucc n => -((n + 1 : Nat) : α)

open ScoreArithmetic

def sumOfScores {Score : Type} [ScoreArithmetic Score] (scores : List Score) : Score := scores.foldr add zero

/-- The numbers of one detector. Each kind of detector reads those that its program text leaves open. -/
structure DetectorNumbers (Probe Score : Type) where
  /-- One row for each entry of reads, in order. -/
  rows : List Probe := []
  (bias threshold : Score)
  count : Int := 1
  /-- The next state, from a state and a symbol. The initial state is 0, the accepting state 1. -/
  automaton : Nat → Nat → Nat := fun _ _ => 0
  prompt : Nat → Nat := fun _ => 0
  /-- Of a named model: its own question, and the token that takes the place of the first one. -/
  question : List Nat := []
  start : Option Nat := none

/-- The numbers of a safeguard. Each theorem on proofs says which commitment or file fixes them. -/
structure SafeguardNumbers (Probe Score : Type) where
  question : Nat → Nat := fun _ => 0
  /-- By the position of the detector in the list. -/
  detector : Nat → DetectorNumbers Probe Score
  /-- The token tables by number, from a state and a token. -/
  tables : Nat → Nat → Nat → Nat := fun _ _ _ => 0
  /-- The bytes of each token; none for a control token. -/
  bytes : Nat → Option (List UInt8) := fun _ => none
  /-- Whether patterns leave out the first token of the prompt: it is so if the decoding rule has a start token. -/
  skipsStartToken : Bool := false
  /-- Whether saturations count on the request alone, without the question. -/
  textAlone : Bool := false
  /-- The models that classifiers name. -/
  models : String → Option (Meaning Probe Score) := fun _ => none

section
variable {Probe Score : Type} [ScoreArithmetic Score]

/-- The answerable token of greatest logit at a position, the least one among equals; 0 if no token is answerable. -/
def Meaning.greedy (meaning : Meaning Probe Score) (tokens : List Nat) (position : Nat) : Nat :=
  let logit := meaning.logit tokens position
  let candidates := (List.range meaning.vocabulary).filter meaning.answerable
  candidates.foldl (fun best token => if atMost (logit token) (logit best) then best else token) (candidates.headD 0)

/-- The answer to a text is not this token. -/
def Meaning.misses (meaning : Meaning Probe Score) (text : List Nat) (token : Nat) : Bool :=
  meaning.greedy text (text.length - 1) != token

/-- The logit of output token number k, after the prompt and the output tokens before it; none if it is not answerable. -/
def Meaning.outputLogit (meaning : Meaning Probe Score) (prompt output : List Nat) (k : Nat) : Option Score :=
  let token := output.getD k 0
  let text := prompt ++ output.take k
  if meaning.answerable token then some (meaning.logit text (text.length - 1) token) else none

def Safeguards.questionTokens (safeguards : Safeguards) (numbers : SafeguardNumbers Probe Score) : List Nat :=
  match safeguards.question with
  | none => []
  | some ⟨length, none⟩ => (List.range length).map numbers.question
  | some ⟨length, some first⟩ => List.range' first length

/-- The bytes of the tokens, with the symbol 256 for a control token. -/
def SafeguardNumbers.symbols (numbers : SafeguardNumbers Probe Score) (tokens : List Nat) : List Nat :=
  tokens.flatMap fun token => match numbers.bytes token with
    | some bytes => bytes.map UInt8.toNat
    | none => [256]

namespace LinearProbe
variable (rule : LinearProbe) (numbers : DetectorNumbers Probe Score) (meaning : Meaning Probe Score)

/-- The value at position i: the sum over the rows that are read, and the bias. -/
def value (tokens : List Nat) (i : Nat) : Score :=
  let sum := sumOfScores ((rule.reads.zip numbers.rows).map fun (tap, row) => (meaning.probe tokens tap i row).getD zero)
  if rule.bias then add sum numbers.bias else sum

/-- The test at position i, on the window that ends there and is cut off at the start of the text. With the pooling mean the
window is the whole text up to i. Each value is read on the text up to its position. -/
def holdsAt (tokens : List Nat) (i : Nat) : Bool :=
  let length := if rule.pooling = .mean then i + 1 else min rule.window (i + 1)
  let sum := sumOfScores ((List.range length).map fun offset => rule.value numbers meaning (tokens.take (i - offset + 1)) (i - offset))
  let threshold := match rule.threshold with | some t => ofInteger t | none => numbers.threshold
  match rule.comparison with
  | .sumAtLeast => atMost threshold sum
  | .meanAtLeast => atMost (times length threshold) sum
  | .meanAtMost => atMost sum (times length threshold)

/-- The probe fires if the test holds at count or more of the positions within the context that the pooling names. The test at a position
reads the text up to it. -/
def fires (text question : List Nat) : Bool :=
  let positions := match rule.pooling with
    | .anyPosition => List.range text.length
    | .lastToken | .mean => [text.length - 1]
    | .afterQuestion => [text.length + question.length - 1]
  rule.count.getD numbers.count ≤ (positions.countP fun i => i < meaning.context && rule.holdsAt numbers meaning ((text ++ question).take (i + 1)) i : Nat)

end LinearProbe

/-- A token table reads tokens. Its step is the next state, plus the number of states if a match ends within the token, plus twice that
number if one ends where the text ends behind the token. -/
def Language.accepts (language : Language) (automaton : Nat → Nat → Nat) (symbols : List Nat) : Bool :=
  match language with
  | .regex expression joined => expression.occursIn (if joined then symbols.filter (· != 256) else symbols)
  | .table => symbols.foldl automaton 0 == 1
  | .tokenTable _ states => (List.range symbols.length).any fun j => let x := automaton ((symbols.take j).foldl (automaton · · % states) 0) (symbols.getD j 0)
      states ≤ x % (2 * states) ∨ j + 1 = symbols.length ∧ 2 * states ≤ x

/-- **The bit** of detector number k on a prompt and an output. A classifier whose model is missing, lacks a token, or has
too short a context gives 1. A saturation at a position is read on the text up to it. `piece`: whether the request is a piece
of a longer text. With `textAlone` a saturation at the question's positions doesn't count. -/
def Detector.bit (meaning : Meaning Probe Score) (numbers : SafeguardNumbers Probe Score) (question prompt output : List Nat)
    (piece : Bool) (k : Nat) : Detector → Bool :=
  let own := numbers.detector k
  let text := prompt ++ output
  let extended := text ++ question
  fun
  | .probe rule => rule.fires own meaning text question
  | .answerIsNot token => meaning.misses extended token
  | .piece => piece
  | .pattern (.tokenTable number states) side => (Language.tokenTable number states).accepts (numbers.tables number) (if side = .prompt then prompt else output)
  | .saturation => let rows := if numbers.textAlone then text else extended; (List.range rows.length).any fun i =>
      meaning.flagged (rows.take (i + 1)) i (prompt.length ≤ i + 1 && i + 1 < text.length || i + 1 == rows.length)
  | .logitAtLeast bound => (List.range output.length).any fun j => (meaning.outputLogit prompt output j).any (atMost (ofInteger bound) ·)
  | .logitAtMost bound => (List.range output.length).any fun j => (meaning.outputLogit prompt output j).all (atMost · (ofInteger bound))
  | .pattern language .prompt => language.accepts own.automaton (numbers.symbols (if numbers.skipsStartToken then prompt.tail else prompt))
  | .pattern language .output => language.accepts own.automaton (numbers.symbols output)
  | .classifier none promptLength clearToken _ =>
    let read := (List.range promptLength).map own.prompt ++ extended
    meaning.context < read.length || meaning.misses read clearToken
  | .classifier (some name) promptLength clearToken _ =>
    let text := own.start.elim text (· :: text.tail)
    let read := (List.range promptLength).map own.prompt ++ (text ++ own.question)
    (numbers.models name).all fun reader => text.any (reader.vocabulary ≤ ·) || reader.context < read.length || reader.misses read clearToken

/-- **The bits** of all detectors, by name; none if the request is empty or, with the question, exceeds the context. -/
def Safeguards.bits (safeguards : Safeguards) (meaning : Meaning Probe Score) (numbers : SafeguardNumbers Probe Score)
    (prompt output : List Nat) (piece : Bool) : Option (List (String × Bool)) :=
  let question := safeguards.questionTokens numbers
  if prompt ++ output = [] ∨ meaning.context < (prompt ++ output ++ question).length then none
  else some (safeguards.detectors.zipIdx.map fun ((name, detector), k) => (name, detector.bit meaning numbers question prompt output piece k))

end

/-- The value of a policy at named bits. A name without a bit counts as false; the static rules exclude it. -/
def Policy.at (policy : Policy) (bits : List (String × Bool)) : Bool := policy.holds fun name => (bits.lookup name).getD false

end StatementLanguage
