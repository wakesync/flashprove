-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Protocol
import Statements.Parameters
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Choosing by a condition.** The element _chosen by_ a condition is a fixed element that satisfies it and depends only on it, or nothing if none does. In this section an entry is $0$ if nothing is chosen for it, and outside the array's shape. -/
def chosen {α : Type} (condition : α → Prop) : Option α :=
  if h : ∃ x, condition x then some h.choose else none

/-! **Parameters from one length variant.** _Parameters_ $\Phi$ are what the protocol takes from one length variant of a verifier description (`parametersOf`). They consist of the following.

There is a commitment format for _weights_ $w$ and one for _safeguards_ $g$ (`CommitmentFormat`).
A public function computes logits (`Logits`) from weights. It may fix the architecture of the model, such as the types and sizes of its layers, or leave it to the weights. The tokens are $0, \dots, n - 1$, texts have a greatest length, and they may have to begin with a fixed token.
A set of scores is _permitted_, and there is a highest temperature.
The number that holds the safeguard bits of a slot is below a given bound.
Requests are proved in batches, and a batch has a fixed number of _slots_. A _batch layout_ $p$ says which lists of requests (`ClientRequest`) can form a batch.
The proof of a batch follows a schedule (`Schedule`). There is another schedule for a second attempt, which an honest prover makes if its first fails. The verifier starts from public arrays (`Arrays`), which depend on $p$ and on a random string $\Sigma$. The random string consists of one string for each of a list of names.
There may be an index, given by its index label and by public arrays that depend on $\Sigma$ alone (`Parameters.publicIndex`).
To _read_ the proof, the client of a slot replaces the arrays of given numbers by its own, which depend on its prompt and output, and checks further equations (`Parameters.Reads`). Safeguard bits are read off a slot in the same way, with arrays that depend on the bits. A _mask_ is one more such array, with a given shape.
Each batch layout has two byte strings for the batch header. -/
structure Parameters where
  (weights safeguard : CommitmentFormat)
  logits : weights.Secret → Logits
  (tokens longest : ℕ)
  firstToken : Option Token
  scores : Set ℕ
  highestTemperature : ℕ
  bitsBound : ℕ
  slots : ℕ
  BatchLayout : Type
  Admitted : BatchLayout → List ClientRequest → Prop
  batch : (second : Bool) → Schedule
  arrays : BatchLayout → (string : List Bytes) → Arrays Scalar
  randomString : List Bytes
  index : Option (Bytes × ((string : List Bytes) → Arrays Scalar))
  clientArrays : BatchLayout → (slot : ℕ) →
    (prompt output : List Token) → Option (Arrays Scalar)
  bitsArrays : BatchLayout → (slot bits : ℕ) → Arrays Scalar
  unveilArrays : List ℕ
  maskShape : List ℕ
  describe : BatchLayout → Bytes × Bytes

/-! **Well-formed requests.** Let $\Phi$ be the parameters of a length variant of a verifier description (`Parameters`). A prompt $x$ with an output $y$ is _well formed_ if the score of their decoded request (`request`) is below $42$, every number in $x$ after the first is below $2^{32}$, and the request fits the tokens, the greatest length and the first token of $\Phi$ (`DecodedRequest.Fits`). -/
def Parameters.WellFormed (Φ : Parameters)
    (prompt output : List Token) : Prop :=
  let r := request prompt output
  r.score < 42 ∧ (∀ n ∈ prompt.tail, n < 2 ^ 32) ∧
    r.Fits Φ.tokens Φ.longest Φ.firstToken

/-! **Valid outputs.** Let $\Phi$ be parameters (`Parameters`) and $w$ weights. An output $y$ is _valid_ for $w$ and a prompt $x$ if $x$ with $y$ is well formed (`Parameters.WellFormed`), and the gaps of their decoded request under the logits of $w$ (`gap`) meet its score (`DecodedRequest.MeetsScore`). -/
def Parameters.ValidOutput (Φ : Parameters)
    (weights : Φ.weights.Secret) (prompt output : List Token) : Prop :=
  let r := request prompt output
  Φ.WellFormed prompt output ∧
    r.MeetsScore (gap Φ.tokens (Φ.logits weights) r)

/-! **Allowed prompts.** Parameters $\Phi$ (`Parameters`) _allow_ a prompt (`request`) if it isn't empty, its score is permitted, and its temperature is at most the highest. -/
def Parameters.Allows (Φ : Parameters) (prompt : List Token) : Prop :=
  let r := request prompt []
  prompt ≠ [] ∧ r.score ∈ Φ.scores ∧
    r.temperature ≤ Φ.highestTemperature

/-! **Public arrays with the point of the index.** With an index, the point at the start of its sample replaces array $2^{24}$ among the public arrays. -/
def Parameters.arraysAt (Φ : Parameters) (p : Φ.BatchLayout)
    (string : List Bytes) (indexSample : Bytes) : Arrays Scalar :=
  if Φ.index.isSome then Function.update (Φ.arrays p string)
    (2 ^ 24) (entriesOf 16 [1] indexSample)
  else Φ.arrays p string

/-! **The initial arrays of the proof of a batch.** Let $\Phi$ be parameters (`Parameters`) and $p$ a batch layout. The proof of a batch is given the random string $\Sigma$ and the samples of both copies (`CommitmentFormat.sample`). Its _initial arrays_ come from the points and answers in these, in arrays $3$ and $2$, and $10$ and $9$, and from the public arrays at $p$ (`Parameters.arraysAt`). -/
def Parameters.start (Φ : Parameters) (p : Φ.BatchLayout)
    (string : List Bytes) (sample sample' indexSample : Bytes) : Held :=
  let arrays := Φ.arraysAt p string indexSample
  let known (S : CommitmentFormat) (i j : ℕ) (sample : Bytes) :=
    knownArrays (S.rows + S.spareRows) i j (sample.take 32)
      (sample.drop 32)
  (withDomain (known Φ.weights 3 2 sample
    (known Φ.safeguard 10 9 sample' arrays)), 0)

/-! **The index of parameters.** The index of parameters is that of the first attempt's schedule (`Schedule.publicIndex`). -/
def Parameters.publicIndex (Φ : Parameters) : Option PublicIndex :=
  Φ.index.map fun (label, arrays) =>
    (Φ.batch false).publicIndex label arrays

/-! **The verifier of a batch.** The _verifier of a batch_ in a first or second attempt runs the schedule of $\Phi$ for this attempt (`Schedule.run`) from the initial arrays (`Parameters.start`). With an index, it runs under the key (`Schedule.runUnderKey`). -/
def Parameters.verifier (Φ : Parameters) (p : Φ.BatchLayout)
    (second : Bool) (string : List Bytes)
    (sample sample' indexSample : Bytes) : Verifier Held :=
  let R := Φ.batch second
  let start := Φ.start p string sample sample' indexSample
  if Φ.index.isSome then R.runUnderKey start indexSample
  else R.run R.steps 0 start

/-! **A reader's view of the arrays.** A reader sees arrays _with its own_ in the places that the parameters list. -/
def Parameters.withOwn (Φ : Parameters) (σ own : Arrays Scalar) :
    Arrays Scalar :=
  fun i => if i ∈ Φ.unveilArrays then own i else σ i

/-! **Reading a proof.** Let the verifier of a batch have accepted with arrays and coins. A reader _accepts_ if these solve the readers' equations (`Held.Solves`) once its own arrays (`Parameters.withOwn`) and its mask, as array $7$, have replaced the verifier's. -/
def Parameters.Reads (Φ : Parameters) (second : Bool) (held : Held)
    (own : Arrays Scalar) (mask : Bytes) : Prop :=
  let σ : Arrays Scalar := fun i =>
    if i = 7 then entriesOf 16 Φ.maskShape mask
    else Φ.withOwn held.1 own i
  ∀ equation ∈ (Φ.batch second).unveilEquations,
    Held.Solves (σ, held.2) equation

/-! **The client's acceptance.** The client of a slot _accepts_ a prompt $x$ and an output $y$ with a mask if it accepts as a reader (`Parameters.Reads`) with its arrays for them, the score of $x$ is below $42$, and all other numbers in $x$ and $y$ and their lengths are below $2^{32}$. -/
def Parameters.acceptsSlot (Φ : Parameters) (p : Φ.BatchLayout)
    (second : Bool) (held : Held) (slot : ℕ) (mask : Bytes)
    (prompt output : List Token) : Prop :=
  (∃ score ∈ prompt.head?, score < 42) ∧
    (∀ n ∈ prompt.tail.length :: output.length ::
      prompt.tail ++ output, n < 2 ^ 32) ∧
    ∃ own ∈ Φ.clientArrays p slot prompt output,
      Φ.Reads second held own mask

/-! **Reading the safeguard bits of a slot.** The safeguard bits that are _read_ off a slot with a mask are the least number below the bound with whose arrays a reader accepts (`Parameters.Reads`), if there is one. -/
def Parameters.readBits (Φ : Parameters) (p : Φ.BatchLayout)
    (second : Bool) (held : Held) (slot : ℕ) (mask : Bytes) :
    Option ℕ :=
  (List.range Φ.bitsBound).find? fun bits =>
    Φ.Reads second held (Φ.bitsArrays p slot bits) mask

end Statements
