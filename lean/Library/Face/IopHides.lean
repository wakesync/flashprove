-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopHides.lean: special honest-verifier zero knowledge of the honest provers of a family of interactive oracle proofs, up to a leak.
Limits: it covers one offline proof for each secret and no link; it speaks of first attempts that are kept, and a dropped attempt is paid in full; the simulator need not be efficient and
has secrets of its own; later proofs on a word are covered only by its spare places; the places that a batch reads of a copy depend on the coins alone.
It says nothing at an empty set of valid secrets or of a silent prover; Honest.Complete, of the same provers, excludes the second;
it is itself empty where no batch is admitted or no request is in the relation.
-/
import Face.Iop
import Face.Hides

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Iop
open VerifiableInference
open Compiler (Bytes Sealed Coins digestBytes mean Tosses Dominated BatchLeak)

variable {Name α : Type} [DecidableEq Name]

/-! ## 1. One proof at given coins -/

/-- What the verifier sees of a move. -/
inductive Move (Name : Type)
  | message (bytes : Bytes)
  | oracle (name : Name) (size : Size)
  | toss (count : ℕ)
  | answer (names : List Name) (places : List ℕ) (found : List (List Bytes))

/-- The moves, the prover's result and bit, and the oracles that were sent, the oldest first. -/
structure Play (Name α : Type) where
  moves : List (Move Name)
  result : α
  kept : Bool
  sent : Words Name

/-- The interaction at given coins, by the number of the toss and the place in it. -/
def Prover.play (tosses : Tosses) (given : Words Name) : Prover Name α → List (Move Name) → Words Name → Play Name α
  | .done result kept, moves, sent => ⟨moves, result, kept, sent⟩
  | .message bytes next, moves, sent => next.play tosses given (moves ++ [.message bytes]) sent
  | .oracle name size symbols next, moves, sent => next.play tosses given (moves ++ [.oracle name size]) (sent ++ [(name, size, symbols)])
  | .toss count next, moves, sent =>
    let number := moves.countP fun | .toss _ => true | _ => false
    (next ((List.range count).map fun i => digestBytes (tosses number i))).play tosses given (moves ++ [.toss count]) sent
  | .answer names places next, moves, sent =>
    next.play tosses given (moves ++ [.answer names places ((names.filterMap ((sent.reverse ++ given).lookup ·)).map (places.map ·.2))]) sent

/-- The probability, over uniform coins, that an attempt is dropped. -/
def Prover.dropped : Prover Name α → ℝ≥0∞
  | .done _ kept => if kept then 0 else 1
  | .message _ next | .oracle _ _ _ next | .answer _ _ next => next.dropped
  | .toss count next => mean (List.range count) fun coins => (next coins).dropped

/-! ## 2. The commitments -/

/-- The point of the sample and the coins of the proof. -/
abbrev SetupCoins : Type := Digest × Tosses

/-- The honest side of one commitment at a random string and a point, with its first attempt. -/
structure Held (Name : Type) where
  word : Name × Size × (ℕ → Bytes)
  copy : ℕ → Name × Size × (ℕ → Bytes)
  copies : ℕ
  answer : Bytes
  attempt : Prover Name (Bytes × (ℕ → Bytes))

def Scheme.Prover.held {Secret : Type} {scheme : Scheme Name Secret} (prover : scheme.Prover) (string : List Bytes) (point : Digest) : Held Name :=
  ⟨(scheme.word.1, scheme.word.2, scheme.encode string prover.secret prover.randomness),
    fun copy => (scheme.copy.1, scheme.copy.2, prover.copy string copy), scheme.copies, scheme.answer string prover.secret prover.randomness (digestBytes point),
    prover.attempt string false (digestBytes point)⟩

def Held.play (held : Held Name) (tosses : Tosses) := held.attempt.play tosses [held.word] [] []

/-- What the commitment and its proof show, and the symbols of the word (number 0) and the copies, by number and place. -/
structure Offline (Name : Type) where
  answer : Bytes
  moves : List (Move Name)
  index : Bytes
  values : List Bytes
  table : ℕ → ℕ → Bytes

def Held.offline (held : Held Name) (tosses : Tosses) : Offline Name :=
  let play := held.play tosses
  ⟨held.answer, play.moves, play.result.1, (List.range' 1 held.copies).map play.result.2, fun number place =>
    let (_, size, symbols) := if number = 0 then held.word else held.copy number
    if number ≤ held.copies ∧ place < size.symbols then symbols place else []⟩

/-- The same, with word and copies shown at the given places only. -/
def Offline.at (offline : Offline Name) (places : ℕ → Finset ℕ) : Offline Name :=
  { offline with table := fun number place => if place ∈ places number then offline.table number place else [] }

def Offline.data (offline : Offline Name) (copy : ℕ) : Bytes × Bytes := (offline.index, offline.values.getD (copy - 1) [])

/-! ## 3. The honest side of a family of protocols -/

variable {T : ServiceTypes} {Safeguard Verdict : Type} (protocol : T.Mode → Protocol T.Weights Safeguard Verdict)

/-- The provers, the laws of their random choices, what a batch tells, and the bit checks' masks as
functions of the outcome and of what is told. The commitments are made at the mode "first". -/
structure Honest (Secrets : Type) (Tape : T.Mode → Type) (Report : Type) where
  sample : PMF T.Randomness
  tape : ∀ mode, PMF (Tape mode)
  committers : ∀ mode, Secrets → T.Randomness → (protocol mode).Committers
  prover : ∀ mode, Secrets → T.Randomness → Tape mode → List (List Token × List Token) → (protocol mode).Prover
  slot : ∀ {mode}, Tape mode → ℕ → ℕ
  first : T.Mode
  relation : Secrets → T.Mode → List Token → List Token → Prop
  reports : Secrets → T.Mode → List ClientRequest → (ℕ → ℕ) → List Report
  verdictOf : Report → Option Verdict
  /-- The secrets that a provider may hold, and those of the simulator. -/
  Valid : Secrets → Prop
  blank : Secrets
  masks : ∀ mode, (protocol mode).Outcome → ℕ → List Token → List Token → Option (Bytes × Bytes)
  verdictMasks : ∀ mode, (protocol mode).Outcome → ℕ → Option Verdict → Bytes

variable {protocol} {Secrets Report : Type} {Tape : T.Mode → Type} (honest : Honest protocol Secrets Tape Report)

section
variable (mode : T.Mode) (secrets : Secrets) (string : List Bytes) (coins : ℕ → SetupCoins) (randomness : T.Randomness)

def Honest.held : List (Held (protocol mode).Name) :=
  let committers := honest.committers mode secrets randomness
  committers.model.held string (coins 0).1 ::
    (protocol mode).safeguard.pelim [] fun scheme mem => [(committers.safeguard scheme mem).held string (coins 1).1]

def Honest.offline := (honest.held mode secrets string coins randomness).zipIdx.map fun (held, i) => held.offline (coins i).2

def Honest.KeptOffline : Prop := ∀ entry ∈ (honest.held mode secrets string coins randomness).zipIdx, (entry.1.play (coins entry.2).2).kept
end

/-- The secrets are valid or the simulator's, and the string has its form. -/
def Honest.Starts (secrets : Secrets) (string : List Bytes) : Prop :=
  (honest.Valid secrets ∨ secrets = honest.blank) ∧ Coins (protocol honest.first).stringLength string

/-- All that is fixed before the tape of a batch is drawn. -/
structure Before (T : ServiceTypes) (Secrets : Type) where
  secrets : Secrets
  string : List Bytes
  batch : Batch T.Mode
  coins : ℕ → SetupCoins
  randomness : T.Randomness

variable (before : Before T Secrets) (tape : Tape before.batch.mode)

def Honest.batchProver := honest.prover before.batch.mode before.secrets before.randomness tape
  (before.batch.members.map fun member => (member.1.prompt, member.1.output))

/-- The first attempt on the batch, with its options. -/
def Honest.attempt :=
  let prover := honest.batchProver before tape
  let data := (honest.offline before.batch.mode before.secrets before.string before.coins before.randomness).map (·.data prover.copy)
  prover.attempt before.string (data.getD 0 ([], [])) (data.getD 1 ([], [])) false

def Honest.play (tosses : Tosses) := (honest.attempt before tape).2.play tosses
  ((honest.held before.batch.mode before.secrets before.string before.coins before.randomness).map (·.copy (honest.batchProver before tape).copy)) [] []

/-- What all verifiers of a batch share: the options, the moves and the outcome. -/
abbrev Shared {Weights : Type} (protocol : Protocol Weights Safeguard Verdict) : Type := Bytes × List (Move protocol.Name) × protocol.Outcome

def Honest.told : BatchLeak Report :=
  let corrupted := before.batch.members.zipIdx.filter (·.1.2)
  ((corrupted.map fun member => honest.relation before.secrets before.batch.mode member.1.1.prompt member.1.1.output,
    corrupted.map fun member => honest.slot tape member.2),
    honest.reports before.secrets before.batch.mode (before.batch.members.map (·.1)) (honest.slot tape))

/-- The view of all corrupted clients, with bit checks, but for their masks: the copy, the shared part, and what is told. -/
def Honest.view (tosses : Tosses) : ℕ × Shared (protocol before.batch.mode) × BatchLeak Report :=
  let play := honest.play before tape tosses
  ((honest.batchProver before tape).copy, ((honest.attempt before tape).1, play.moves, play.result), honest.told before tape)

/-- The masks that a client in the relation and the bit check are given are those that the simulator computes. -/
def Honest.MasksFollow (outcome : (protocol before.batch.mode).Outcome) : Prop :=
  let entry := (honest.batchProver before tape).entry
  (∀ member ∈ before.batch.members.zipIdx, let request := member.1.1; let slot := honest.slot tape member.2
    slot < (protocol before.batch.mode).slots ∧ (∀ other < member.2, honest.slot tape other ≠ slot) ∧
    (honest.relation before.secrets before.batch.mode request.prompt request.output →
      (entry slot).prompt = request.prompt ∧ (entry slot).output = request.output ∧
      honest.masks _ outcome slot request.prompt request.output = some ((entry slot).masks, (entry slot).replyMask))) ∧
  ((protocol before.batch.mode).safeguard.isSome → ∀ slot < (protocol before.batch.mode).slots,
    (entry slot).verdictMasks = honest.verdictMasks _ outcome slot ((honest.told before tape).2[slot]?.bind honest.verdictOf))

/-- The batch is admitted at valid secrets or empty at the simulator's, and the proofs before it were kept. -/
def Honest.Runs (admits : T.Mode → List ClientRequest → Prop) : Prop :=
  (honest.Valid before.secrets ∧ admits before.batch.mode (before.batch.members.map (·.1)) ∨ before.secrets = honest.blank ∧ before.batch.members = []) ∧
  Coins (protocol before.batch.mode).stringLength before.string ∧ before.randomness ∈ honest.sample.support ∧
  honest.KeptOffline before.batch.mode before.secrets before.string before.coins before.randomness

/-! ## 4. The definitions -/

/-- **Completeness at all coins.** The committers hold the given weights and safeguard. For all randomness and tapes, on an admitted batch, all proofs are
accepted with an outcome that has the property, and a request in the relation sits in its slot and passes its client's test. -/
def Honest.Complete (secrets : Secrets) (weights : T.Weights) (safeguard : Safeguard) (admits : T.Mode → List ClientRequest → Prop)
    (property : ∀ mode, (ℕ → Sealed) → (protocol mode).Outcome → Prop) : Prop :=
  ∀ mode randomness (tape : Tape mode) requests, admits mode requests →
    let committers := honest.committers mode secrets randomness
    let prover := honest.prover mode secrets randomness tape (requests.map fun request => (request.prompt, request.output))
    committers.model.secret = weights ∧ (∀ scheme mem, (committers.safeguard scheme mem).secret = safeguard) ∧
    (protocol mode).AcceptsBatch committers prover (property mode prover.entry) ∧
    ∀ i request, requests[i]? = some request → honest.relation secrets mode request.prompt request.output →
      let slot := honest.slot tape i
      (prover.entry slot).prompt = request.prompt ∧ (prover.entry slot).output = request.output ∧ (protocol mode).Accepts committers prover slot

/-- **Special honest-verifier zero knowledge, up to a leak.** At every random string and all coins, the view of a kept first attempt has at
most the probabilities of a simulator's law (offline, online), which is not given the secrets. For the commitments the view includes the
answer at the point, the word at any "spare" further places and each copy at any "opens · serves" places. For a batch the law is given the
copy's number, which is uniform, index and values, and the copies at up to "opens" places, which the coins fix; it is independent of what is told. -/
structure Honest.Hides (leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)) (admits : T.Mode → List ClientRequest → Prop)
    (opens serves spare : ℕ) (abortError : ℝ≥0∞) where
  offline : List Bytes → (ℕ → SetupCoins) → PMF (List (Offline (protocol honest.first).Name))
  places : T.Mode → List Bytes → Tosses → ℕ → Finset ℕ
  online : ∀ mode, List Bytes → Tosses → ℕ → List (Bytes × Bytes) → List (ℕ → Bytes) → PMF (Shared (protocol mode))
  abort : List Bytes → ℝ≥0∞
  commitments : ∀ secrets string coins (places : ℕ → ℕ → Finset ℕ), honest.Starts secrets string →
    (∀ i number, (places i number).card ≤ if number = 0 then spare else opens * serves) →
    let cut (shown : List (Offline _)) := shown.zipIdx.map fun (one, i) => one.at (places i)
    Dominated honest.sample (honest.KeptOffline honest.first secrets string coins) (cut ∘ honest.offline honest.first secrets string coins)
      ((offline string coins).map cut)
  batch : ∀ before tosses, honest.Runs before admits →
    let shown := (honest.offline before.batch.mode before.secrets before.string before.coins before.randomness).zipIdx.map fun (one, i) =>
      one.at fun _ => places before.batch.mode before.string tosses i
    Dominated (honest.tape _) (fun tape => (honest.play before tape tosses).kept) (honest.view before · tosses) do
      let copy ← (PMF.uniformOfFintype (Fin ((protocol before.batch.mode).model.copies - 1 + 1))).map (·.val + 1)
      pure (copy, ← online _ before.string tosses copy (shown.map (·.data copy)) (shown.map (·.table copy)), ← leak before.secrets before.batch)
  few : ∀ mode string tosses i, (places mode string tosses i).card ≤ opens
  masks : ∀ before tosses, honest.Runs before admits → honest.Valid before.secrets → ∀ tape ∈ (honest.tape _).support,
    (honest.play before tape tosses).kept → honest.MasksFollow before tape (honest.play before tape tosses).result
  rare : mean (List.range (protocol honest.first).stringLength) abort ≤ abortError
  abortOffline : ∀ secrets string coins, honest.Starts secrets string →
    ∑' randomness, honest.sample randomness * ((honest.held honest.first secrets string coins randomness).map (·.attempt.dropped)).sum ≤ abort string
  abortOnline : ∀ before, honest.Runs before admits → ∑' tape, honest.tape _ tape * (honest.attempt before tape).2.dropped ≤ abort before.string

end FlashProve.Iop
