-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Hides.lean: honest-verifier zero knowledge of a protocol's honest provers, at every list of the verifier's coins. No hash function occurs in it.
Limits: it speaks of first attempts that are kept; a dropped attempt is paid in full (abort). The simulators are laws: they may be picked by choice, and their time is not bounded.
The protocol, with its shapes, slots and copies, is public. The draws are read for their laws. Salts and the form of the provers stand in Face/HidesForm.
-/
import Face.CompilerService
import Face.RoundValue
import Face.CompilerComplete

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α : Type} [DecidableEq Name]

/-! ## 1. One proof at given coins -/

/-- What the verifier sees of a move. An answer holds the contents of the leaves, without their salts. -/
inductive Move (Name : Type)
  | message (bytes : Bytes)
  | oracle (name : Name) (shape : TreeShape)
  | coins (count : ℕ)
  | draw (cells : List Cell)
  | answer (names : List Name) (places : List ℕ) (marked : Bool) (found : List (List Bytes))
  | work (bits : ℕ)

/-- The verifier's coins, by the number of the toss and the place in it. -/
abbrev Tosses : Type := ℕ → ℕ → Digest

abbrev Oracles (Name : Type) : Type := List (Name × TreeShape × Leaves)

/-- The moves, the result, and the oracles that were sent, the oldest first. -/
structure Play (Name α : Type) where
  moves : List (Move Name)
  result : α
  sent : Oracles Name

/-- The interaction at given coins, after the given moves, over the given oracles and those that were sent. Every proof of work succeeds. -/
def Strategy.play (tosses : Tosses) (given : Oracles Name) : Strategy Name α → List (Move Name) → Oracles Name → Play Name α
  | .done result, moves, sent => ⟨moves, result, sent⟩
  | .message bytes next, moves, sent => next.play tosses given (moves ++ [.message bytes]) sent
  | .oracle name shape leaves next, moves, sent => next.play tosses given (moves ++ [.oracle name shape]) (sent ++ [(name, shape, leaves)])
  | .coins count next, moves, sent => (next (values moves count)).play tosses given (moves ++ [.coins count]) sent
  | .draw cells next, moves, sent => (next (values moves cells.length)).play tosses given (moves ++ [.draw cells]) sent
  | .answer names places marked next, moves, sent =>
    let found := (names.filterMap ((sent.reverse ++ given).lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2
    next.play tosses given (moves ++ [.answer names places marked found]) sent
  | .work bits next, moves, sent => (next true).play tosses given (moves ++ [.work bits]) sent
where values (moves : List (Move Name)) (count : ℕ) : List Bytes := (List.range count).map fun i =>
  digestBytes (tosses (moves.countP fun | .coins _ | .draw _ => true | _ => false) i)

/-- The probability, over uniform coins, that an attempt is dropped. -/
def Strategy.dropped : Strategy Name (α × Bool) → ℝ≥0∞
  | .done result => if result.2 then 0 else 1
  | .message _ next | .oracle _ _ _ next | .answer _ _ _ next => next.dropped
  | .coins count next => mean (List.range count) fun values => (next values).dropped
  | .draw cells next => mean cells fun values => (next values).dropped
  | .work _ next => (next true).dropped

/-- The places at which the moves open the oracle of a name. -/
def opened (moves : List (Move Name)) (name : Name) : Finset ℕ :=
  (moves.flatMap fun | .answer names places _ _ => if name ∈ names then places else [] | _ => []).toFinset

/-- A part of a leaf without salt, by the numbers of the oracle, the leaf and the part. A leaf that is hashed whole has one part. -/
def Play.part (play : Play Name α) : ℕ × ℕ × ℕ → Option Bytes := fun (oracle, place, part) => do
  let (_, shape, leaves) ← play.sent[oracle]?
  let count ← match shape.rule with | .salted _ _ => none | .whole => some 1 | .parts count => some count
  guard (place < shape.leaves ∧ part < count)
  pure (((leaves place).2.drop (shape.leafLength / count * part)).take (shape.leafLength / count))

def Play.Opens (play : Play Name α) (position : ℕ × ℕ × ℕ) : Prop :=
  ∃ oracle ∈ play.sent[position.1]?, position.2.1 ∈ opened play.moves oracle.1

/-- On the event "kept", the view has at most the probabilities of the simulated law. -/
def Dominated {Ω View : Type} (law : PMF Ω) (kept : Ω → Prop) (view : Ω → View) (simulated : PMF View) : Prop :=
  ∀ seen, eventProbability law {ω | kept ω ∧ view ω = seen} ≤ simulated seen

/-- **Leaves without salt cannot be guessed**: no part is a given string or another part, and no part that stays shut is guessed from the
view, but for the error. -/
structure Unguessable {Ω View Position : Type} (law : PMF Ω) (kept : Ω → Prop) (view : Ω → View) (part : Ω → Position → Option Bytes)
    (Opens : Ω → Position → Prop) (error : ℝ≥0∞) : Prop where
  new : ∀ position string, eventProbability law {ω | kept ω ∧ part ω position = some string} ≤ error
  apart : ∀ position other, position ≠ other →
    eventProbability law {ω | kept ω ∧ part ω position ≠ none ∧ part ω position = part ω other} ≤ error
  shut : ∀ position (guess : View → Bytes),
    eventProbability law {ω | kept ω ∧ ¬ Opens ω position ∧ part ω position = some (guess (view ω))} ≤ error

/-! ## 2. The commitments -/

/-- The anchor's root, the point of its sample, and the coins of the one-time proof. -/
structure SetupCoins where
  (root point : Digest)
  tosses : Tosses

/-- The honest side of one commitment at a random string, a root and a point, without the secret's type. -/
structure Held (Name : Type) where
  (anchor sealed : Name × TreeShape × Leaves)
  copy : ℕ → Name × TreeShape × Leaves
  copies : ℕ
  attempts : Attempts Name (Bytes × (ℕ → Bytes))

def Committed.Prover.held {Secret : Type} {part : Committed Name Secret} (prover : part.Prover) (string : List Bytes) (coins : SetupCoins) :
    Held Name :=
  let (root, point) := (digestBytes coins.root, digestBytes coins.point)
  ⟨(part.anchor.1, part.anchor.2, part.leaf string prover.secret prover.randomness),
    (part.sealName, part.sealShape, part.sealLeaf string prover.secret prover.randomness root point),
    fun copy => (part.copy.1, part.copy.2, prover.copy string copy), part.copies, prover.attempts string root point⟩

variable {Weights Safeguard Verdict : Type}

def Protocol.Committers.held {protocol : Protocol Weights Safeguard Verdict} (committers : protocol.Committers) (string : List Bytes)
    (coins : ℕ → SetupCoins) : List (Held protocol.Name) :=
  committers.model.held string (coins 0) :: protocol.safeguard.pelim [] fun part mem => [(committers.safeguard part mem).held string (coins 1)]

/-- The first attempt of the one-time proof. -/
def Held.play (held : Held Name) (tosses : Tosses) := (held.attempts false).2.play tosses [held.anchor, held.sealed] [] []

/-- What a one-time proof shows, and the contents of the anchor (number 0) and of the copies, by number and place. -/
structure Offline (Name : Type) where
  options : Bytes
  moves : List (Move Name)
  index : Bytes
  values : List Bytes
  table : ℕ → ℕ → Bytes

def Held.offline (held : Held Name) (tosses : Tosses) : Offline Name :=
  let play := held.play tosses
  ⟨(held.attempts false).1, play.moves, play.result.1.1, (List.range' 1 held.copies).map play.result.1.2,
    fun number place => let (_, shape, leaves) := if number = 0 then held.anchor else held.copy number
      if number ≤ held.copies ∧ place < shape.leaves then (leaves place).2 else []⟩

/-- The same, with anchor and copies shown at the given places only. -/
def Offline.at (offline : Offline Name) (places : ℕ → Finset ℕ) : Offline Name :=
  { offline with table := fun copy place => if place ∈ places copy then offline.table copy place else [] }

/-- The index and the values of a copy, as a batch takes them over. -/
def Offline.data (offline : Offline Name) (copy : ℕ) : Bytes × Bytes := (offline.index, offline.values.getD (copy - 1) [])

/-! ## 3. The honest side of a family of protocols -/

variable {T : ServiceTypes} (protocol : T.Mode → Protocol T.Weights Safeguard Verdict)

/-- What a batch tells beside its proof: for the corrupted requests whether they pass and their slots, and the bit check's reports. -/
abbrev BatchLeak (Report : Type := SlotReport) : Type := (List Bool × List ℕ) × List Report

/-- The provers, the laws of their random choices, and what a simulator needs: secrets of its own, and the bit checks' masks as functions of
the outcome and of what is told. By default a report is FlashProve's (Face/Leak). -/
structure Honest (Secrets : Type) (Tape : T.Mode → Type) (Report : Type := SlotReport) extends Strategies protocol Secrets Tape where
  sample : RandomizedOracleAlgorithm T.Randomness
  first : T.Mode
  relation : Secrets → T.Mode → List Token → List Token → Prop
  reports : Secrets → T.Mode → List ClientRequest → (ℕ → ℕ) → List Report
  verdictOf : Report → Option Verdict := by exact (·.verdict)
  /-- The secrets that a provider may hold, and those of the simulator. -/
  Valid : Secrets → Prop
  blank : Secrets
  masks : ∀ mode, (protocol mode).Outcome → ℕ → List Token → List Token → Option (Bytes × Bytes)
  verdictMasks : ∀ mode, (protocol mode).Outcome → ℕ → Option Verdict → Bytes

/-- The law of a program that makes no query. -/
def lawOf {β : Type} (program : RandomizedOracleAlgorithm β) : PMF β := program.run fun _ _ => false

variable {protocol} {Secrets Report : Type} {Tape : T.Mode → Type} (honest : Honest protocol Secrets Tape Report)

def Honest.held (mode : T.Mode) (secrets : Secrets) (string : List Bytes) (coins : ℕ → SetupCoins) (randomness : T.Randomness) :=
  (honest.committers mode secrets randomness).held string coins

/-- What the one-time proofs show, each at coins of its own. -/
def Honest.offline (mode : T.Mode) (secrets : Secrets) (string : List Bytes) (coins : ℕ → SetupCoins) (randomness : T.Randomness) :=
  (honest.held mode secrets string coins randomness).zipIdx.map fun (held, i) => held.offline (coins i).tosses

def Honest.KeptOffline (mode : T.Mode) (secrets : Secrets) (string : List Bytes) (coins : ℕ → SetupCoins) (randomness : T.Randomness) : Prop :=
  ∀ entry ∈ (honest.held mode secrets string coins randomness).zipIdx, (entry.1.play (coins entry.2).tosses).result.2

/-- The secrets are valid or the simulator's, and the string has its form. -/
def Honest.Starts (secrets : Secrets) (string : List Bytes) : Prop :=
  (honest.Valid secrets ∨ secrets = honest.blank) ∧ Coins (protocol honest.first).randomString.length string

/-- All that is fixed before the tape of a batch is drawn. -/
structure Before (T : ServiceTypes) (Secrets : Type) where
  secrets : Secrets
  string : List Bytes
  batch : Batch T.Mode
  coins : ℕ → SetupCoins
  randomness : T.Randomness

variable (before : Before T Secrets) (tape : Tape before.batch.mode)

def Honest.prover := honest.strategy before.batch.mode before.secrets before.randomness tape
  (before.batch.members.map fun member => (member.1.prompt, member.1.output))

def Honest.attempts :=
  let data := (honest.offline before.batch.mode before.secrets before.string before.coins before.randomness).map (·.data (honest.prover before tape).copy)
  (honest.prover before tape).attempts before.string (data.getD 0 ([], [])) (data.getD 1 ([], []))

/-- The first attempt on the batch, with its options. -/
def Honest.attempt := honest.attempts before tape false

def Honest.copies :=
  (honest.held before.batch.mode before.secrets before.string before.coins before.randomness).map (·.copy (honest.prover before tape).copy)

def Honest.play (tosses : Tosses) := (honest.attempt before tape).2.play tosses (honest.copies before tape) [] []

/-- What all verifiers of a batch share, the free bytes, the options and the moves, and the prover's outcome. -/
abbrev Shared (protocol : Protocol Weights Safeguard Verdict) : Type := Bytes × Bytes × List (Move protocol.Name) × protocol.Outcome

def Honest.told : BatchLeak Report :=
  let corrupted := before.batch.members.zipIdx.filter (·.1.2)
  ((corrupted.map fun member => honest.relation before.secrets before.batch.mode member.1.1.prompt member.1.1.output,
    corrupted.map fun member => honest.slot tape member.2),
    honest.reports before.secrets before.batch.mode (before.batch.members.map (·.1)) (honest.slot tape))

/-- The view of all corrupted clients, with bit checks, but for their masks: the copy, the shared part, and what is told. -/
def Honest.view (tosses : Tosses) : ℕ × Shared (protocol before.batch.mode) × BatchLeak Report :=
  let play := honest.play before tape tosses
  ((honest.prover before tape).copy,
    ((honest.prover before tape).free, (honest.attempt before tape).1, play.moves, play.result.1), honest.told before tape)

/-- The masks that a client in the relation is given, and the bit check's where the protocol has a safeguard, are those that the simulator computes. -/
def Honest.MasksFollow (outcome : (protocol before.batch.mode).Outcome) : Prop :=
  let seat := (honest.prover before tape).seat
  (∀ member ∈ before.batch.members.zipIdx, let request := member.1.1; let slot := honest.slot tape member.2
    slot < (protocol before.batch.mode).slots ∧ (∀ other < member.2, honest.slot tape other ≠ slot) ∧
    (honest.relation before.secrets before.batch.mode request.prompt request.output →
      (seat slot).prompt = request.prompt ∧ (seat slot).output = request.output ∧
      honest.masks _ outcome slot request.prompt request.output = some ((seat slot).masks, (seat slot).replyMask))) ∧
  ((protocol before.batch.mode).safeguard.isSome → ∀ slot < (protocol before.batch.mode).slots,
    (seat slot).verdictMasks = honest.verdictMasks _ outcome slot ((honest.told before tape).2[slot]?.bind honest.verdictOf))

/-- The batch is admitted at valid secrets or empty at the simulator's, and the one-time proofs before it were kept. -/
def Honest.Runs (admits : T.Mode → List ClientRequest → Prop) : Prop :=
  (honest.Valid before.secrets ∧ admits before.batch.mode (before.batch.members.map (·.1)) ∨ before.secrets = honest.blank ∧ before.batch.members = []) ∧
  Coins (protocol before.batch.mode).randomString.length before.string ∧ before.randomness ∈ (lawOf honest.sample).support ∧
  honest.KeptOffline before.batch.mode before.secrets before.string before.coins before.randomness

/-! ## 4. The definition -/

/-- A batch opens each copy at up to "opens" places and a copy serves up to "serves" batches; an anchor can be opened at "spare" further places, for later proofs on it; bounds on the probability of a dropped first
attempt and on guessing a part of a leaf. -/
structure HidingBounds where
  (opens serves spare : ℕ)
  (abort guess : ℝ≥0∞)

/-- **Special honest-verifier zero knowledge, up to a leak.** At every random string and every choice of the verifier's coins, at valid or blank secrets and for admitted batches, the view of
a kept first attempt has at most the probabilities of a simulator's law (offline, online), which is not given the secrets. For the one-time proofs this includes what they open of the seal, and anchors and copies
at any places within the budget. For a batch the law is given the copy's number, which is uniform, the index and values, and the copies at few places, which
the coins fix; it is independent of what is told, which has the law of the leak. -/
structure Honest.Hides (leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)) (admits : T.Mode → List ClientRequest → Prop) (bounds : HidingBounds) where
  offline : List Bytes → (ℕ → SetupCoins) → PMF (List (Offline (protocol honest.first).Name))
  /-- The places at which a batch reads the copy of each secret. -/
  places : T.Mode → List Bytes → Tosses → ℕ → Finset ℕ
  online : ∀ mode, List Bytes → Tosses → ℕ → List (Bytes × Bytes) → List (ℕ → Bytes) → PMF (Shared (protocol mode))
  abort : List Bytes → ℝ≥0∞
  commitments : ∀ secrets string coins (places : ℕ → ℕ → Finset ℕ), honest.Starts secrets string →
    (∀ i copy, (places i copy).card ≤ if copy = 0 then bounds.spare else bounds.opens * bounds.serves) →
    let cut (shown : List (Offline _)) := shown.zipIdx.map fun (one, i) => one.at (places i)
    Dominated (lawOf honest.sample) (honest.KeptOffline honest.first secrets string coins) (cut ∘ honest.offline honest.first secrets string coins)
      ((offline string coins).map cut)
  batch : ∀ before tosses, honest.Runs before admits →
    let shown := (honest.offline before.batch.mode before.secrets before.string before.coins before.randomness).zipIdx.map fun (one, i) =>
      one.at fun _ => places before.batch.mode before.string tosses i
    Dominated (lawOf (honest.seededTape _)) (fun tape => (honest.play before tape tosses).result.2) (honest.view before · tosses) do
      let copy ← (PMF.uniformOfFintype (Fin ((protocol before.batch.mode).model.copies - 1 + 1))).map (·.val + 1)
      pure (copy, ← online _ before.string tosses copy (shown.map (·.data copy)) (shown.map (·.table copy)), ← leak before.secrets before.batch)
  few : ∀ mode string tosses i, (places mode string tosses i).card ≤ bounds.opens
  masks : ∀ before tosses, honest.Runs before admits → honest.Valid before.secrets → ∀ tape ∈ (lawOf (honest.seededTape _)).support,
    (honest.play before tape tosses).result.2 → honest.MasksFollow before tape (honest.play before tape tosses).result.1
  /-- The batch is chosen after the string is known. -/
  rare : mean (protocol honest.first).randomString abort ≤ bounds.abort
  abortOffline : ∀ secrets string coins, honest.Starts secrets string →
    ∑' randomness, lawOf honest.sample randomness *
      ((honest.held honest.first secrets string coins randomness).map fun held => (held.attempts false).2.dropped).sum ≤ abort string
  abortOnline : ∀ before, honest.Runs before admits →
    ∑' tape, lawOf (honest.seededTape _) tape * (honest.attempt before tape).2.dropped ≤ abort before.string
  /-- Even for a party that knows anchors and copies in full. -/
  leavesOffline : ∀ secrets string coins, honest.Starts secrets string →
    let play (randomness : T.Randomness) (i : ℕ) := ((honest.held honest.first secrets string coins randomness)[i]?).map (Held.play · (coins i).tosses)
    Unguessable (lawOf honest.sample) (honest.KeptOffline honest.first secrets string coins) (honest.offline honest.first secrets string coins)
      (fun randomness ((i, position) : ℕ × ℕ × ℕ × ℕ) => (play randomness i).bind (Play.part · position))
      (fun randomness (i, position) => ∃ one ∈ play randomness i, Play.Opens one position) bounds.guess
  leavesOnline : ∀ before tosses, honest.Runs before admits →
    Unguessable (lawOf (honest.seededTape _)) (fun tape => (honest.play before tape tosses).result.2) (honest.view before · tosses)
      (fun tape => (honest.play before tape tosses).part) (fun tape => (honest.play before tape tosses).Opens) bounds.guess

end FlashProve.Compiler
