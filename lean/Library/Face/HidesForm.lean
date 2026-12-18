-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/HidesForm.lean: what the compiler needs of the form of the honest provers beside Honest.Hides: fresh salts, hash inputs that can be
told apart, one release for all modes, and sizes. Beyond their form, their sizes and their independence of the salts, no condition speaks of what the moves show.
-/
import Face.Hides
import Face.RoundForm
import Face.Commitments

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α : Type} [DecidableEq Name]

/-! ## 1. Salts -/

def drawBytes (length : ℕ) : RandomizedOracleAlgorithm Bytes := .sample (256 ^ length - 1) fun value => .done (littleEndian length value)

/-- The law does not change if a part of the value is replaced by so many uniform bytes. -/
def FreshIn {Ω Value : Type} (law : PMF Ω) (value : Ω → Value) (length : ℕ) (replace : Bytes → Value → Value) : Prop :=
  law.map value = law.bind fun ω => (lawOf (drawBytes length)).map (replace · (value ω))

/-- Another salt at a place of a salted tree. -/
def TreeShape.withSalt (shape : TreeShape) (leaves : Leaves) (place : ℕ) (salt : Bytes) : Leaves :=
  if shape.rule.saltLength ≠ 0 ∧ place < shape.leaves then Function.update leaves place (salt, (leaves place).2) else leaves

/-- Another salt at a place of the oracle with this number. -/
def Strategy.withSalt (place : ℕ) (salt : Bytes) : Strategy Name α → ℕ → Strategy Name α
  | .done result, _ => .done result
  | .message bytes next, which => .message bytes (next.withSalt place salt which)
  | .oracle name shape leaves next, 0 => .oracle name shape (shape.withSalt leaves place salt) next
  | .oracle name shape leaves next, later + 1 => .oracle name shape leaves (next.withSalt place salt later)
  | .coins count next, which => .coins count fun values => (next values).withSalt place salt which
  | .draw cells next, which => .draw cells fun values => (next values).withSalt place salt which
  | .answer names places marked next, which => .answer names places marked (next.withSalt place salt which)
  | .work bits next, which => .work bits fun found => (next found).withSalt place salt which

def Attempts.withSalt (attempts : Attempts Name α) (oracle place : ℕ) (salt : Bytes) : Attempts Name α :=
  Function.update attempts false ((attempts false).1, (attempts false).2.withSalt place salt oracle)

/-- What the compiler reads of a commitment: the leaves inside the anchor and inside the copies 1 to "copies". -/
def Held.trim (held : Held Name) : Held Name :=
  let cut (oracle : Name × TreeShape × Leaves) : Name × TreeShape × Leaves :=
    (oracle.1, oracle.2.1, fun place => if place < oracle.2.1.leaves then oracle.2.2 place else default)
  { held with
    anchor := cut held.anchor
    copy := fun copy => if 1 ≤ copy ∧ copy ≤ held.copies then cut (held.copy copy) else (held.anchor.1, held.anchor.2.1, default) }

/-- The ways to replace one salt of a commitment: of the anchor, of its seal, of a copy, or of an oracle of the first attempt. -/
inductive Held.Resalts : (Bytes → Held Name → Held Name) → Prop
  | anchor (place) : Resalts fun salt held =>
    { held with anchor := (held.anchor.1, held.anchor.2.1, held.anchor.2.1.withSalt held.anchor.2.2 place salt) }
  | sealed : Resalts fun salt held =>
    { held with sealed := (held.sealed.1, held.sealed.2.1, fun place => (salt, (held.sealed.2.2 place).2)) }
  | copy (copy place) : Resalts fun salt held =>
    let (name, shape, leaves) := held.copy copy
    if 1 ≤ copy ∧ copy ≤ held.copies then { held with copy := Function.update held.copy copy (name, shape, shape.withSalt leaves place salt) } else held
  | proof (oracle place) : Resalts fun salt held => { held with attempts := held.attempts.withSalt oracle place salt }

variable {Weights Safeguard Verdict : Type}

/-- The same for a batch, with the length of the salt: one of the four salts of a slot, or of an oracle of the first attempt. -/
inductive Protocol.Prover.Resalts {protocol : Protocol Weights Safeguard Verdict} : ℕ → (Bytes → protocol.Prover → protocol.Prover) → Prop
  | seat (slot) (_ : slot < protocol.slots) (length) (replace : Bytes → Seat → Seat)
    (_ : (length, replace) ∈ [(40, fun salt seat => { seat with salt }), (40, fun replySalt seat => { seat with replySalt }),
      (32, fun verdictSalt seat => { seat with verdictSalt }), (32, fun nameSalt seat => { seat with nameSalt })]) :
    Resalts length fun salt prover => { prover with seat := Function.update prover.seat slot (replace salt (prover.seat slot)) }
  | proof (oracle place) : Resalts 32 fun salt prover =>
    { prover with attempts := fun string data data' => (prover.attempts string data data').withSalt oracle place salt }

/-! ## 2. Hash inputs and sizes -/

/-- A regular tree with at most 2^40 leaves of the stated length, none of them in a single part. -/
def TreeShape.Carries (shape : TreeShape) (leaves : Leaves) : Prop :=
  shape.Regular ∧ shape.leaves ≤ 2 ^ 40 ∧ (∀ count, shape.rule = .parts count → 2 ≤ count) ∧
    ∀ place < shape.leaves, (leaves place).2.length = shape.leafLength

/-- On every path on which the searches succeed: names are new, cells are fresh and distinct, answers name trees and stay inside them, and a proof of work has at
most 55 bits. The arguments are the trees so far and the coins taken at this state of the transcript. -/
def Strategy.Regular : Strategy Name α → List (Name × TreeShape) → ℕ → Prop
  | .done _, _, _ => True
  | .message bytes next, trees, taken => next.Regular trees (if bytes = [] then taken else 0)
  | .oracle name shape leaves next, trees, _ =>
    trees.lookup name = none ∧ shape.Carries leaves ∧ next.Regular ((name, shape) :: trees) 0
  | .coins count next, trees, taken => taken + count ≤ 2 ^ 64 ∧ ∀ values, Coins count values → (next values).Regular trees (taken + count)
  | .draw cells next, trees, taken => cells.Nodup ∧ (∀ cell ∈ cells, cell.Fresh taken) ∧ ∀ values, Coins cells.length values → (next values).Regular trees 0
  | .answer names places marked next, trees, taken =>
    (∀ name ∈ names, ∃ shape ∈ trees.lookup name, ∀ place ∈ places, place < shape.leaves) ∧ next.Regular trees (if marked then 0 else taken)
  | .work bits next, trees, _ => bits ≤ 55 ∧ (next true).Regular trees 0

/-- The number of states of the transcript after the first. The bit says whether messages are pending. -/
def states : List (Move Name) → Bool → ℕ
  | [], _ => 0
  | .message bytes :: rest, pending => states rest (pending || bytes ≠ [])
  | .coins _ :: rest, pending | .answer _ _ false _ :: rest, pending => pending.toNat + states rest false
  | _ :: rest, pending => pending.toNat + 1 + states rest false

/-- Bounds for one proof on the moves, the states, the oracles and the slots, and on the queries of the release and of a first attempt on a batch. -/
structure ProverSizes where
  (moves states oracles slots start batch : ℕ)

def Salted (oracle : Name × TreeShape × Leaves) : Prop :=
  oracle.2.1.rule.saltLength ≠ 0 ∧ 0 < oracle.2.1.leaves ∧ oracle.2.1.Carries oracle.2.2

/-- The first attempt has two option bytes, is regular, and is small at all coins. -/
def Attempts.Small (attempts : Attempts Name α) (oracles : Oracles Name) (sizes : ProverSizes) : Prop :=
  (attempts false).1.length = 2 ∧ (attempts false).2.Regular (oracles.map fun oracle => (oracle.1, oracle.2.1)) 0 ∧
  ∀ tosses, let play := (attempts false).2.play tosses oracles [] []
    play.moves.length ≤ sizes.moves ∧ states play.moves false ≤ sizes.states ∧ play.sent.length ≤ sizes.oracles

variable {T : ServiceTypes} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}

/-- The draws make no query, all modes have the same commitments and committers, and the proofs are regular and small. -/
structure Honest.Small (honest : Honest protocol Secrets Tape Report) (admits : T.Mode → List ClientRequest → Prop) (sizes : ProverSizes) : Prop where
  draws : honest.sample.QueryBound 0 ∧ ∀ mode, (honest.seededTape mode).QueryBound 0
  oneRelease : ∀ mode secrets randomness,
    let both mode : Σ protocol : Protocol T.Weights Safeguard Verdict, protocol.Committers :=
      ⟨(protocol mode).commitments, (honest.committers mode secrets randomness).model, (honest.committers mode secrets randomness).safeguard⟩
    both mode = both honest.first
  slots : ∀ mode, 0 < (protocol mode).slots ∧ (protocol mode).slots ≤ sizes.slots
  offline : ∀ secrets string coins, honest.Starts secrets string → ∀ randomness ∈ (lawOf honest.sample).support,
    (honest.release honest.first secrets randomness).asExperimentStep.QueryBound sizes.start ∧
    ∀ held ∈ honest.held honest.first secrets string coins randomness,
      held.attempts.Small [held.anchor, held.sealed] sizes ∧ Salted held.anchor ∧ Salted held.sealed ∧ 0 < held.copies ∧
      held.copies = (protocol honest.first).model.copies ∧ ∀ copy, 1 ≤ copy → copy ≤ held.copies → Salted (held.copy copy)
  online : ∀ before, honest.Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape _)).support,
    let attempts := honest.attempts before tape
    attempts.Small (honest.copies before tape) sizes ∧
      ∀ statement trees, (attempts.write (retry := false) (protocol before.batch.mode).label statement trees).asExperimentStep.QueryBound sizes.batch

/-- The premise of the compiler's theorem on zero knowledge beside Honest.Hides. Each salt of a commitment is uniform and independent of all else
that the committers hold and of the provers of batches; each salt of a batch, of all else in its prover. -/
structure Honest.Form (honest : Honest protocol Secrets Tape Report) (admits : T.Mode → List ClientRequest → Prop) (sizes : ProverSizes) : Prop
    extends honest.Small admits sizes where
  saltsOffline : ∀ secrets string coins i replace, Held.Resalts replace →
    FreshIn (lawOf honest.sample) (fun randomness =>
      ((honest.held honest.first secrets string coins randomness).map Held.trim, (honest.strategy · secrets randomness)))
      32 fun salt both => (both.1.modify i (replace salt), both.2)
  saltsOnline : ∀ mode secrets randomness requests length replace, Protocol.Prover.Resalts length replace →
    FreshIn (lawOf (honest.seededTape mode)) (fun tape => (honest.strategy mode secrets randomness tape requests, honest.slot tape))
      length fun salt both => (replace salt both.1, both.2)

end FlashProve.Compiler
