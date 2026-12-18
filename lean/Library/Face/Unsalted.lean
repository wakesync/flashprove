-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Unsalted.lean: the compiler can draw the salts. Of an honest side, whose own salts are not read, it makes one that takes every salt
from a table of uniform strings, drawn beside the randomness of the commitments and beside the tape of each batch.
Limits: Within asks one list of shapes on all paths, at lists of coins of any length, so proofs whose oracles' sizes depend on messages or coins are not
covered. Second attempts may have zero salts beyond the table.
-/
import Face.HidesForm

set_option autoImplicit false
noncomputable section

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α Secret Weights Safeguard Verdict : Type}

/-- Salts by group, tree and place. The groups of a commitment: anchor and seal, copies, first attempt, second attempt; the safeguard's four
follow the model's. The groups of a batch: the two long and the two short salts of each slot, first attempt, second attempt. -/
abbrev Salts : Type := ℕ × ℕ × ℕ → Bytes

/-- Zero bytes: so many in group 0, and 32 in the others. -/
def zeroSalts (first : ℕ) : Salts := fun index => littleEndian (if index.1 = 0 then first else 32) 0

/-- The program's result and a table of these lengths, uniform for so many trees and leaves. -/
def withSalts (program : RandomizedOracleAlgorithm α) (trees leaves first : ℕ) : RandomizedOracleAlgorithm (α × Salts) := do
  pure (← program, ← (List.range 8 ×ˢ List.range trees ×ˢ List.range leaves).foldrM (fun index table => do
    pure (Function.update table index (← drawBytes (if index.1 = 0 then first else 32)))) (zeroSalts first))

/-- The salts stand at all places; only those inside a salted tree are read. -/
def TreeShape.salted (_ : TreeShape) (leaves : Leaves) (salts : ℕ → Bytes) : Leaves := fun place => (salts place, (leaves place).2)

/-- The oracles take their salts in the order in which they are sent. -/
def Strategy.salted : Strategy Name α → (ℕ × ℕ → Bytes) → Strategy Name α
  | .done result, _ => .done result
  | .message bytes next, salts => .message bytes (next.salted salts)
  | .oracle name shape leaves next, salts => .oracle name shape (shape.salted leaves (salts ⟨0, ·⟩)) (next.salted fun index => salts (index.1 + 1, index.2))
  | .coins count next, salts => .coins count fun values => (next values).salted salts
  | .draw cells next, salts => .draw cells fun values => (next values).salted salts
  | .answer names places marked next, salts => .answer names places marked (next.salted salts)
  | .work bits next, salts => .work bits fun found => (next found).salted salts

def Attempts.salted (attempts : Attempts Name α) (salts : Salts) : Attempts Name α := fun second =>
  ((attempts second).1, (attempts second).2.salted (salts ⟨2 + second.toNat, ·⟩))

abbrev Committed.salted (part : Committed Name Secret) : Committed Name Secret :=
  { part with
    Randomness := part.Randomness × Salts
    leaf := fun string secret randomness => part.anchor.2.salted (part.leaf string secret randomness.1) (randomness.2 ⟨0, 0, ·⟩)
    answer := fun string secret randomness point => (randomness.2 (0, 1, 0), (part.answer string secret randomness.1 point).2) }

def Committed.Prover.salted {part : Committed Name Secret} (prover : part.Prover) (salts : Salts) : part.salted.Prover :=
  ⟨prover.secret, (prover.randomness, salts), fun string copy => part.copy.2.salted (prover.copy string copy) (salts ⟨1, copy, ·⟩),
    fun string root point => (prover.attempts string root point).salted salts⟩

def saltedIfAny (salts : Salts) : (old : Option (Committed Name Secret)) → (∀ part, old = some part → part.Prover) →
    ∀ part, old.map Committed.salted = some part → part.Prover
  | some old, provers, _, rfl => (provers old rfl).salted salts

/-- The same verifiers; the committers' randomness holds a table. -/
abbrev Protocol.salted (protocol : Protocol Weights Safeguard Verdict) : Protocol Weights Safeguard Verdict :=
  { protocol with model := protocol.model.salted, safeguard := protocol.safeguard.map Committed.salted }

def Protocol.Prover.salted {protocol : Protocol Weights Safeguard Verdict} (prover : protocol.Prover) (salts : Salts) : protocol.salted.Prover :=
  { prover with
    seat := fun slot => { prover.seat slot with
      salt := salts (0, slot, 0), replySalt := salts (0, slot, 1), verdictSalt := salts (1, slot, 0), nameSalt := salts (1, slot, 1) }
    attempts := fun string data data' => (prover.attempts string data data').salted salts }

def Protocol.Committers.salted {protocol : Protocol Weights Safeguard Verdict} (old : protocol.Committers) (salts : Salts) : protocol.salted.Committers :=
  ⟨old.model.salted salts, saltedIfAny (fun index => salts (4 + index.1, index.2)) _ old.safeguard⟩

variable {T : ServiceTypes} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}

/-- **The honest side with drawn salts.** -/
def Honest.ofUnsalted (honest : Honest protocol Secrets Tape Report) (trees leaves : ℕ) :
    Honest (T := { T with Randomness := T.Randomness × Salts }) (fun mode => (protocol mode).salted) Secrets (Tape · × Salts) Report :=
  { honest with
    committers := fun mode secrets randomness => (honest.committers mode secrets randomness.1).salted randomness.2
    strategy := fun mode secrets randomness tape requests => (honest.strategy mode secrets randomness.1 tape.1 requests).salted tape.2
    slot := fun tape => honest.slot tape.1
    seededTape := fun mode => withSalts (honest.seededTape mode) trees leaves 40
    sample := withSalts honest.sample trees leaves 32 }

/-- On every path, whatever the values, the oracles that are sent have the first shapes of the list. -/
def Strategy.Sends : Strategy Name α → List TreeShape → Prop
  | .done _, _ => True
  | .message _ next, shapes | .answer _ _ _ next, shapes => next.Sends shapes
  | .oracle _ shape _ next, shapes => shapes.head? = some shape ∧ next.Sends shapes.tail
  | .coins _ next, shapes | .draw _ next, shapes => ∀ values, (next values).Sends shapes
  | .work _ next, shapes => ∀ found, (next found).Sends shapes

def FitTable (shapes : List TreeShape) (trees leaves : ℕ) : Prop := shapes.length ≤ trees ∧ ∀ shape ∈ shapes, shape.rule.saltLength ≠ 0 → shape.leaves ≤ leaves

/-- The tables are large enough for anchors, copies, slots and first attempts, whose oracles have shapes that are fixed before the tosses. -/
structure Honest.Within (honest : Honest protocol Secrets Tape Report) (trees leaves : ℕ) : Prop where
  two : 2 ≤ trees ∧ 2 ≤ leaves
  offline : ∀ secrets string coins randomness, ∀ held ∈ honest.held honest.first secrets string coins randomness,
    held.anchor.2.1.leaves ≤ leaves ∧ (∀ copy, (held.copy copy).2.1.leaves ≤ leaves) ∧ held.copies < trees ∧
      ∃ shapes, FitTable shapes trees leaves ∧ (held.attempts false).2.Sends shapes
  online : ∀ mode secrets randomness tape requests, (protocol mode).slots ≤ trees ∧ ∃ shapes, FitTable shapes trees leaves ∧
    ∀ string data data', ((honest.strategy mode secrets randomness tape requests).attempts string data data' false).2.Sends shapes

end FlashProve.Compiler
