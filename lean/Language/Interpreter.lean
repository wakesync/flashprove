-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Interpreter.lean: the meaning of an architecture. A number format gives a rule for each construct; the order in which the
rules are applied is the same for all formats.
-/
import Language.Architecture

set_option autoImplicit false

namespace StatementLanguage

/-- A function on indices whose first values are stored. -/
structure Table (α : Type) where
  stored : Array α
  function : Nat → α

def Table.of {α : Type} (n : Nat) (f : Nat → α) : Table α := ⟨Array.ofFn (n := n) fun i => f i, f⟩
def Table.get {α : Type} (table : Table α) (i : Nat) : α := if h : i < table.stored.size then table.stored[i] else table.function i
@[simp] theorem Table.get_of {α : Type} (n : Nat) (f : Nat → α) : (Table.of n f).get = f := by
  funext i; simp [Table.get, Table.of]

/-- A block of a layer. -/
structure Site where
  (layer block : Nat)
  deriving DecidableEq, Repr

/-- The row that a probe reads: the normalized input of the first block of a layer (counted from 0), or the normalized row after the
last layer. -/
inductive Tap | layer (number : Nat) | output
  deriving DecidableEq, Repr, Inhabited

/-- **A number format.** `Numbers` are the weights and other numbers of a model. -/
structure NumberFormat where
  (Numbers Stream Input Branch Probe Score : Type)
  /-- The architectures for which the rules are meant. -/
  supports : Architecture → Bool
  embed : Architecture → Numbers → (token position : Nat) → Stream
  /-- The normalization that opens a block. -/
  enter : Architecture → Numbers → Site → Block → Stream → Input
  /-- Part number k of a block at a position, from the inputs of this block and of the earlier ones at all positions. The first
  argument after the part is the number of positions worth storing; no value depends on it. -/
  part : Architecture → Numbers → Site → (k : Nat) → Part → (length : Nat) → (earlier : Site → Option (Table Input)) → Table Input →
    Table Branch
  /-- The sum of the parts, its normalization and the residual connection. -/
  leave : Architecture → Numbers → Site → Block → Input → List Branch → Stream
  /-- Whether the block records a saturation at a position: one that counts always, and one that counts in the last layer only
  where the logits are used. -/
  raises : Architecture → Numbers → Site → Block → (position : Nat) → Input → List Branch → Bool × Bool
  /-- The final normalization, and whether it records a saturation. -/
  finish : Architecture → Numbers → Stream → Input × Bool
  logit : Architecture → Numbers → Input → (token : Nat) → Score
  probe : Architecture → Input → Probe → Score
  marked : Numbers → (token : Nat) → Bool

/-- What safeguards and decoding rules read of a model. -/
structure Meaning (Probe Score : Type) where
  (vocabulary context layers : Nat)
  answerable : Nat → Bool
  logit : (tokens : List Nat) → (position token : Nat) → Score
  probe : (tokens : List Nat) → Tap → (position : Nat) → Probe → Option Score
  flagged : (tokens : List Nat) → (position : Nat) → (logitsUsed : Bool) → Bool

namespace NumberFormat
variable (format : NumberFormat) (architecture : Architecture) (numbers : format.Numbers) (length : Nat)

/-- The stream at all positions, the inputs of the blocks so far, and the two kinds of flags. -/
structure State where
  stream : Table format.Stream
  inputs : Site → Option (Table format.Input)
  (always ifUsed : Table Bool)

def runBlock (site : Site) (block : Block) (state : format.State) : format.State :=
  let input := Table.of length fun i => format.enter architecture numbers site block (state.stream.get i)
  let branches := block.parts.zipIdx.map fun (part, k) => format.part architecture numbers site k part length state.inputs input
  let at' (i : Nat) := branches.map (·.get i)
  let raised := Table.of length fun i => format.raises architecture numbers site block i (input.get i) (at' i)
  let isLast := architecture.layers.length ≤ site.layer + 1
  { stream := .of length fun i => format.leave architecture numbers site block (input.get i) (at' i)
    inputs := fun other => if other = site then some input else state.inputs other
    always := .of length fun i => state.always.get i || (raised.get i).1 || (!isLast && (raised.get i).2)
    ifUsed := .of length fun i => state.ifUsed.get i || (isLast && (raised.get i).2) }

def runLayer (l : Nat) (layer : Layer) (state : format.State) : format.State :=
  layer.zipIdx.foldl (fun state (block, b) => format.runBlock architecture numbers length ⟨l, b⟩ block state) state

/-- The state before layer l. A position past the end of the text reads token 0. -/
def stateBefore (tokens : List Nat) : Nat → format.State
  | 0 => ⟨.of length fun i => format.embed architecture numbers (tokens.getD i 0) i, fun _ => none, .of 0 fun _ => false,
      .of 0 fun _ => false⟩
  | l + 1 => format.runLayer architecture numbers length l (architecture.layers.getD l []) (stateBefore tokens l)

def lastState (tokens : List Nat) : format.State := format.stateBefore architecture numbers tokens.length tokens architecture.layers.length

/-- **The meaning** of an architecture at its numbers. -/
def meaning : Meaning format.Probe format.Score where
  vocabulary := architecture.vocabulary
  context := architecture.context
  layers := architecture.layers.length
  answerable token := token < architecture.vocabulary &&
    match architecture.answerable with | .all => true | .below count => token < count | .marked => format.marked numbers token
  logit tokens i :=
    format.logit architecture numbers (format.finish architecture numbers ((format.lastState architecture numbers tokens).stream.get i)).1
  probe tokens tap i probe :=
    let state := format.lastState architecture numbers tokens
    match tap with
    | .layer l => (state.inputs ⟨l, 0⟩).map fun input => format.probe architecture (input.get i) probe
    | .output => some (format.probe architecture (format.finish architecture numbers (state.stream.get i)).1 probe)
  flagged tokens i logitsUsed :=
    let state := format.lastState architecture numbers tokens
    state.always.get i || logitsUsed && (state.ifUsed.get i || (format.finish architecture numbers (state.stream.get i)).2)

end NumberFormat
end StatementLanguage
