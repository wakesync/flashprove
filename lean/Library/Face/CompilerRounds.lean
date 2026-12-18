-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerRounds.lean: the second part of the compiler. The verifier of a public-coin interactive oracle proof, which has no
access to the hash function, and its Fiat-Shamir form over Merkle trees.
-/
import Face.CompilerTrees

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

/-- The name of 32 random bytes within one draw. -/
inductive Cell
  | coin (index : ℕ)
  | place (index : ℕ)
  | bits (stream index : ℕ)

/-- The verifier of an interactive oracle proof. It receives messages and oracles, tosses public coins, and queries oracles. It
sees no state of the transcript, and a root only as content of a leaf. After a marked query the compiled verifier hashes the state once more. -/
inductive Rounds (Name α : Type) : Type
  | accept (result : α)
  | reject
  | message (length : ℕ) (next : Bytes → Rounds Name α)
  | oracle (name : Name) (shape : TreeShape) (next : Rounds Name α)
  | coins (count : ℕ) (next : List Bytes → Rounds Name α)
  | draw (cells : List Cell) (next : List Bytes → Rounds Name α)
  | query (names : List Name) (places : List ℕ) (marked : Bool) (next : List (List Bytes) → Rounds Name α)
  /-- A proof of work of so many bits before the next toss. -/
  | work (bits : ℕ) (next : Rounds Name α)

/-- The running hash, the number of coins taken from it, and the messages that it does not hold yet. -/
structure Transcript where
  state : Bytes
  counter : ℕ := 0
  pending : Bytes := []

def chain (state : Bytes) (label : String) (data : Bytes) : DeterministicOracleAlgorithm Transcript := do
  let label := label.toList.map fun letter => letter.toNat.toUInt8
  pure { state := ← hash (tagged 2 (state ++ littleEndian 4 label.length ++ label ++ data)) }

def Transcript.flush (transcript : Transcript) : DeterministicOracleAlgorithm Transcript :=
  if transcript.pending = [] then pure transcript else chain transcript.state "m" transcript.pending

def Transcript.absorb (transcript : Transcript) (label : String) (data : Bytes) : DeterministicOracleAlgorithm Transcript := do
  chain (← transcript.flush).state label data

def Cell.value (state : Bytes) : Cell → DeterministicOracleAlgorithm Bytes
  | .coin index => hash (tagged 3 (state ++ littleEndian 8 index))
  | .place index => hash (tagged 8 (state ++ littleEndian 8 index))
  | .bits stream index => hash (tagged 12 (state ++ littleEndian 4 stream ++ littleEndian 8 index))

/-- The rounds against a file. Every coin is a hash of the state, after the state has absorbed all messages and roots so far. The
bytes of an opening are not absorbed: the roots and the places fix them. A proof of work of b bits is a number below 2 ^ (b + 9)
whose hash with the state begins with b zero bits; the number enters the state. -/
def Rounds.run {Name α : Type} [DecidableEq Name] :
    Rounds Name α → Transcript → List (Name × TreeShape × Bytes) → Reading α
  | .accept result, _, _ => pure result
  | .reject, _, _ => failure
  | .message length next, transcript, roots => do
    let message ← read length
    (next message).run { transcript with pending := transcript.pending ++ message } roots
  | .oracle name shape next, transcript, roots => do
    let root ← read 32
    next.run (← transcript.absorb "root" root) ((name, shape, root) :: roots)
  | .coins count next, transcript, roots => do
    let transcript ← transcript.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (transcript.counter + i)).value transcript.state
    (next coins).run { transcript with counter := transcript.counter + count } roots
  | .draw cells next, transcript, roots => do
    let transcript ← transcript.flush
    let values ← cells.mapM fun cell => cell.value transcript.state
    (next values).run (← transcript.absorb "drawn" []) roots
  | .query names places marked next, transcript, roots => do
    let answers ← names.mapM fun name =>
      match roots.lookup name with
      | some (shape, root) => shape.opening root places
      | none => failure
    (next answers).run (← (if marked then transcript.absorb "open" [] else transcript.flush)) roots
  | .work bits next, transcript, roots => do
    let transcript ← transcript.flush
    let nonce ← read 8
    let test ← hash (tagged 44 (transcript.state ++ nonce))
    guard (number nonce < 2 ^ (bits + 9) ∧ number test % 2 ^ bits = 0)
    next.run (← transcript.absorb "c" nonce) roots

/-- The rounds from the start: the first state is the hash of a label and the statement, which holds or fixes the given roots. -/
def Rounds.start {Name α : Type} [DecidableEq Name] (rounds : Rounds Name α) (label : String) (statement : Bytes)
    (roots : List (Name × TreeShape × Bytes)) : Reading α := do
  rounds.run (← chain (littleEndian 32 0) label statement) roots

end FlashProve.Compiler
