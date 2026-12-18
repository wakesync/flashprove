-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NamedSpec.lean: the name of a batch, and soundness of verdicts where client and bit check compare names alone. Definitions. After Face/CompilerRounds, Compiler and AdaptiveVerdicts of the library. -/
import Face.ChargedOnceVerdicts
noncomputable section
namespace KL.ByName
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal

/-! ## The name -/

/-- Rounds.run, which also gives the last transcript. -/
def ending {N α : Type} [DecidableEq N] : Rounds N α → Transcript → List (N × TreeShape × Bytes) → Reading (α × Transcript)
  | .accept result, transcript, _ => pure (result, transcript)
  | .reject, _, _ => failure
  | .message length next, transcript, roots => do
    let message ← read length
    ending (next message) { transcript with pending := transcript.pending ++ message } roots
  | .oracle name shape next, transcript, roots => do
    let root ← read 32
    ending next (← transcript.absorb "root" root) ((name, shape, root) :: roots)
  | .coins count next, transcript, roots => do
    let transcript ← transcript.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (transcript.counter + i)).value transcript.state
    ending (next coins) { transcript with counter := transcript.counter + count } roots
  | .draw cells next, transcript, roots => do
    let transcript ← transcript.flush
    let values ← cells.mapM fun cell => cell.value transcript.state
    ending (next values) (← transcript.absorb "drawn" []) roots
  | .query names places marked next, transcript, roots => do
    let answers ← names.mapM fun name =>
      match roots.lookup name with
      | some (shape, root) => shape.opening root places
      | none => failure
    ending (next answers) (← (if marked then transcript.absorb "open" [] else transcript.flush)) roots
  | .work bits next, transcript, roots => do
    let transcript ← transcript.flush
    let nonce ← read 8
    let test ← hash (tagged 44 (transcript.state ++ nonce))
    guard (number nonce < 2 ^ (bits + 9) ∧ number test % 2 ^ bits = 0)
    ending next (← transcript.absorb "c" nonce) roots
variable {W G V : Type}
/-- Protocol.checkBatch, which also gives the last transcript. -/
def endedBatch (protocol : Protocol W G V) (commitments : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) : Check ((Bytes × protocol.Outcome) × Transcript) := do
  let string ← drawString protocol.randomString
  let model ← protocol.model.check string commitments.1 files.weights files.names kept.1
  let safeguard ← (match protocol.safeguard with
    | some part => part.check string commitments.2 files.safeguardWeights files.safeguardNames kept.2
    | none => pure { statement := List.replicate 96 0, roots := [], data := ([], []) })
  Reading.whole files.batch do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32
    let statement := protocol.configuration ++ (← protocol.model.fileHashes) ++ model.statement ++ options ++ slotsRoot ++ free ++ safeguard.statement
    let last ← ending (protocol.rounds string options model.data safeguard.data) (← chain (littleEndian 32 0) protocol.label statement) (model.roots ++ safeguard.roots)
    pure ((slotsRoot, last.1), last.2)
variable (protocol : LinkedProtocol W G V) (commitments : Commitment × Commitment) (shared : ProofFiles × LinkFiles)
/-- The whole check of a batch, with one-time proofs and links. -/
def ended : Check ((Bytes × protocol.Outcome) × Transcript) := do
  let resolved ← protocol.resolve protocol.links commitments shared.1 shared.2 (none, none) (none, none)
  endedBatch protocol.toProtocol commitments resolved.1 resolved.2
/-- The line in the bit check's list: the name or, with further bytes (a judge's batches and pairs), a hash of both under another word. -/
def listed : Option Bytes → Bytes → DeterministicOracleAlgorithm (Option (Bool × Bytes))
  | none, _ => pure none
  | some name, [] => pure (some (false, name))
  | some name, further => do pure (some (true, ← hash (tagged 27 (name ++ further))))

/-! ## The games -/

/-- The safeguard's commitment that a client's files bring, and the name of a batch's files. -/
structure Naming {Announced : Type} (bitCheck : BitCheck Announced) where
  brought : bitCheck.ClientFiles → Announced
  name : Commitment × Announced → bitCheck.Shared → DeterministicOracleAlgorithm (Option Bytes)
variable {Announced : Type} {bitCheck : BitCheck Announced} (naming : Naming bitCheck) (extractor : Commitment → QueryLog → Option W) (extractor' : Announced → QueryLog → Option G)
  (IsRight : W → G → List Token → List Token → bitCheck.Reading → Prop)
def Naming.line (commitments : Commitment × Announced) (shared : bitCheck.Shared) (further : Bytes) : DeterministicOracleAlgorithm (Option (Bool × Bytes)) := do
  listed (← naming.name commitments shared) further
/-- What the provider hands over for a client's check or a bit check. -/
inductive Handed (bitCheck : BitCheck Announced)
  | client (prompt output : List Token) (files : bitCheck.ClientFiles) (further : Bytes)
  | bitsRead (shared : bitCheck.Shared) (evidence : bitCheck.Evidence) (further : Bytes)
abbrev Seen (bitCheck : BitCheck Announced) : Type := Option (Bool × Bytes) × List (List Token × Bool) × (ℕ → Option bitCheck.Reading)
/-- The line, and a client's decision at each variant or the bit check's readings. -/
def Naming.answer (variants : List Token → List (List Token)) (commitments : Commitment × Announced) : Handed bitCheck → DeterministicOracleAlgorithm (Seen bitCheck)
  | .client prompt output files further => do
    let own := (commitments.1, naming.brought files)
    pure (← naming.line own (bitCheck.shared files) further, ← checkEach (bitCheck.check own · output files) (variants prompt), fun _ => none)
  | .bitsRead shared evidence further => do pure (← naming.line commitments shared further, [], ← bitCheck.read commitments shared evidence)
/-- Some client accepts and has the line of some bit check, whose further bytes differ or whose reading at the client's slot is wrong. -/
def Fooled (found : Option W) (found' : Option G) (checked : List (Handed bitCheck × Seen bitCheck)) : Prop :=
  ∃ prompt output files further shared evidence further' seen seen' variant, (.client prompt output files further, seen) ∈ checked ∧ (.bitsRead shared evidence further', seen') ∈ checked ∧
    (variant, true) ∈ seen.2.1 ∧ seen.1.isSome ∧ seen.1 = seen'.1 ∧
    (further ≠ further' ∨ ∃ r ∈ seen'.2.2 (bitCheck.slot files), ¬ ∃ weights ∈ found, ∃ safeguard ∈ found', IsRight weights safeguard variant output r)
def Naming.underRule (rule : HashRule) : Naming (bitCheck.underRule rule) := ⟨naming.brought, fun commitments shared => (naming.name commitments shared).underRule rule⟩
end KL.ByName
