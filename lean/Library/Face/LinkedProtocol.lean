-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/LinkedProtocol.lean: a protocol with links, its compiled argument system and bit check, and the prover's part of the compiler for links.
Limit: a link is made from the anchor, never from a copy.
-/
import Face.CompilerLink
import Face.CompilerComplete

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference
variable {Name Secret Weights Safeguard Verdict : Type}

/-! ## 1. The verifiers -/

/-- A protocol with the verifiers of its links. -/
structure LinkedProtocol (Weights Safeguard Verdict : Type) extends Protocol Weights Safeguard Verdict where
  links : toProtocol.Links

variable (protocol : LinkedProtocol Weights Safeguard Verdict)

/-- The client's check of a proof that may bring links, with nothing left out. -/
def LinkedProtocol.check (textOnly : Bool) (commitment : Commitment) (prompt output : List Token) (proof : protocol.Proof × LinkFiles) : Check Unit :=
  protocol.checkLinked protocol.links textOnly commitment prompt output (protocol.files proof.1) proof.2 (none, none) (none, none)

/-- The argument system of a protocol with links. -/
def compileLinked (nextToken : Weights → List Token → Option Token) (sample : RandomizedOracleAlgorithm protocol.model.Randomness)
    (prove : Weights → protocol.model.Randomness → List Token → List Token → RandomizedOracleAlgorithm (protocol.Proof × LinkFiles)) : ArgumentSystem :=
  { compile { protocol.toProtocol with Proof := protocol.Proof × LinkFiles, files := (protocol.files ·.1) } nextToken sample prove with
    verify commitment prompt output proof := do pure (← (protocol.check false commitment prompt output proof).run).isSome }

/-- The bit check of a protocol with links. The links are among the files that a batch shares. -/
def compileBitCheckLinked (textOnly : Bool) : BitCheck where
  ClientFiles := protocol.Proof × LinkFiles
  Shared := ProofFiles × LinkFiles
  Evidence := List Bytes
  Reading := Verdict
  shared proof := ((compileBitCheck protocol.toProtocol textOnly).shared proof.1, proof.2)
  slot proof := (compileBitCheck protocol.toProtocol textOnly).slot proof.1
  check commitments prompt output proof := do
    let accepted ← (protocol.check textOnly commitments.1 prompt output proof).run
    pure (accepted.isSome ∧ (protocol.files proof.1).safeguardCommitment = commitments.2)
  read commitments shared evidence := do
    let verdicts ← (protocol.bitCheckLinked protocol.links commitments shared.1 shared.2 evidence (none, none) (none, none)).run
    pure fun slot => verdicts.bind (·.lookup slot)

/-! ## 2. The prover -/

/-- Fresh copies and the prover of the link for them, with the arguments of Committed.Prover's. -/
structure LinkProver (Name : Type) where
  copy : List Bytes → ℕ → Leaves
  attempts : List Bytes → Bytes → Bytes → Attempts Name (Bytes × (ℕ → Bytes))

/-- The honest side after a link, if there is one. The secret and the randomness stay, so anchor and seal stay. -/
def Committed.Prover.via {part : Committed Name Secret} (prover : part.Prover) (link : LinkProof Name) (later : Option (LinkProver Name)) :
    (part.via link later.isSome).Prover :=
  ⟨prover.secret, prover.randomness, later.elim prover.copy (·.copy), later.elim prover.attempts (·.attempts)⟩

/-- The same for a commitment that may be absent. -/
def proverVia (link : LinkProof Name) (later : Option (LinkProver Name)) : (optional : Option (Committed Name Secret)) →
    (∀ part, optional = some part → part.Prover) → ∀ part, optional.map (·.via link later.isSome) = some part → part.Prover
  | some first, prover, _, rfl => (prover first rfl).via link later

/-- For the model and for the safeguard, the prover of the current link, if there is one. -/
abbrev LinkProvers (Name : Type) : Type := Option (LinkProver Name) × Option (LinkProver Name)

variable (committers : protocol.Committers) (later : LinkProvers protocol.Name) (prover : protocol.Prover)

/-- The protocol, the committers and the prover of a batch after the links. -/
abbrev LinkedProtocol.after : Protocol Weights Safeguard Verdict := protocol.via protocol.links (later.1.isSome, later.2.isSome)

def LinkedProtocol.committersAfter : (protocol.after later).Committers :=
  ⟨committers.model.via protocol.links.model later.1, proverVia protocol.links.safeguard later.2 protocol.safeguard committers.safeguard⟩

def LinkedProtocol.proverAfter : (protocol.after later).Prover := ⟨prover.copy, prover.free, prover.seat, prover.attempts⟩

/-- **The compiled prover with links.** The batch queries a copy of the current link; the weights files of the setup go with it. -/
def LinkedProtocol.proveAfter (name : ℕ → Bytes) : DeterministicOracleAlgorithm (ℕ → (ProofFiles × LinkFiles) × Bytes) := do
  let (model, safeguard) ← protocol.release committers
  let files ← (protocol.after later).prove (protocol.committersAfter committers later) (protocol.proverAfter later prover) name
  pure fun slot =>
    let (own, evidence) := files slot
    (({ own with weights := model.weightsFile, safeguardWeights := safeguard.weightsFile },
      later.1.map fun _ => own.weights, later.2.map fun _ => own.safeguardWeights), evidence)

/-- The first option byte of every attempt: 0 at a setup, 1 at a link. -/
def Marked (attempts : List Bytes → Bytes → Bytes → Attempts Name (Bytes × (ℕ → Bytes))) (mark : UInt8) : Prop :=
  ∀ string root point second, (attempts string root point second).1.head? = some mark

end FlashProve.Compiler
