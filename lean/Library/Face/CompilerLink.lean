-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerLink.lean: an option of the compiler. A link is a later weights file under the same commitment: a short proof that ties fresh copies to the anchor and shows nothing else of it. So a call with a
link checks the file that came with the commitment too.
-/
import Face.CompilerSkip

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

variable {Name Secret Weights Safeguard Verdict : Type}

/-- The verifier of a link's proof, with the label of its first state. It reads the options, the anchor and the seal as a one-time proof does, and ends in the index. -/
structure LinkProof (Name : Type) where
  label : String
  rounds : List Bytes → Bytes → Rounds Name Bytes

/-- The committed secret with the link's proof in the place of the one-time proof, if so asked. -/
def Committed.via (part : Committed Name Secret) (link : LinkProof Name) (asked : Bool := true) : Committed Name Secret :=
  { part with label := if asked then link.label else part.label, rounds := if asked then link.rounds else part.rounds }

/-- The files of one commitment. The file of the setup begins with the byte 0. With no link it goes on as it came. A link begins with the byte 1; both files are checked alone, each proof left out where a
digest is kept, and the link goes on, left out at its own digest. -/
def Committed.resolve [DecidableEq Name] (part : Committed Name Secret) (link : LinkProof Name) (string : List Bytes) (commitment : Commitment)
    (setupFile : Bytes) (kept : Option Digest) (linkFile : Option Bytes) (keptLink : Option Digest) : Check (Bytes × Option Digest) := do
  guard (setupFile.head? = some 0)
  match linkFile with
  | none => pure (setupFile, kept)
  | some file =>
    guard (file.head? = some 1)
    let _ ← part.first string commitment setupFile kept
    let _ ← (part.via link).first string commitment file keptLink
    pure (file, some (← part.keep commitment file))

/-- The links of a proof: for the model and for the safeguard, each if there is one. -/
abbrev LinkFiles : Type := Option Bytes × Option Bytes

variable (protocol : Protocol Weights Safeguard Verdict)

/-- The links' proofs of a protocol. The second is read only if the protocol has a safeguard. -/
structure Protocol.Links where
  (model safeguard : LinkProof protocol.Name)

/-- The protocol with the links' proofs in the places of the one-time proofs, each where asked. -/
abbrev Protocol.via (links : protocol.Links) (asked : Bool × Bool) : Protocol Weights Safeguard Verdict :=
  { protocol with model := protocol.model.via links.model asked.1, safeguard := protocol.safeguard.map (·.via links.safeguard asked.2) }

/-- **The files as the check of the batch takes them**, with the digests at which it leaves out one-time proofs. -/
def Protocol.resolve (links : protocol.Links) (commitments : Commitment × Commitment) (files : ProofFiles) (linkFiles : LinkFiles)
    (kept keptLinks : KeptDigests := (none, none)) : Check (ProofFiles × KeptDigests) := do
  let string ← drawString protocol.randomString
  let model ← protocol.model.resolve links.model string commitments.1 files.weights kept.1 linkFiles.1 keptLinks.1
  let safeguard ← (match protocol.safeguard with
    | some part => part.resolve links.safeguard string commitments.2 files.safeguardWeights kept.2 linkFiles.2 keptLinks.2
    | none => pure (files.safeguardWeights, none))
  pure ({ files with weights := model.1, safeguardWeights := safeguard.1 }, model.2, safeguard.2)

/-- The client's check with links. -/
def Protocol.checkLinked (links : protocol.Links) (textOnly : Bool) (commitment : Commitment) (prompt output : List Token) (files : ProofFiles)
    (linkFiles : LinkFiles) (kept keptLinks : KeptDigests := (none, none)) : Check Unit := do
  let (files, kept) ← protocol.resolve links (commitment, files.safeguardCommitment) files linkFiles kept keptLinks
  protocol.checkClient textOnly commitment prompt output files kept

/-- The bit check with links. -/
def Protocol.bitCheckLinked (links : protocol.Links) (commitments : Commitment × Commitment) (files : ProofFiles) (linkFiles : LinkFiles) (evidence : List Bytes)
    (kept keptLinks : KeptDigests := (none, none)) : Check (List (ℕ × Verdict)) := do
  let (files, kept) ← protocol.resolve links commitments files linkFiles kept keptLinks
  protocol.bitCheck commitments files evidence kept

end FlashProve.Compiler
