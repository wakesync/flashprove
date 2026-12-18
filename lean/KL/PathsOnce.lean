-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsOnce.lean: the check of one-time files under keys that hold the roots of public words. -/
import KL.PathsBatch
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference HashCore.Game Counted
variable {N A W S V : Type}
/-- Committed.first with nothing kept, and further roots. -/
def firstWith [DecidableEq N] (part : Committed N A) (more : List (N × TreeShape × Bytes)) (string : List Bytes) (c : Commitment) (file : Bytes) : Check (Bytes × Bytes × Bytes) :=
  Reading.whole file do
    let options ← read 2
    let sealRoot ← read 32
    let copiesRoot ← read 32
    let index ← read part.indexLength
    guard (options.all (·.toNat ≤ 1) ∧ (← part.commitment sealRoot) = c)
    let statement := part.configuration ++ (← part.fileHashes) ++ options ++ sealRoot ++ copiesRoot
    (do let anchorRoot ← part.unseal sealRoot
        guard ((← (part.rounds string options).start part.label statement ([(part.anchor.1, part.anchor.2, anchorRoot), (part.sealName, part.sealShape, sealRoot)] ++ more)) = index))
    pure (options ++ sealRoot ++ copiesRoot ++ index, copiesRoot, index)
theorem firstWith_nil [DecidableEq N] (part : Committed N A) (string c file) : firstWith part [] string c file = part.first string c file none := rfl
/-- **What a verifier holds in the place of a one-time program's index**: name, tree and root, the first bytes with the tag, the rounds that query it, and the link's rounds at this tag. -/
structure Once (N : Type) where
  name : N
  shape : TreeShape
  (root configuration : Bytes)
  (rounds link : List Bytes → Bytes → Rounds N Bytes)
namespace Once
variable (K : Once N) (part : Committed N A)
/-- The commitment with the tagged first bytes, and with the key's rounds. -/
abbrev tagged : Committed N A := { part with configuration := K.configuration }
abbrev keyed : Committed N A := { part with configuration := K.configuration, rounds := K.rounds }
abbrev linked (link : LinkProof N) : Committed N A := (K.keyed part).via ⟨link.label, K.link⟩
variable [DecidableEq N]
/-- **The check of a one-time file under the key.** -/
def first (string : List Bytes) (c : Commitment) (file : Bytes) : Check (Bytes × Bytes × Bytes) := firstWith (K.keyed part) [(K.name, K.shape, K.root)] string c file
/-- Committed.resolve under the key. Each file is checked alone, and the last goes on, left out at its digest. -/
def under (link : LinkProof N) (string : List Bytes) (c : Commitment) (setup : Bytes) (linkFile : Option Bytes) : Check (Bytes × Option Digest) := do
  guard (setup.head? = some 0)
  let _ ← K.first part string c setup
  match linkFile with
  | none => pure (setup, some (← part.keep c setup))
  | some file =>
    guard (file.head? = some 1)
    let _ ← (K.linked part link).first string c file none
    pure (file, some (← part.keep c file))
def resolve (link : LinkProof N) (K : Option (Once N)) (string : List Bytes) (c : Commitment) (setup : Bytes) (linkFile : Option Bytes) : Check (Bytes × Option Digest) :=
  match K with
  | none => part.resolve link string c setup none linkFile none
  | some K => K.under part link string c setup linkFile
end Once
/-- **Protocol.resolve under keys** for the one-time files of model and safeguard. -/
def resolve (P : Protocol W S V) (links : P.Links) (K : Option (Once P.Name) × Option (Once P.Name)) (cs : Commitment × Commitment) (files : ProofFiles) (linkFiles : LinkFiles) : Check (ProofFiles × KeptDigests) := do
  let string ← drawString P.randomString
  let model ← Once.resolve P.model links.model K.1 string cs.1 files.weights linkFiles.1
  let safeguard ← (match P.safeguard with
    | some part => Once.resolve part links.safeguard K.2 string cs.2 files.safeguardWeights linkFiles.2
    | none => pure (files.safeguardWeights, none))
  pure ({ files with weights := model.1, safeguardWeights := safeguard.1 }, model.2, safeguard.2)
end KL.Paths
