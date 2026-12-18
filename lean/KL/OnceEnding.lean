-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceEnding.lean: a prover's last step that adds the openings of the batch's index and of the one-time indexes, and packs the seals. -/
import KL.PathsOuterRecast
import KL.WholeRecast
noncomputable section
namespace KL.Paths.Sealing
open FlashProve FlashProve.Compiler VerifiableInference
variable {Mode Tag W S V M : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (N : Indexing Mode Tag) (z : Stamp Mode)
/-- **The prover's last step**: the tag, the packed seals, and the openings in the batch's file and in the one-time files. It reads public things alone. -/
def ending (known : Commitment × ProofFiles × N.Made) (mode : Mode) (files : ProofFiles × LinkFiles) : DeterministicOracleAlgorithm ((Tag × Bytes) × ProofFiles × LinkFiles) := do
  let index := N.at known.2.2 mode
  let pasted ← X.paste index (known.1, known.2.1.safeguardCommitment) mode { files.1 with client := [] } files.2
  let own ← z.paste (known.1, files.1.safeguardCommitment) (files.1.weights, files.1.safeguardWeights)
  pure ((index.tag, z.pack mode index.sealed), { files.1 with batch := pasted.batch, weights := own.1, safeguardWeights := own.2 }, files.2)
/-- A service that shows each batch so. -/
def endings (named : M ≃ Mode × Tag) (R : Type) : Recast (proofsOnly M (List ProofFiles) R) Mode (List ProofFiles) ((Tag × Bytes) × ProofFiles × LinkFiles) :=
  { X.recast N named R with file k m f := do pure (← X.ending N z k (named m).1 (besideSetup (k.2.1.weights, k.2.1.safeguardWeights) f.1), id), part _ := id }
end KL.Paths.Sealing
