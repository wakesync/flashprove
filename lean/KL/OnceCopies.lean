-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceCopies.lean: one request in a proof on renewed copies, behind a first step that makes the indexes of the one-time programs. After KL/FinalKeyedCopies. -/
import KL.FinalKeyedSealedRooms
import KL.FinalKeyedCopies
import KL.FinalKeyedDrawn
import KL.OnceEnding
noncomputable section
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Whole.Alone
open scoped ENNReal Classical
variable {Mode Tag W S V M R : Type} {modes : Modes (Mode × Tag) W S V}
namespace Sealing
variable (X : Sealing modes) (N : Indexing Mode Tag) (z : Stamp Mode)
/-- **The prover's last step** on a copy, by what the start made: tag, packed seals, and the openings in the batch's file and in the first files. -/
def finishingOnce (known : (Commitment × ProofFiles × N.Made) × Bytes × Bytes) (mode : Mode) (files : ProofFiles × LinkFiles) : DeterministicOracleAlgorithm X.Proof := do
  let index := N.at known.1.2.2 mode
  let pasted ← X.paste index (known.1.1, known.1.2.1.safeguardCommitment) mode { files.1 with client := [] } files.2
  pure ((mode, index.tag), z.pack mode index.sealed, newly known.2 { files.1 with batch := pasted.batch }, files.2)
end Sealing
namespace Sealing
variable {Z : Type} {A B : Z → Type} {family : ∀ x, Modes (Mode × Tag) (A x) (B x) V} (X : ∀ x, Sealing (family x)) (N : Z → Indexing Mode Tag) (z : Z → Stamp Mode) (named : M ≃ Mode × Tag) (R : Type) (one : Z)
/-- The programs that the first step's result names, where it is shown. -/
abbrev stampedLinked := Recast.each (fun x => ((X x).stamped (N x) named R (z x)).withLinks (List ProofFiles)) one fun _ => rfl
end Sealing
end KL.Paths
