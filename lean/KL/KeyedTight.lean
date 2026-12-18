-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedTight.lean: soundness with links at the error of one proof. One game covers the reply, the safeguard, the verdict and a link alone.
The game follows KL/KeyedSlotSound and KL/KeyedMember; the joint goal follows the proof for the form without links. -/
import KL.KeyedSound
import KL.KeyedMember
import KL.KeyedSlotSound
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference KL.Final
open CommitAndProve.Preprocessing (Soundness)
open scoped ENNReal Classical
namespace Proof.OneGame
open HashCore hiding Bytes
open HashCore.Game
variable {Mode W G : Type}
/-- All files of a request. -/
structure Asked (Mode : Type) where
  mode : Mode
  (prompt output : List Token)
  files : ProofFiles
  links : LinkFiles
  evidence : List Bytes
variable (M : Modes Mode W G ℕ) (part : Committed M.Name G)
variable (e : Commitment → QueryLog → Option W) (e' : Commitment → QueryLog → Option G) (Valid : Mode → W → List Token → List Token → Prop) (IsVerdict : Mode → W → G → List Token → List Token → ℕ → Prop)
def bad (c : Commitment × Commitment) (log : QueryLog) : (Bytes × Bytes) ⊕ Asked Mode → List (List Token × Bool) × List (Option (ℕ × ℕ)) → Prop
  | .inl _, r => ([], true) ∈ r.1 ∧ ¬((e c.1 log).isSome ∧ (e' c.2 log).isSome)
  | .inr x, r => ((x.prompt, true) ∈ r.1 ∧ x.files.safeguardCommitment = c.2) ∧ ¬∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, Valid x.mode w x.prompt x.output ∧
      ∀ v ∈ ((r.2.take x.evidence.length).mapM id : Option _).bind (·.lookup (number ((x.files.client.drop 1).take 4))), IsVerdict x.mode w g x.prompt x.output v
end Proof.OneGame
end KL.Keyed
