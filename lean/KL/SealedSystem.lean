-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealedSystem.lean: the definitions under statements 4 and 5 for files that are sealed under the hash function of the game. After KL/FinalSystem. -/
import KL.FinalAnyMet
import KL.SealedSpun
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
/-- The bytes that hold digests: the two frames, the first bytes of the three proofs, and what the batch's program names. -/
structure Seal where
  (frame safeguardFrame oneTime safeguardOneTime batch states indexFrame : Bytes)
  /-- The frames of the one-time programs' indexes, unless they stay. -/
  onceFrames : Option (Bytes × Bytes) := none
def Picked.seal (picked : Picked) : Seal := { picked with }
namespace PublicFiles
/-- The files with these bytes, as in Picked.files. -/
def sealed (files : PublicFiles) (bytes : Seal) : PublicFiles := let T := files.schedules
  { files with schedules := { T with
      model := { T.model with frame := bytes.frame, bound := bytes.oneTime, indexFrame := bytes.onceFrames.elim T.model.indexFrame (·.1) }, guard := { T.guard with frame := bytes.safeguardFrame, bound := bytes.safeguardOneTime, indexFrame := bytes.onceFrames.elim T.guard.indexFrame (·.2) }, describe := bytes.batch
      states := bytes.states, indexFrame := bytes.indexFrame } }
/-- The same places. -/
def Places.sealed : {files : PublicFiles} → files.Places → (bytes : Seal) → (files.sealed bytes).Places
  | ⟨_, _, true⟩, places, _ | ⟨_, _, false⟩, places, _ => places
variable (files : PublicFiles) (bytes : Seal)
def names : Names files.Places := ⟨bytes.oneTime, bytes.safeguardOneTime, bytes.frame, bytes.safeguardFrame, fun places => (files.sealed bytes).kernel.describe (places.sealed bytes)⟩
/-- The proof system of the sealed files (sealedKernel_eq), over the places of the files. -/
abbrev sealedKernel : Spun p128 := files.kernel.named (files.names bytes)
theorem sealedKernel_eq : files.sealedKernel bytes = (files.sealed bytes).kernel := by obtain ⟨_, _, _ | _⟩ := files <;> rfl
variable (safeguard : files.Safeguard) (weights : files.Weights) (hash : Hash) (commitments : Commitment × Commitment)
def Opens : Prop := (∃ randomness, commitments.1 = (files.commit weights randomness).evaluate hash) ∧ ∃ randomness, commitments.2 = (files.commitSafeguard safeguard randomness).evaluate hash
variable {files}
def readings (shared : files.Proof) (evidence : List Bytes) := (files.bitCheck.read commitments (files.bitCheck.shared shared) evidence).evaluate hash
/-- As Provider.Proved, at a score. -/
def Proved (score : Option ℕ) (member : ClientRequest) (proof : files.Proof) (BitChecked : files.Proof → List Bytes → Prop) : Prop :=
  ∃ scoreClass ∈ score, let prompt := scoreClass :: member.prompt
    (files.verify commitments.1 prompt member.output proof).evaluate hash = true ∧ (files.bitCheck.check commitments prompt member.output proof).evaluate hash = true ∧
    ∀ shared evidence, BitChecked shared evidence → files.bitCheck.shared proof = files.bitCheck.shared shared ∧
      ∃ reading ∈ readings hash commitments shared evidence (files.bitCheck.slot proof), files.IsReading weights safeguard prompt member.output reading
end PublicFiles
/-- The published bytes are the sealer's under this hash function, and the view has the property under them. -/
def UnderTheSeal {I : Interface} {X : Type} (sealer : RandomizedOracleAlgorithm X) (property : X → Hash → ServiceView I → Prop) (hash : Hash) (view : ServiceView (I.also X)) : Prop :=
  view.published.2 ∈ (sealer.run hash).support ∧ property view.published.2 hash view.without
end KL.Final
