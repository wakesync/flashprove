-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompileComplete.lean: the premises under which the compiled service is complete: what the honest provers owe, without a hash function, and what the
files that the compiler does not make owe.
-/
import Face.Compile
import Face.CompilerComplete

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  (provers : Provers family Secrets Tape) (claims : ServiceClaims T) (other : OtherFiles family Tape) (provider : T.Provider) (weights : T.Weights)

/-- A package that is written with the file of its batch belongs to it, and 100 bytes alone are a receipt. -/
structure OtherFiles.Fit : Prop where
  inBatch : ∀ mode file package files, claims.InBatch mode (other.writers.withBatch file files.batch) (other.writers.withProof package files)
  receipt : ∀ client : Bytes, client.length = 100 → claims.IsReceipt (other.asProof ⟨[], [], [], client, fun _ => false, [], []⟩)

variable {provers other} (bitChecking : BitChecking provers other)

/-- A verdict is read off every slot, whose salt and masks have their lengths; at a request in the relation it is the right one. -/
def BitChecking.Reads (mode : T.Mode) (seat : ℕ → Seat) (outcome : (family.protocol mode).Outcome) : Prop :=
  ∀ slot < (family.protocol mode).slots,
    ((seat slot).verdictSalt.length = 32 ∧ (seat slot).verdictMasks.length = (family.protocol mode).verdictMaskLength) ∧
    ∃ verdict ∈ (family.protocol mode).verdict outcome slot (seat slot).verdictMasks,
      claims.relation mode weights (seat slot).prompt (seat slot).output →
        bitChecking.IsRight mode weights (bitChecking.safeguard provider) (seat slot).prompt (seat slot).output verdict

/-- The second commitment is published as written, and in every run of the service an ask for a bit check is answered by a part that holds one. -/
structure BitChecking.Fits (service : Service (T.interface (T.announcement provider))) : Prop where
  slots : ∀ mode, bitChecking.slots ≤ (family.protocol mode).slots ∧ (family.protocol mode).slots ≤ 2 ^ 32
  copies : 0 < family.offline.model.copies
  published : ∀ (published : T.Published (T.announcement provider)) copy rest,
    bitChecking.safeguardCommitment (other.writers.withFiles published (copy :: rest)) = copy.safeguardCommitment
  answers : HoldsInEveryRun service claims.limits fun _ view =>
    ∀ index < view.batches.length, ∀ part, (index, bitChecking.bitCheckAsk, part) ∈ view.parts → (part.bind bitChecking.bitCheckIn).isSome

end FlashProve.Compiler
