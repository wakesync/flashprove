-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/LinkGame.lean: Protocol.thenEach and Protocol.Got, for protocols that are round-by-round sound with links.
-/
import FaceProof.LinkRound
import FaceProof.RoundEach
import FaceProof.TryingEach

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game FlashProve.Proof

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {links : protocol.Links} {h : Hash}

/-- A batch, then the rest of the client's check at each prompt, then the bit check's reading of a file if there is one. -/
def Protocol.thenEach (protocol : Protocol Weights Safeguard Verdict) (check : Check (Bytes × protocol.Outcome)) (textOnly : Bool) (prompts : List (List Token))
    (output : List Token) (files : ProofFiles) (file : Option Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × Option (ℕ × Verdict)) :=
  check.run >>= fun
    | none => pure ([], none)
    | some batch => (prompts.mapM fun prompt => (protocol.clientRest textOnly prompt output files batch).run >>= fun r => pure (prompt, r.isSome)) >>= fun checked =>
        (file.elim (pure none) fun file => (protocol.slotRead batch file).run) >>= fun read => pure (checked, read)

theorem thenEach_at {check : Check (Bytes × protocol.Outcome)} {batch} (e : Check.at h check = some batch) (textOnly prompts output files file) :
    (protocol.thenEach check textOnly prompts output files file).evaluate h =
      (prompts.map fun prompt => (prompt, (Check.at h (protocol.clientRest textOnly prompt output files batch)).isSome),
        file.bind fun file => Check.at h (protocol.slotRead batch file)) ∧
    asks h (protocol.thenEach check textOnly prompts output files file) = asks h check.run ++
      ((prompts.flatMap fun prompt => asks h (protocol.clientRest textOnly prompt output files batch).run) ++
        file.elim [] fun file => asks h (protocol.slotRead batch file).run) := by
  unfold Protocol.thenEach
  rw [evaluate_bind, asks_bind, show check.run.evaluate h = some batch from e]
  cases file <;> simp only [evaluate_mapM, evaluate_bind, evaluate_pure, asks_mapM, asks_bind, asks_pure, List.append_nil, Option.elim, Check.at] <;> exact ⟨rfl, trivial⟩

theorem thenEach_none {check : Check (Bytes × protocol.Outcome)} (e : Check.at h check = none) (textOnly prompts output files file) :
    ((protocol.thenEach check textOnly prompts output files file).evaluate h).1 = [] := by
  unfold Protocol.thenEach
  rw [evaluate_bind, show check.run.evaluate h = none from e]
  rfl

variable {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {error : Errors} {total : ℝ≥0∞}

/-- What the batch's goal says at the client's slot, with what the bit check read there. -/
def Protocol.Got (protocol : Protocol Weights Safeguard Verdict) (goal : protocol.Goal) (textOnly : Bool) (slot : ℕ) (read : Option (ℕ × Verdict)) (w : Weights)
    (found : Option Safeguard) (prompt output : List Token) : Prop :=
  ∃ outcome masks reply verdictMasks mask, goal w found outcome slot ⟨masks, reply, verdictMasks, protocol.sealedPrompt prompt, output⟩ ∧
    protocol.holds textOnly outcome slot masks mask prompt output ∧ (textOnly = false → mask = some reply) ∧
    ∀ v, read = some (slot, v) → protocol.verdict outcome slot verdictMasks = some v

end FlashProve.Compiler
