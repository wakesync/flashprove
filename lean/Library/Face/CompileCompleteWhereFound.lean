-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompileCompleteWhereFound.lean: completeness of honest provers whose second attempt on a batch has proofs of work too. Face/CompilerComplete asks that a second attempt is never dropped and that a search
which finds nothing drops the attempt, so no second attempt with work meets it. Here an attempt on a batch owes nothing after a search of at most 32 bits that finds nothing.
Limits: the one-time proofs owe what Face/CompilerComplete asks. The words after "noting" are those of Face/CompilerComplete and Face/CompileComplete.
-/
import Face.CompileComplete
import Face.WorkEnd

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

section
variable {Name Weights Safeguard Verdict α β : Type}

/-- The same moves. Beside the result stands whether every search of at most 32 bits found its number. -/
def Strategy.noting : Strategy Name β → Bool → Strategy Name (β × Bool)
  | .done result, found => .done (result, found)
  | .message bytes next, found => .message bytes (next.noting found)
  | .oracle name shape leaves next, found => .oracle name shape leaves (next.noting found)
  | .coins count next, found => .coins count fun values => (next values).noting found
  | .draw cells next, found => .draw cells fun values => (next values).noting found
  | .answer names places marked next, found => .answer names places marked (next.noting found)
  | .work bits next, found => .work bits fun now => (next now).noting (found && (now || 32 < bits))

/-- Attempts.Accepted, on the paths on which these searches find. -/
def Attempts.AcceptedWhereFound [DecidableEq Name] (attempts : Attempts Name β) (rounds : Bytes → Rounds Name α) (oracles : List (Name × TreeShape × Leaves))
    (agree : Bytes → β → α → Prop) : Prop := ∀ second, let (options, strategy) := attempts second
  options.length = 2 ∧ (rounds options).Accepts (fun result => ¬result.2 ∨ ¬second ∧ ¬result.1.2) (agree options ·.1.1) (strategy.noting true) oracles

variable (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (prover : protocol.Prover)

/-- Under this hash function every search of at most 32 bits finds its number, at every state of a transcript. -/
def SearchesFind (hash : Hash) : Prop :=
  ∀ bits ≤ 32, ∀ state : Bytes, state.length = 32 → ((search bits state (2 ^ (bits + 9)) 0).evaluate hash).isSome
end

end FlashProve.Compiler

namespace VerifiableInference

/-- Every bit check that is asked is read at the slots below the number that the batch's mode has. ServesBits says this of one number for all modes. -/
def BitCheckedProofSystem.ReadsSlots (S : BitCheckedProofSystem) (slots : S.Mode → ℕ) (provider : S.Provider) (hash : Hash)
    (view : ServiceView (S.interface (S.announcement provider))) : Prop :=
  ∀ index mode file packages, view.batches[index]? = some (mode, file, packages) →
    ∀ part, (index, S.bitCheckAsk, part) ∈ view.parts → ∀ shared evidence, part.bind S.bitCheckIn = some (shared, evidence) →
      ∀ slot < slots mode, ((S.read mode (view.commitment, S.safeguardCommitment view.published) shared evidence).evaluate hash slot).isSome

end VerifiableInference
