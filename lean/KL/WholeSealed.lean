-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WholeSealed.lean: the arguments of KL/WholeCore and KL/WholeAlone‡ after a first step that makes the public bytes. The last two proofs are theirs. -/
import KL.WholeCore
import KL.Sealed
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.WithLinks
open CommitAndProve FlashProve.Compiler Function
variable {Ix X Y Pf K : Type} {ISK : Y → Type} {J : Interface} (first : RandomizedOracleAlgorithm Y)
/-- **The argument**, with a given verifier. C makes the bytes, commits under them and keeps them for P. -/
def argumentAfter (A : ∀ y, Argument 256 Ix X Unit Commitment (ISK y) Pf) (V : Commitment → X → Pf → OracleAlgorithm 256 Bool) : Argument 256 Ix X Unit Commitment (Σ y, ISK y) Pf where
  C i := first.toCommitAndProve.bind fun y => ((A y).C i).bind fun made => .pure (made.1, ⟨y, made.2⟩)
  P key := (A key.1).P key.2
  V := V
variable {first} {A : ∀ y, Argument 256 Ix X Unit Commitment (ISK y) Pf} {V} {R : IndexedRelation Ix X Unit Unit}
namespace Desk
variable (D : Desk J K X Pf)
/-- The same reading, of a service that also publishes its bytes. -/
def also (Y : Type) : Desk (J.also Y) K X Pf := { D with id commitment published := D.id commitment published.1, proof published := D.proof published.1 }
end Desk
end VerifiableInference.WithLinks
