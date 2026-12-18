-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundCallsGame.lean: count bounds and the error for the compiler's game for many checks, each decision seen, with two budgets (Face/RoundCalls). After FaceProof/RoundMany and RoundManyVerdicts, but that the committer's and the party's own queries pay the price of a state only where they bear a round. All queries count in the term for collisions. Nothing here names a protocol.
-/
import FaceProof.RoundCallsKit
import FaceProof.RoundManyVerdicts

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace VerifiableInference
variable {counted : BitString → Prop}

theorem AdaptiveProverEach.CountBound.toParty {P : Type} : ∀ {a : AdaptiveProverEach P} {r : ℕ}, a.CountBound counted r → a.toParty.CountBound counted r
  | .stop, _, _ => trivial
  | .query _ _, _, ⟨m, le, c, h⟩ => ⟨m, le, c, fun d => toParty (h d)⟩
  | .sample _ _, _, h => fun d => toParty (h d)
  | .send _ _ _ _, _, h => fun _ => toParty (h _)

theorem AdaptiveParty.CountBound.map {X R X' R' : Type} (f : X → X') (g : X → R' → R) : ∀ {a : AdaptiveParty X R} {r : ℕ}, a.CountBound counted r → (a.map f g).CountBound counted r
  | .stop, _, _ => trivial
  | .query _ _, _, ⟨m, le, c, h⟩ => ⟨m, le, c, fun d => map f g (h d)⟩
  | .sample _ _, _, h => fun d => map f g (h d)
  | .send _ _, _, h => fun _ => map f g (h _)

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game
open MeasureTheory VerifiableInference.AdaptiveParty

/-- compiledForMany with the error of one state paid for r queries, and all q in the term for collisions. -/
def Errors.compiledCounting (error : Errors) (checkQueries r q n : ℕ) : ℝ≥0∞ :=
  r * error.round + n * error.total + error.string + collisionError (q + n * checkQueries)

end FlashProve.Compiler
