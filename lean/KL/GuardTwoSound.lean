-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardTwoSound.lean: the count of errors with several programs on one copy. -/
import KL.GuardTwo
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Cast
open Function FlashProve FlashProve.Compiler VerifiableInference _root_.KL.Guarded
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {I : Type} (C : Cast p I) {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles)
abbrev types : ServiceTypes := { T with Mode := C.Mode, Weights := C.S.model.Weights, Proof := ProofFiles, proof }
/-- A batch is charged the whole count of its program. -/
def charge (total : ℚ≥0) : FileKind → ℚ≥0 | .online => total | k => C.S.charge k
end KL.Cast
