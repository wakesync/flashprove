-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Executable
set_option autoImplicit false
namespace Statements

/-! **Unchecked verifier descriptions.** An _unchecked verifier description_ names a version of the programs, and has one or more length variants in raw form (`RawVerifierDescription`) and a list of strings for the files that a model class names (`attachFiles`). -/
structure VerifierDescription where
  version : String
  last : ℕ
  raw : Fin (last + 1) → RawVerifierDescription
  data : List String

/-! **The files in a description.** These are the files that come with the description, to be attached to a parsed class definition (`checkSpec`). -/
def descriptionFiles (description : VerifierDescription) : List String :=
  description.data

/-! **Unchecked prover descriptions.** An _unchecked prover description_ has parsed data for each length variant (`ParsedProverDescription`). -/
structure ProverDescription where
  programs : (variant : ℕ) → KL.Klv.Scrolls

end Statements
