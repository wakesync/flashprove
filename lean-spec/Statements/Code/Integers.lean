-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Requests
import Statements.Integers
import KL.Cells
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Language models.** A _language model_ consists of a number of tokens, an optional _first token_ with which texts are to begin, and a function from named tensors (`Tensors`) to logits (`Logits`). -/
structure LanguageModel where
  tokens : ℕ
  firstToken : Option Token
  logits : Tensors → Logits

end Statements
