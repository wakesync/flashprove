-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Core
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The queries of an algorithm.** The _queries_ of a deterministic oracle algorithm under a hash function are the bit strings that it queries when the hash function answers. -/
def DeterministicAlgorithm.asked {α : Type} (hash : Hash) :
    DeterministicAlgorithm α → Set BitString
  | .done _ => ∅
  | .query input next => {input} ∪ (next (hash input)).asked hash

end Statements
