-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From FlashProve 0.16.0, lean/Run/Blake2b/HashThm.lean, unchanged but for this line and the imports. Paths and line numbers in comments are that release's.
import HashCore.Blake2b.WordsThm
/-!
# Small facts on Hash.lean

The ties to the plain definition of Run/Blake2b/Spec.lean are in SpecThm.lean.
-/
namespace Run.Blake2b

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

end Run.Blake2b
