-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.Lineup
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Length variants for many positions.** Whether a length variant of a verifier description is _for many positions_ depends on how it names its model (`modelOf`).

- For a one-chunk length variant of an integer transformer, it is if the list of $\cos$ (`settingsOf`), at $64$ entries for each position, covers more than $1024$ positions.
- For a bf16 transformer, it is if the rotations do (`Bf16Sizes.Allows`).
- For the model with a hidden architecture and its variants, it is if the model is long (`extraBits`).
- In the other cases, which are for long texts, it always is. -/
def forManyPositions : KL.Ends.Lineup → Bool := KL.Ends.Lineup.lengthy

/-! **The long-context suffix.** The two bf16 transformers (`probedModelOf`) can share a commitment to the weights. So weights are named by their commitment and a _long-context suffix_, which is `.far` for the bf16 transformer for long texts and is otherwise empty. -/
def longContextSuffix (named : KL.Ends.Lineup) : String :=
  if named matches .far .. then ".far" else ""

end Statements
