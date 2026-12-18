-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsForm.lean: seals. -/
import KL.PublicOps
namespace KL
open FlashProve.Compiler
/-- The index's ID and sample. -/
abbrev Tag : Type := {bytes : Bytes // bytes.length = 64}
/-- A seal is the root, the sample and the answers. -/
def answersIn (rows : ℕ) (sealed : Bytes) (x y : ℕ) : ℤ := number ((sealed.drop (64 + 16 * (x * rows + y))).take 16)
def indexShape (n rows : ℕ) : TreeShape := ⟨n, 16 * rows, .whole, false⟩
end KL
