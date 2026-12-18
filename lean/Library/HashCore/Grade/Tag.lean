-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Grade/Tag.lean: the key.
-/
set_option autoImplicit false
namespace HashCore.Tag
/-- The key, below 2^256. -/
def key (s : Nat) : Nat := s / 2 % 2 ^ 256

end HashCore.Tag
