-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Digests
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Concrete hashes of files.** The same applies to files, which the programs hold as arrays of bytes. -/
def fileHash (file : ByteArray) : ByteArray :=
  (concreteHash file.toList).toByteArray

end Statements
