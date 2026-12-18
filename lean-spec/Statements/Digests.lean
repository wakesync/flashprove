-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Blake2b
import Statements.Compiler
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Concrete hashes.** The _concrete hash_ of a byte string is its hash (`hash`) under the hash function built from BLAKE2b (`blake2bHash`). -/
def concreteHash (input : Bytes) : Bytes :=
  (hash input).evaluate blake2bHash

/-! **Hexadecimal hashes.** The _hexadecimal hash_ of a byte string is its concrete hash in $64$ hexadecimal digits, two for each byte, the higher first. The digit $d$ is the byte $48 + d$ if $d < 10$, and otherwise $87 + d$. -/
def writtenHash (input : Bytes) : Bytes :=
  (concreteHash input).flatMap fun byte =>
    [byte / 16, byte % 16].map fun d => if d < 10 then 48 + d else 87 + d

/-! **Fingerprints.** The _fingerprint_ of a byte string is the hexadecimal hash of its $9$-tagged form (`tagged`). -/
def fingerprint (bytes : Bytes) : Bytes :=
  writtenHash (tagged 9 bytes)

end Statements
