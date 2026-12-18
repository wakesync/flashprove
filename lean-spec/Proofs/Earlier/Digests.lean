-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Digests
import Proofs.Earlier.Service
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The digest that digits spell.** Take a string as bytes. A byte $c$ has the value $c - 48$ if $c \le 57$, and otherwise $c - 87$, so that the hexadecimal digits in lower case have their usual values. Each two bytes in turn, with values $a$ and $b$, give the byte $(16 a + b) \bmod 256$, and a last byte without a partner is ignored. The string _spells_ the digest that consists of the lowest $256$ bits of the number of these bytes (`number`). -/
def digestOfDigits (digits : String) : Digest :=
  let bytes := digits.toUTF8.toList
  let value (i : ℕ) : UInt8 :=
    let c := bytes.getD i 0
    if c ≤ 57 then c - 48 else c - 87
  let spelled := (List.range (bytes.length / 2)).map fun i =>
    16 * value (2 * i) + value (2 * i + 1)
  fun j => (number spelled).testBit j

end Statements
