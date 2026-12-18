-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover at the binary end. -/
import Direct.BinaryEndTest
noncomputable section
namespace Readable.Direct
open KL
variable [Setting]
namespace Mind
variable (m : Mind) (q : List Spelled.V × List (SecretV × LeafV))
def wholeSum (h : Hid) : Bivariate := trueT (Direct.elements q.1 q.2 (m.meanings h))
def sumT : Mind := m.say fun h l => (m.wholeSum q h).co (l[0]! / 128) (l[0]! % 128)
def digitsT (x : SecretV) : Mind := m.fill x fun h l =>
  digitOfReduced 3 128 (m.wholeSum q h) (128 / Setting.parameters.cards * l[0]! + l[1]!) l[2]!
end Mind
at_hint "T" b : List Spelled × List (Secret × Leaf) => (·.sumT b)
at_hint "digits of T" b : Secret × List Spelled × List (Secret × Leaf) => (·.digitsT b.2 b.1)
twin endBinary
end Readable.Direct
