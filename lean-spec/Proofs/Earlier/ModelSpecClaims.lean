-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Executable
import Proofs.Earlier.Identifiers
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The fingerprints that a commit-key label names.** Leave out the last $n$ bytes of a commit-key label (`Encoding`), and cut the rest into blocks of $73$ bytes, from the end. For as long as the blocks begin with a comma and the word `states` between two spaces, their other $64$ bytes are the fingerprints (`fingerprint`) that the commit-key label _names before its last $n$ bytes_. -/
def namedDigests (label : Bytes) (n : ℕ) : List Bytes :=
  let rest := label.length - n
  let blocks := (List.range (rest / 73)).map fun k =>
    (label.drop (rest - 73 * (k + 1))).take 73
  (blocks.takeWhile (", states ".toUTF8.toList <+: ·)).map (·.drop 9)

/-! **The constants of a verifier description.** The _constants_ of a verifier description (`ParsedVerifierDescription`) are the weights' commit-key label, without the $83$ bytes before its last $64$. If the last $220$ bytes of the commit-key label begin with a comma and the word `states` between two spaces, $156$ bytes are left out in place of $83$. The last $64$ are the written hash of the written form for the weights (`longDescriptionsShareLabels`). Informally, the bytes that are left out name one or two printed class definitions. -/
def ParsedVerifierDescription.constants
    (verifierDescription : ParsedVerifierDescription) :
    Bytes :=
  let label := verifierDescription.iop.weights.label
  label.rdrop (if ", states ".toUTF8.toList <+: label.rtake 220
    then 220 else 147) ++ label.rtake 64

end Statements
