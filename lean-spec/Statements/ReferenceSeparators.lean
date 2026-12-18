-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Framings
set_option autoImplicit false
namespace Statements

/-! **Separators of a same-weights proof.** The _separators of a same-weights proof_ are a commit-key label and a proof label for the reference weights, and a batch label. -/
abbrev ReferenceSeparators : Type := Bytes × Bytes × Bytes
abbrev ReferenceSeparators.label : ReferenceSeparators → Bytes :=
  fun (label, _, _) => label
abbrev ReferenceSeparators.proofLabel : ReferenceSeparators → Bytes :=
  fun (_, label, _) => label
abbrev ReferenceSeparators.batchLabel : ReferenceSeparators → Bytes :=
  fun (_, _, label) => label

/-! **Domain separators combined with those of a same-weights proof.** Domain separators (`DomainSeparators`) _combined with_ the separators of a same-weights proof (`ReferenceSeparators`) have the two labels for the reference weights in place of those for the safeguard, and the batch label of the latter for every length variant. -/
abbrev DomainSeparators.withReference (x : DomainSeparators)
    (r : ReferenceSeparators) : DomainSeparators :=
  { x with
    label' := r.label, proofLabel' := r.proofLabel
    batchLabel _ := r.batchLabel }

end Statements
