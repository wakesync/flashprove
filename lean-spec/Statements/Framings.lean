-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Integers
import Statements.Placements
import Statements.Renewals
import KL.FinalSystem
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Domain separators.** _Domain separators_ are the strings that are hashed first. They are meant to contain digests of the model class and of the verifier files (`ProtocolFiles`).

- Each commitment has two, its commit-key label and its proof label (`Encoding`).
- For each number of a length variant there are three: a _batch label_, an _index label_ and a _class label_.
- There may be two more index labels, for the indices of the commit IOPs. -/
structure DomainSeparators where
  (label label' proofLabel proofLabel' : Bytes)
  (batchLabel indexLabel specDigest : (variant : ℕ) → Bytes)
  commitIndexLabels : Option (ForBoth Bytes) := none

end Statements
