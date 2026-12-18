-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of folded rows. -/
import Prover.Mind
import Direct.Twins.Oracle
noncomputable section
namespace Readable.Direct.Mind
open KL Finset
variable [Setting]
/-- w on (column, fold) takes the folds of the oracle's rows. -/
def fold (x : Oracle.V) (blocks : List Block.V) (w : SecretV) (m : Mind) : Mind := m.fill w fun h l =>
  (blocks.map fun b => ∑ j ∈ range b.count, b.coins (b.count * l[1]! + j) * m.rows x.word.id h [l[0]!, b.first + j]).sum
at_hint "folds" b : Oracle × List Block × Secret => fold b.1 b.2.1 b.2.2
end Readable.Direct.Mind
