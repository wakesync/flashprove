-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Operands in the proofs on index and circuit. -/
import Prover.Mind
import Direct.Twins.IndexTypes
import Direct.IndexBits
noncomputable section
namespace Readable.Direct
open KL
variable [Setting]
/-- Entries outside the shape may be masks. -/
def SecretV.boxed (x : SecretV) (μ : Meanings) : Values := fun l => if InBox l x.shape then x.at μ 1 l else 0
/-- The operands of the next move, from the values of some secrets. -/
def Mind.onSecrets (xs : List SecretV) (ops : List Values → List (List Values)) (m : Direct.Mind) : Direct.Mind :=
  m.operands fun n i h => ((ops (xs.map (·.boxed (m.meanings h))))[n]!)[i]!
/-- The same from the tensors of a kept oracle of the index. -/
def Mind.onIndex (k : Kept.V) (ops : (ℕ → Values) → List (List Values)) (m : Direct.Mind) : Direct.Mind :=
  m.operands fun n i h => ((ops (k.tensor (2 ^ 27 / Setting.parameters.cards) (m.rows indexWord h)))[n]!)[i]!
end Readable.Direct
