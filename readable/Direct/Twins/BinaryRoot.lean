-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Prover.BinarySumcheck
import Prover.BinaryRoot
import Direct.Twins.Oracle
import Direct.Twins.Table
import Protocol.BinaryRoot
noncomputable section
namespace Readable.Direct
instance : Plain Hashed := {}
instance : Plain WordBlock := {}
instance : Plain RootLayout := {}
instance : Plain FoldPlan := {}
twin Table.words Table.asHashed
twin_structure BinaryRoot OutcomeE RootTerm
twin commitRoot
twin sumcheckE
twin streamValue foldedWeights
twin openRoot
end Readable.Direct
