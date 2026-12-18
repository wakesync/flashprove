-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The hint at which the prover of a batch takes its tables. -/
import Prover.Batch
import Direct.Twins.Sheet
noncomputable section
namespace Readable.Direct
open Model
@[den] theorem den_tables [Setting] [Model] {ω} {a : Seating × List ℕ × List Planned} {b} :
    den ω a b → den ω (hint "tables" a) (V.ghost (Mind.withTables b.1 b.2.1 b.2.2)) := fun _ => den_hint
twin Output.seal
end Readable.Direct
