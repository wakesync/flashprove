-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Batch. -/
import Direct.Twins.Output
import Prover.Tables
import Direct.Twins.RunStage
import Direct.Twins.Delegation
import Direct.Twins.Layout
import Direct.Twins.Circuit
noncomputable section
namespace Readable.Direct
open Model
twin Output.send endBatch proveBatch checkedByReaders Planned.run stages
end Readable.Direct
