-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of the private outputs of Protocol/Batch. -/
import Direct.Twins.Head
import Direct.Twins.Readers
import Protocol.Batch
noncomputable section
namespace Readable.Direct
open Model
twin requests ownArrays Output.atHolder Output.told Output.draw Output.combined weighedBy Output.check Output.fits Output.apart
end Readable.Direct
