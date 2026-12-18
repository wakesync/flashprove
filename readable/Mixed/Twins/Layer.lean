-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of a layer with all kinds. -/
import Mixed.Twins.Scan
import Mixed.Twins.Experts
import Dyadic.Twins.Schedule
import Protocol.Mixed.Schedule
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat
twinD Readable.Mixed.layer
end Readable.Direct.Dy
