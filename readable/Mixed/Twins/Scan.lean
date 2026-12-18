-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the state space mixer. -/
import Mixed.Twins.Steps
import Protocol.Mixed.Scan
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat
twin_structureD Readable.Mixed.Scan
twinD Readable.Mixed.ofB Readable.Mixed.ofC Readable.Mixed.Scan.all Readable.Mixed.Scan.paired Readable.Mixed.Scan.sums Readable.Mixed.Scan.y
twinD Readable.Mixed.Scan.store Readable.Mixed.Scan.value Readable.Mixed.convolved Readable.Mixed.scan
end Readable.Direct.Dy
