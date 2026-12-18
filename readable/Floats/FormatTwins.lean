-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Format
import Protocol.Floats.Format
noncomputable section
namespace Readable.Direct
instance : Plain KL.Bf16.Frame := {}
instance : Plain KL.Spec.Nm := {}
twin Format.bits Format.leading
twin Format.counted Format.state Format.hears Format.farWords Format.normWords Format.groups Format.vocabulary Format.lastWords
twin Format.routers Format.narrow Format.onMenu Format.floats
end Readable.Direct
