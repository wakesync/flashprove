-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The certificates that valid keys ask for. -/
import Certified.Index
import Direct.Valid
namespace Readable
theorem certificates : Certificates := fun _ h => ⟨fun G => h.certified G, h.good⟩
end Readable
