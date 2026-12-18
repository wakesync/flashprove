-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover has the index's rows, whose code word and answers the key has. -/
import Prover.Stack
namespace Readable.Direct.Mind
variable [Setting]
at_hint "index" b : Readable.Oracle =>
  (·.index (KL.valueF Setting.ground.pt b.word.word b.answers b.points b.rows b.code.decoded))
end Readable.Direct.Mind
