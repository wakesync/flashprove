-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ServiceLives.lean: the extension that gives an input which the adversary has asked its first answer again. No protocol is named.
-/
import Face.Simulator
import Face.ServiceLinks

set_option autoImplicit false
noncomputable section

namespace VerifiableInference
variable {I J : Interface} {AtBatch AtPart Posted α : Type}

variable {State : ℕ → Type}

/-- The extension that gives an input which the adversary has asked its first answer again. -/
def Extension.remembering (extension : Extension I J) : Extension I J :=
  { extension with
    State := QueryLog × extension.State
    start commitment published := (extension.start commitment published).bind fun made => .done (made.1, [], made.2)
    query := fun (log, state) input => (log.lookup input).elim ((extension.query state input).bind fun made => .done (made.1, (input, made.1) :: log, made.2))
      fun digest => .done (digest, log, state)
    batch := fun (log, state) shown => (extension.batch state shown).bind fun made => .done (made.1, made.2.1, log, made.2.2)
    asks := fun (_, state) => extension.asks state
    part := fun (log, state) batch ask below => (extension.part state batch ask below).bind fun made => .done (made.1, log, made.2) }

end VerifiableInference
