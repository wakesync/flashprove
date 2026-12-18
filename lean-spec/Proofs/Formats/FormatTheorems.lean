-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Proofs.Base.Faithful

/-! Scopes whose conditions on secrets are the implementation's. -/

namespace Proofs.Formats
open Statements

class _root_.Proofs.KnownFormats (scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel) : Prop where
  wide : ∀ files : ParsedVerifierDescription scope, files.Wide
  faithful : ∀ (files : ParsedVerifierDescription scope) plans first, files.last = 0 ∧ (files.rooms.setup 0).Planned (plans 0) ∨ files.rooms.Planned plans first → files.Faithful

instance : KnownFormats constrainedModelOf := ⟨fun files => files.wide, fun files _ _ ok => files.faithful ok⟩

theorem wide_of_known {scope} [k : KnownFormats scope] (files : ParsedVerifierDescription scope) : files.Wide := k.wide files

theorem faithful_of_planned {scope} [k : KnownFormats scope] {files : ParsedVerifierDescription scope} {plans : Fin (files.last + 1) → KL.Klv.Scrolls} {first}
    (ok : files.last = 0 ∧ (files.rooms.setup 0).Planned (plans 0) ∨ files.rooms.Planned plans first) : files.Faithful := k.faithful files plans first ok

end Proofs.Formats

scoped[Proofs.Conditions] attribute [instance 2000] Proofs.Formats.wide_of_known
