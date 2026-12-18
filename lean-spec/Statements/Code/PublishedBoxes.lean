-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveSpecReader
import Proofs.Family.Built
set_option autoImplicit false
open scoped ENNReal Classical
namespace Statements

/-! **The published protocols of FlashProve.** This gives the published protocols (`PublishedProtocols`). A text that fails a test of errors, sizes or hiding is treated as one that doesn't expand. If the text of a name didn't expand, its protocol would reject all proofs. -/
noncomputable def publishedProtocols (files : AuxiliaryFiles) :
    PublishedProtocols where
  protocol name := if _ : name.Expands
    then (name.expanded files).protocol name.claim else .rejecting _
  jointProvers := Published.jointProvers files

/-! **The explicit verifiers of FlashProve.** There is one explicit verifier (`ExplicitVerifier`) for each published protocol. -/
def explicitVerifier (files : AuxiliaryFiles) :
    Published → ExplicitVerifier :=
  fun name log i layout key C proof requests =>
    (Readable.verifierOf name.rooms.2 files.circuits
      log i layout key C proof requests []).1

/-! **The printer of class definitions.** This returns the canonical source code of a parsed class definition, or refuses. -/
abbrev classPrinter : KL.Dsl.Spec → Option String :=
  printText

end Statements
