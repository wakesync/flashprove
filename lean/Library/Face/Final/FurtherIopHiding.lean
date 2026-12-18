-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherIopHiding.lean: one record of provers. The provers that are compiled, with their laws, are those of which completeness and hiding are stated.
Limits: the proof system is read off the protocol and its properties are derived from the protocol's; compiling it back proves nothing new. Hiding is not shown here (FurtherCompileHides).
-/
import Face.Extended
import Face.SimulatorShowing
import Face.Final.FurtherRoundEach
import FaceProof.LinkQueries
import Face.Final.FurtherIop
import FaceProof.IopCompileHides

set_option autoImplicit false
noncomputable section
open VerifiableInference

namespace FlashProve.Iop
open Compiler

/-- **The compiled provers hide if the proof system does**, whatever the salts are as functions of the random choices. That they are fresh is asked by Form. -/
theorem compiledProversHide {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
    {provers : Provers family Secrets Tape} (laws : Hiding provers Report) (layout draws uniform) {leak admits} {bounds : HidingBounds}
    (hides : laws.honest.Hides leak admits bounds.opens bounds.serves bounds.spare bounds.abort)
    (unguessable : laws.honest.LeavesUnguessable (layout.at family) admits bounds.guess) (apart : laws.honest.Apart (layout.at family)) :
    Nonempty ((laws.laidOut layout draws uniform).honest.Hides leak admits bounds) :=
  Proof.compiledProversHide laws layout draws uniform hides unguessable apart

end FlashProve.Iop
