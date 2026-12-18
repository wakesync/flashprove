-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedCopies.lean: statement 6 under keys on renewed copies, for one setup and for rooms. -/
import KL.FinalKeyedRooms
import KL.WholeAloneRecast
import KL.GlueKitsActs
noncomputable section
namespace KL.Paths.Sealing
open FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks
variable {Mode Tag W S V M R : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (N : Indexing Mode Tag)
/-- The same proof, read off what the service shows. -/
def readOff (blank : Tag) (mode : Mode) (first : List ProofFiles) (file : Option (sealedProofs Mode Tag R).BatchFile) (own : Option Bytes) : X.Proof :=
  let made := file.elim ((blank, []), CodeToy.Argument.noFiles) fun file => (file.1, file.2.1); ((mode, made.1.1), made.1.2, withSetup first made.2 own)
end KL.Paths.Sealing
