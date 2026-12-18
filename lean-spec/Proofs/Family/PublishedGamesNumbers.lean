-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Facts.Public
import Proofs.Facts.Scan
import Proofs.Stated.PublishedGamesNumbers
import Proofs.Tools.Right

theorem Bridged.publicNumbersBoundLosses : delta% Statements.Stated.publicNumbersBoundLosses := fun s passes M member => by
  with_reducible_and_instances exact @Proved.publicNumbersAreNear s passes M member
theorem Bridged.scanDecaysExponentially : delta% Statements.Stated.scanDecaysExponentially := fun passes => by
  with_reducible_and_instances exact @Proved.scanDecays passes
theorem Bridged.testingToolsAreCorrect : delta% Statements.Stated.testingToolsAreCorrect := Proved.specToolsAreRight.2
