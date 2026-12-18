-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Stated.Records
import Proofs.Family.PublishedGamesSlots
import Proofs.Family.PublishedSlots
open Statements
theorem Bridge.revealedValuesAreBounded : delta% Surface.New.revealedValuesAreBounded := @Bridged.revealedValuesAreBounded
theorem Bridge.passingRecordGroupsBoundGaps : delta% Surface.New.passingRecordGroupsBoundGaps := @Bridged.passingRecordGroupsBoundGaps
theorem Bridge.someRecordGroupPasses : delta% Surface.New.someRecordGroupPasses := @Bridged.someRecordGroupPasses
theorem Bridge.requestSegmentsCover : delta% Surface.New.requestSegmentsCover := @Bridged.requestSegmentsCover
