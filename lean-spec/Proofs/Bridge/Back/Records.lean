-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Stated.Records
import Proofs.Stated.PublishedGamesSlots
import Proofs.Stated.PublishedSlots
open Statements
theorem Back.revealedValuesAreBounded : Surface.New.revealedValuesAreBounded → Stated.revealedValuesAreBounded := id
theorem Back.passingRecordGroupsBoundGaps : Surface.New.passingRecordGroupsBoundGaps → Stated.passingRecordGroupsBoundGaps := id
theorem Back.someRecordGroupPasses : Surface.New.someRecordGroupPasses → Stated.someRecordGroupPasses := id
theorem Back.requestSegmentsCover : Surface.New.requestSegmentsCover → Stated.requestSegmentsCover := id
