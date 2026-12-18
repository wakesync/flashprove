-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.SlotLemmas
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesSlots
import Proofs.Family.PublishedSlots
/-! The page's theorems on slots and commitments. -/
set_option autoImplicit false
open Statements Statements.Bridge Statements.Bridge.Slots
theorem Bridge.verificationSplitsInTwoChecks : delta% Surface.New.verificationSplitsInTwoChecks := splits_iff.1 Bridged.verificationSplitsInTwoChecks
theorem Bridge.publishedKnowledgeSoundBesideBitsCheck : delta% Surface.New.publishedKnowledgeSoundBesideBitsCheck := beside_iff.1 Bridged.publishedKnowledgeSoundBesideBitsCheck
theorem Bridge.publishedChecksCombineByBatchDigest : delta% Surface.New.publishedChecksCombineByBatchDigest := digests_iff.1 Bridged.publishedChecksCombineByBatchDigest
theorem Bridge.publishedCommitProofsAreSoundOnMatrices : delta% Surface.New.publishedCommitProofsAreSoundOnMatrices := onMatrices_iff.1 Bridged.publishedCommitProofsAreSoundOnMatrices
theorem Bridge.commitmentsAnnouncedInStages : delta% Surface.New.commitmentsAnnouncedInStages := @stages
theorem Bridge.publishedSlotsBindRequests : delta% Surface.New.publishedSlotsBindRequests := bind_new Bridged.publishedSlotsBindRequests
theorem Bridge.acceptedOutputsAreOneOfFew : delta% Surface.New.acceptedOutputsAreOneOfFew := outputs_iff.1 Bridged.acceptedOutputsAreOneOfFew
