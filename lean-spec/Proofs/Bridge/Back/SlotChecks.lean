-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Blind
import Proofs.Bridge.SlotLemmas
/-! The earlier statements from those of the page. -/
set_option autoImplicit false
open Statements Statements.Bridge Statements.Bridge.Slots
theorem Back.verificationSplitsInTwoChecks : Surface.New.verificationSplitsInTwoChecks → Stated.verificationSplitsInTwoChecks := splits_iff.2
theorem Back.publishedKnowledgeSoundBesideBitsCheck : Surface.New.publishedKnowledgeSoundBesideBitsCheck → Stated.publishedKnowledgeSoundBesideBitsCheck := beside_iff.2
theorem Back.publishedChecksCombineByBatchDigest : Surface.New.publishedChecksCombineByBatchDigest → Stated.publishedChecksCombineByBatchDigest := digests_iff.2
theorem Back.publishedCommitProofsAreSoundOnMatrices : Surface.New.publishedCommitProofsAreSoundOnMatrices → Stated.publishedCommitProofsAreSoundOnMatrices := onMatrices_iff.2
theorem Back.acceptedOutputsAreOneOfFew : Surface.New.acceptedOutputsAreOneOfFew → Stated.acceptedOutputsAreOneOfFew := outputs_iff.2
theorem Back.commitmentsAnnouncedInStages : Surface.New.commitmentsAnnouncedInStages → Stated.commitmentsAnnouncedInStages := stages_old
theorem Back.publishedSlotsBindRequests (k : Surface.New.publishedSlotsBindRequests) :
    Stated.publishedSlotsBindRequests := bind_old k Statements.Bridge.blind
