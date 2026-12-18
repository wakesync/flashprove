-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.LinkedSame
import Proofs.Bridge.Renewal
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesJoint
import Proofs.Family.PublishedGamesRestricted
import Proofs.Family.PublishedRunning
/-! The theorems on joint, linked and restricted provers, from their earlier forms. -/
open Statements Statements.Bridge Statements.Surface

theorem Bridge.jointProversAreCompleteAndZeroKnowledge : delta% New.jointProversAreCompleteAndZeroKnowledge := same_joint.2 fun files => @Bridged.jointProversAreCompleteAndZeroKnowledge _ files
theorem Bridge.publishedSharedWeightsRepresentMembers : delta% New.publishedSharedWeightsRepresentMembers := same_represent.2 fun files => @Bridged.publishedSharedWeightsRepresentMembers _ files
theorem Bridge.staggeredProversAreCompleteAndZeroKnowledge : delta% New.staggeredProversAreCompleteAndZeroKnowledge := same_staggered.2 fun files => @Bridged.staggeredProversAreCompleteAndZeroKnowledge files
theorem Bridge.jointProversMayDiscloseLater : delta% New.jointProversMayDiscloseLater := same_later.2 fun files => @Bridged.jointProversMayDiscloseLater files
theorem Bridge.jointProversMayOpenSlots : delta% New.jointProversMayOpenSlots := same_open.2 fun files => @Bridged.jointProversMayOpenSlots files
theorem Bridge.batchProversHaveQueryBounds : delta% New.batchProversHaveQueryBounds := same_bounds.2 fun files => @Bridged.batchProversHaveQueryBounds _ files
theorem Bridge.linkedProversAreCompleteAndZeroKnowledge : delta% New.linkedProversAreCompleteAndZeroKnowledge := (same_linked oneReference).2 fun files => @Bridged.linkedProversAreCompleteAndZeroKnowledge files
theorem Bridge.linkedProversMayDiscloseLater : delta% New.linkedProversMayDiscloseLater := same_linkedLater.2 fun files => @Bridged.linkedProversMayDiscloseLater files
theorem Bridge.linkedProversFindBatchesProvable : delta% New.linkedProversFindBatchesProvable := same_provable.2 fun files => @Bridged.linkedProversFindBatchesProvable files
theorem Bridge.onlyRenewalStepsChangeProverStates : delta% New.onlyRenewalStepsChangeProverStates := renewal_new
theorem Bridge.linkedProversHideUnderPublishedReference : delta% New.linkedProversHideUnderPublishedReference := reference_new @Bridged.linkedProversHideUnderPublishedReference
theorem Bridge.restrictedProversAreCompleteAndZeroKnowledge : delta% New.restrictedProversAreCompleteAndZeroKnowledge := restricted_new Bridged.restrictedProversAreCompleteAndZeroKnowledge
