-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Unlogged
import Proofs.Bridge.Blind
import Proofs.Bridge.LinkedSame
import Proofs.Bridge.Renewal
/-! The earlier statements on joint, linked and restricted provers from those of the page. -/
open Statements Statements.Bridge

theorem Back.jointProversAreCompleteAndZeroKnowledge : Surface.New.jointProversAreCompleteAndZeroKnowledge → Stated.jointProversAreCompleteAndZeroKnowledge := same_joint.1
theorem Back.publishedSharedWeightsRepresentMembers : Surface.New.publishedSharedWeightsRepresentMembers → Stated.publishedSharedWeightsRepresentMembers := same_represent.1
theorem Back.staggeredProversAreCompleteAndZeroKnowledge : Surface.New.staggeredProversAreCompleteAndZeroKnowledge → Stated.staggeredProversAreCompleteAndZeroKnowledge := same_staggered.1
theorem Back.jointProversMayDiscloseLater : Surface.New.jointProversMayDiscloseLater → Stated.jointProversMayDiscloseLater := same_later.1
theorem Back.jointProversMayOpenSlots : Surface.New.jointProversMayOpenSlots → Stated.jointProversMayOpenSlots := same_open.1
theorem Back.batchProversHaveQueryBounds : Surface.New.batchProversHaveQueryBounds → Stated.batchProversHaveQueryBounds := same_bounds.1
theorem Back.linkedProversAreCompleteAndZeroKnowledge : Surface.New.linkedProversAreCompleteAndZeroKnowledge → Stated.linkedProversAreCompleteAndZeroKnowledge := fun k => (same_linked (oneReference_of k)).1 k
theorem Back.linkedProversMayDiscloseLater : Surface.New.linkedProversMayDiscloseLater → Stated.linkedProversMayDiscloseLater := same_linkedLater.1
theorem Back.linkedProversFindBatchesProvable : Surface.New.linkedProversFindBatchesProvable → Stated.linkedProversFindBatchesProvable := same_provable.1
/-- Read off the earlier definitions: its provers and states have fields that the page dropped. -/
theorem Back.onlyRenewalStepsChangeProverStates : Stated.onlyRenewalStepsChangeProverStates := renewal_old
theorem Back.linkedProversHideUnderPublishedReference : Surface.New.linkedProversHideUnderPublishedReference → Stated.linkedProversHideUnderPublishedReference := reference_old
theorem Back.restrictedProversAreCompleteAndZeroKnowledge : Surface.New.restrictedProversAreCompleteAndZeroKnowledge → Stated.restrictedProversAreCompleteAndZeroKnowledge := restricted_old Statements.Bridge.blind _root_.Bridge.unlogged
