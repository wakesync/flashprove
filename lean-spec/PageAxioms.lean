-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axioms under the theorems of the page. -/
import Theorems.EvalLosses
import Theorems.EvalMembers
import Theorems.EvalSamples
import Theorems.EvalStructure
import Theorems.EvalTables
import Theorems.ExtraDecodingRules
import Theorems.PublishedExpand
import Theorems.PublishedGamesNumbers
import Theorems.Surface.Claims
import Theorems.Surface.CommitKeys
import Theorems.Surface.Compare
import Theorems.Surface.Core
import Theorems.Surface.Enforcing
import Theorems.Surface.EnforcingRestricted
import Theorems.Surface.Joint
import Theorems.Surface.Labels
import Theorems.Surface.Linked
import Theorems.Surface.Noise
import Theorems.Surface.Programs
import Theorems.Surface.Records
import Theorems.Surface.Refined
import Theorems.Surface.Running
import Theorems.Surface.Rust
import Theorems.Surface.SlotChecks
import Theorems.Surface.Twins
#print axioms Statements.softmaxLosesLittle
#print axioms Statements.blockwiseSoftmaxLosesLittle
#print axioms Statements.membersLoseLittle
#print axioms Statements.maverickFits
#print axioms Statements.evaluationIsCausal
#print axioms Statements.anglesAreRotations
#print axioms Statements.codedRowsAreNearLinear
#print axioms Statements.unusedTokensHaveLowLogits
#print axioms Statements.integerTablesAreNear
#print axioms Statements.hybridTablesAreNear
#print axioms Statements.bf16TablesAreNear
#print axioms Statements.exactScoreGivesModelOutput
#print axioms Statements.thresholdBoundsGaps
#print axioms Statements.flatLogitsPassAll
#print axioms Statements.strictestScoreExists
#print axioms Statements.unboundedScoreIsValid
#print axioms Statements.permissiveSeedsAreRare
#print axioms Statements.publicNumbersBoundLosses
#print axioms Statements.scanDecaysExponentially
#print axioms Statements.testingToolsAreCorrect
#print axioms Statements.Surface.publishedSecretsAreMembers
#print axioms Statements.Surface.publishedRequestsFollowClaims
#print axioms Statements.Surface.publishedClassesAreOfFiles
#print axioms Statements.Surface.publishedBlocksShareValidRequest
#print axioms Statements.Surface.publishedSublayerTypesShareValidRequest
#print axioms Statements.Surface.publishedClassIsTheSample
#print axioms Statements.Surface.publishedWeightsAreFew
#print axioms Statements.Surface.sharedCommitmentsHaveOneCommitKey
#print axioms Statements.Surface.commitmentFixesCommitKeyLabel
#print axioms Statements.Surface.publishedArgumentsMeetOlderNotion
#print axioms Statements.Surface.publishedExactScoresMeetFirstNotion
#print axioms Statements.Surface.publishedArgumentsAreKnowledgeSound
#print axioms Statements.Surface.publishedArgumentsAreComplete
#print axioms Statements.Surface.publishedArgumentsAreZeroKnowledge
#print axioms Statements.Surface.explicitVerifiersDecideAsCompiled
#print axioms Statements.Surface.publishedKeysPass
#print axioms Statements.Surface.checkAllInSteps
#print axioms Statements.Surface.publishedChecksAreBoundedAndPartsNameSlots
#print axioms Statements.Surface.publishedSlotOpeningIsZeroKnowledge
#print axioms Statements.Surface.publishedBoundEnforcingProversAreZeroKnowledge
#print axioms Statements.Surface.publishedLateSlotOpeningIsZeroKnowledge
#print axioms Statements.Surface.disclosingAndOpeningNeedNoQueries
#print axioms Statements.Surface.missingProofsAreRejected
#print axioms Statements.Surface.restrictedBoundEnforcingProversAreZeroKnowledge
#print axioms Statements.Surface.jointProversAreCompleteAndZeroKnowledge
#print axioms Statements.Surface.publishedSharedWeightsRepresentMembers
#print axioms Statements.Surface.staggeredProversAreCompleteAndZeroKnowledge
#print axioms Statements.Surface.jointProversMayDiscloseLater
#print axioms Statements.Surface.jointProversMayOpenSlots
#print axioms Statements.Surface.batchProversHaveQueryBounds
#print axioms Statements.Surface.onlyRenewalStepsChangeProverStates
#print axioms Statements.Surface.jointAndLinkedUsesExist
#print axioms Statements.Surface.labelsContainVerifierDigests
#print axioms Statements.Surface.linkedProversAreCompleteAndZeroKnowledge
#print axioms Statements.Surface.linkedProversMayDiscloseLater
#print axioms Statements.Surface.linkedProversHideUnderPublishedReference
#print axioms Statements.Surface.linkedProversFindBatchesProvable
#print axioms Statements.Surface.restrictedProversAreCompleteAndZeroKnowledge
#print axioms Statements.Surface.hashInputsMissNoiseInputs
#print axioms Statements.Surface.verifierProgramDecidesAsExplicit
#print axioms Statements.Surface.verifierProgramComparesAsExplicit
#print axioms Statements.Surface.exitCodeTellsPass
#print axioms Statements.Surface.revealedValuesAreBounded
#print axioms Statements.Surface.passingRecordGroupsBoundGaps
#print axioms Statements.Surface.someRecordGroupPasses
#print axioms Statements.Surface.requestSegmentsCover
#print axioms Statements.Surface.publishedWeightsAreInteroperable
#print axioms Statements.Surface.explicitVerifiersAcceptHonestProofs
#print axioms Statements.Surface.sameSimulatorGivesIndistinguishability
#print axioms Statements.Surface.fewInstancesLeakLittle
#print axioms Statements.Surface.secretSeedsPreserveZeroKnowledge
#print axioms Statements.Surface.mixingPreservesZeroKnowledge
#print axioms Statements.Surface.abortingAndPrecomputingPreserveZeroKnowledge
#print axioms Statements.Surface.refusalsPreserveZeroKnowledge
#print axioms Statements.Surface.delayedDisclosurePreservesProofs
#print axioms Statements.Surface.rustVerifierAcceptsNoMore
#print axioms Statements.Surface.rustVerifierComparesNoMore
#print axioms Statements.Surface.verificationSplitsInTwoChecks
#print axioms Statements.Surface.publishedKnowledgeSoundBesideBitsCheck
#print axioms Statements.Surface.publishedChecksCombineByBatchDigest
#print axioms Statements.Surface.publishedCommitProofsAreSoundOnMatrices
#print axioms Statements.Surface.commitmentsAnnouncedInStages
#print axioms Statements.Surface.publishedSlotsBindRequests
#print axioms Statements.Surface.acceptedOutputsAreOneOfFew
#print axioms Statements.Surface.publishedSameWeightsArgumentsAreKnowledgeSound
#print axioms Statements.Surface.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge
#print axioms Statements.Surface.publishedSameWeightsVerifiersAreTheVerifiers
#print axioms Statements.publishedProtocolsExpand
