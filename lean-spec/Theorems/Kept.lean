-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axioms under the theorems on descriptions that klv checks and keeps. -/
import Theorems.ArgumentCalls
import Theorems.Batches
import Theorems.Code.CommitAndProve
import Theorems.Code.PreprocessingCopy
import Theorems.CoreBite
import Theorems.CoreCommit
import Theorems.CoreCompleteKept
import Theorems.CoreRequests
import Theorems.CoreScales
import Theorems.CoreSpec
import Theorems.CoreTools
import Theorems.Corollaries
import Theorems.EvalLossesKept
import Theorems.EvalPublic
import Theorems.ExtraBlocks
import Theorems.ExtraCallSlots
import Theorems.ExtraCalls
import Theorems.ExtraComparisons
import Theorems.ExtraCountingLong
import Theorems.ExtraDecoding
import Theorems.ExtraDecodingRulesKept
import Theorems.ExtraDeploymentsLater
import Theorems.ExtraFewReplies
import Theorems.ExtraGroups
import Theorems.ExtraHiding
import Theorems.ExtraIdle
import Theorems.ExtraJudgeChecks
import Theorems.ExtraJudges
import Theorems.ExtraKinds
import Theorems.ExtraLabels
import Theorems.ExtraLabelsShared
import Theorems.ExtraLateStarts
import Theorems.ExtraLater
import Theorems.ExtraLong
import Theorems.ExtraMasters
import Theorems.ExtraMembers
import Theorems.ExtraNames
import Theorems.ExtraPieces
import Theorems.ExtraPublished
import Theorems.ExtraRunning
import Theorems.ExtraScores
import Theorems.ExtraSharper
import Theorems.ExtraShownLater
import Theorems.ExtraSlots
import Theorems.ExtraSlotsIdle
import Theorems.ExtraSlotsLater
import Theorems.ExtraSlotsTogether
import Theorems.ExtraSpecLabels
import Theorems.ExtraSystemExists
import Theorems.ExtraTesting
import Theorems.ExtraTogether
import Theorems.ExtraUnchecked
import Theorems.FewWeights
import Theorems.Headline
import Theorems.JudgedSpecs
import Theorems.ManyProofs
import Theorems.SharedBatches
import Theorems.CoreComplete
import Theorems.EvalLosses
import Theorems.EvalMembers
import Theorems.EvalSamples
import Theorems.EvalStructure
import Theorems.EvalTables
import Theorems.ExtraDecodingRules
#print axioms Statements.executableRunsFlashProve
#print axioms Statements.executableRunsJudgedArgument
#print axioms Statements.batchesFollowShapes
#print axioms Statements.batchProversAreComplete
#print axioms Statements.batchProversHideOthers
#print axioms Statements.commitAndProveAsInImplementation
#print axioms Statements.nonMembersHaveMatrices
#print axioms Statements.commitProofsRejectNonSecrets
#print axioms Statements.indexerMakesKeys
#print axioms Statements.executableIsTheVerifier
#print axioms Statements.fewQueries
#print axioms Statements.requestsExistAtEachLength
#print axioms Statements.scalesArePrivateAsWritten
#print axioms Statements.iopMatchesSpec
#print axioms Statements.canonicalTextFixesSpec
#print axioms Statements.specToolsAreRight
#print axioms Statements.executableAcceptsHonestProofs
#print axioms Statements.scanDecays
#print axioms Statements.publicNumbersAreNear
#print axioms Statements.blocksHaveSecrets
#print axioms Statements.cachedCallsCheckSlots
#print axioms Statements.cachedCallsAreTheVerifier
#print axioms Statements.printedSpecIsTheSpec
#print axioms Statements.cachingImpliesValidity
#print axioms Statements.variantPassesAlone
#print axioms Statements.exitCodeTellsPass
#print axioms Statements.flashProveIsCommitAndProve
#print axioms Statements.exactScoresInFirstVersionNotion
#print axioms Statements.extendedBoundEnforcingProversAreCompleteAndHide
#print axioms Statements.scoresAreSoundAlone
#print axioms Statements.revealedValuesAreFew
#print axioms Statements.systemsDiscloseLater
#print axioms Statements.acceptedOutputIsOneOfFew
#print axioms Statements.soundChecksAcceptOneOfFew
#print axioms Statements.passingGroupsHaveSmallGaps
#print axioms Statements.someGroupPassesTheTest
#print axioms Statements.proversAreIndistinguishable
#print axioms Statements.disclosingNeedsNoQueries
#print axioms Statements.judgeIopMatchesSpec
#print axioms Statements.checkedSpecsAreJudged
#print axioms Statements.judgedRequestsAreSound
#print axioms Statements.judgesAreCompleteAndHide
#print axioms Statements.executableJudgeCallsAreRight
#print axioms Statements.sublayerKindsHaveSecrets
#print axioms Statements.digestFixesLabel
#print axioms Statements.separatorsFixVerifiers
#print axioms Statements.separatorsCanAgree
#print axioms Statements.staggeredBatchProversAreCompleteAndHide
#print axioms Statements.boundEnforcingProversAreComplete
#print axioms Statements.boundEnforcingProversHide
#print axioms Statements.extendedBatchProversAreCompleteAndHide
#print axioms Statements.extendedProversExist
#print axioms Statements.sameWeightsProofsAreSound
#print axioms Statements.sameWeightsExecutableIsTheVerifier
#print axioms Statements.sameWeightsProofsAreCompleteAndHide
#print axioms Statements.batchProversCommitAllMembers
#print axioms Statements.checksJoinedByBatchDigest
#print axioms Statements.piecesCoverTexts
#print axioms Statements.publishedReferencesKeepRunsAndHide
#print axioms Statements.secretSeedsPreserveGuarantees
#print axioms Statements.mixingPreservesGuarantees
#print axioms Statements.abortingAndPrecomputingPreserveGuarantees
#print axioms Statements.specifiedProversCanPrecompute
#print axioms Statements.instancesTellLittle
#print axioms Statements.fixedParametersBindAndAreSound
#print axioms Statements.digestsInStages
#print axioms Statements.acceptedRequestsAreWellFormedAndBound
#print axioms Statements.batchProversHideAtAnyQueries
#print axioms Statements.batchProversDiscloseLater
#print axioms Statements.soundBesideBitsCheck
#print axioms Statements.executableChecksSlots
#print axioms Statements.batchProversOpenSlots
#print axioms Statements.sharedBatchProversOpenSlots
#print axioms Statements.openingNeedsNoQueries
#print axioms Statements.boundEnforcingProversOpenSlots
#print axioms Statements.systemsOpenSlots
#print axioms Statements.separatorsFixSpec
#print axioms Statements.passingDescriptionsFormASystem
#print axioms Statements.refusedRequestsGetNoProof
#print axioms Statements.systemsAreCompleteAndHide
#print axioms Statements.systemProversExist
#print axioms Statements.proversHideUnderAnySeparators
#print axioms Statements.weightsAreFew
#print axioms Statements.flashProveBindsAndIsSound
#print axioms Statements.flashProveIsComplete
#print axioms Statements.secretsAreMembers
#print axioms Statements.readersReadParts
#print axioms Statements.separatorsArePublished
#print axioms Statements.flashProveHides
#print axioms Statements.oneCommitKey
#print axioms Statements.judgedSpecsBindAndAreSound
#print axioms Statements.judgedSpecsAreCompleteAndHide
#print axioms Statements.requestInTwoChecks
#print axioms Statements.preprocessingAsInImplementation
#print axioms Statements.sharedBatchProversAreCompleteAndHide
#print axioms Statements.hybridTablesAreNear
#print axioms Statements.unboundedScoreIsValid
#print axioms Statements.strictestScoreExists
#print axioms Statements.bf16TablesAreNear
#print axioms Statements.membersLoseLittle
#print axioms Statements.unusedTokensHaveLowLogits
#print axioms Statements.thresholdBoundsGaps
#print axioms Statements.anglesAreRotations
#print axioms Statements.evaluationIsCausal
#print axioms Statements.permissiveSeedsAreRare
#print axioms Statements.checkAllInSteps
#print axioms Statements.flatLogitsPassAll
#print axioms Statements.softmaxLosesLittle
#print axioms Statements.maverickFits
#print axioms Statements.blockwiseSoftmaxLosesLittle
#print axioms Statements.integerTablesAreNear
#print axioms Statements.codedRowsAreNearLinear
#print axioms Statements.exactScoreGivesModelOutput
