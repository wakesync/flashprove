-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.ClaimsAlike
import Proofs.Family.Expand
import Proofs.Family.PublishedBatches
import Proofs.Family.PublishedClaims
import Proofs.Family.PublishedKeys
import Proofs.Family.PublishedGames
import Proofs.Family.PublishedGamesClasses
import Proofs.Family.PublishedRequests
import Proofs.Family.PublishedSample
import Proofs.Family.ClosedSlots
import Proofs.Family.PublishedSlots
/-! The page's theorems on claims. -/
open Statements Statements.Bridge Statements.Surface
theorem Bridge.publishedSecretsAreMembers : delta% New.publishedSecretsAreMembers := members_iff.2 Bridged.publishedSecretsAreMembers
theorem Bridge.publishedRequestsFollowClaims : delta% New.publishedRequestsFollowClaims := follow_of Bridged.publishedRequestsFollowClaims
theorem Bridge.publishedClassesAreOfFiles : delta% New.publishedClassesAreOfFiles := files_of Bridged.publishedClassesAreOfFiles Bridged.publishedRequestsFollowClaims
theorem Bridge.publishedBlocksShareValidRequest : delta% New.publishedBlocksShareValidRequest := blocks_iff.2 Bridged.publishedBlocksShareValidRequest
theorem Bridge.publishedSublayerTypesShareValidRequest : delta% New.publishedSublayerTypesShareValidRequest := sublayers_iff.2 Bridged.publishedSublayerTypesShareValidRequest
theorem Bridge.publishedClassIsTheSample : delta% New.publishedClassIsTheSample := sample_iff.2 Bridged.publishedClassIsTheSample
theorem Bridge.publishedWeightsAreFew : delta% New.publishedWeightsAreFew := few_iff.2 Bridged.publishedWeightsAreFew
