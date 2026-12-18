-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Verifiers
import Proofs.Bridge.OnceBoxes
import Proofs.Family.PublishedGamesSlots
import Proofs.Family.Expand
import Proofs.Family.PublishedGames
import Proofs.Family.PublishedKeys
import Proofs.Core.InSteps
open Statements Statements.Bridge
theorem Bridge.publishedArgumentsAreKnowledgeSound : delta% Surface.New.publishedArgumentsAreKnowledgeSound :=
  let ⟨X, a, k⟩ := Bridged.publishedWeightsAreInteroperable; ⟨X.new, fun files => let ⟨_, m, o⟩ := refined_iff.1 ⟨a, k files⟩; ⟨fun n => ⟨(o n).1, (o n).2.2.1⟩, m⟩⟩
theorem Bridge.publishedArgumentsAreComplete : delta% Surface.New.publishedArgumentsAreComplete := complete_new Bridge.drawn Bridged.publishedArgumentsAreComplete
theorem Bridge.publishedArgumentsAreZeroKnowledge : delta% Surface.New.publishedArgumentsAreZeroKnowledge := (zeroKnowledge_iff Bridge.drawn).1 Bridged.publishedArgumentsAreZeroKnowledge
theorem Bridge.explicitVerifiersDecideAsCompiled : delta% Surface.New.explicitVerifiersDecideAsCompiled := decide_new Bridged.explicitSlotVerifiersDecideAsCompiled
theorem Bridge.publishedChecksAreBoundedAndPartsNameSlots : delta% Surface.New.publishedChecksAreBoundedAndPartsNameSlots := bounds_new Bridge.drawn Bridged.publishedArgumentsAreComplete Bridged.explicitSlotVerifiersDecideAsCompiled
theorem Bridge.publishedKeysPass : delta% Surface.New.publishedKeysPass := keys_new Bridged.publishedArgumentsAreComplete Bridged.publishedKeysPass
theorem Bridge.checkAllInSteps : delta% Surface.New.checkAllInSteps := inSteps_iff.1 Proved.checkAllInSteps
