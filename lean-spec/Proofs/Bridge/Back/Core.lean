-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Unlogged
import Proofs.Bridge.OnceBoxes
import Proofs.Bridge.Verifiers
import Proofs.Bridge.Labels
import Proofs.Bridge.Stated.Refined
/-! The earlier statements from those of the page. -/
open Statements Statements.Bridge
theorem Back.publishedWeightsAreInteroperable : Surface.New.publishedWeightsAreInteroperable → Stated.publishedWeightsAreInteroperable := fun ⟨X, k⟩ =>
  have k files := refined_iff.2 (X.new_old.symm ▸ (k files).1 :); ⟨X.old, (k fun _ => none).1, fun files => (k files).2⟩
/-- The rows on commit strings, openings and stable extractors stand in the theorem on interoperability, with the main rows. -/
theorem Back.publishedArgumentsAreKnowledgeSound (k : Surface.New.publishedWeightsAreInteroperable) : Stated.publishedArgumentsAreKnowledgeSound :=
  (Back.publishedWeightsAreInteroperable k).imp fun _ k => k.2
theorem Back.publishedArgumentsAreComplete : Surface.New.publishedArgumentsAreComplete → Surface.New.publishedChecksAreBoundedAndPartsNameSlots → Stated.publishedArgumentsAreComplete := complete_old _root_.Bridge.drawn
theorem Back.publishedArgumentsAreZeroKnowledge : Surface.New.publishedArgumentsAreZeroKnowledge → Stated.publishedArgumentsAreZeroKnowledge := (zeroKnowledge_iff _root_.Bridge.drawn).2
theorem Back.explicitVerifiersDecideAsCompiled : Surface.New.explicitVerifiersDecideAsCompiled → Stated.explicitVerifiersDecideAsCompiled := decide_old _root_.Bridge.unlogged
theorem Back.explicitSlotVerifiersDecideAsCompiled : Surface.New.explicitVerifiersDecideAsCompiled → Surface.New.publishedChecksAreBoundedAndPartsNameSlots → Stated.explicitSlotVerifiersDecideAsCompiled := slots_old _root_.Bridge.unlogged
theorem Back.commitmentFixesCommitKeyLabel : Surface.New.commitmentFixesCommitKeyLabel → Stated.commitmentFixesCommitKeyLabel := label_old
theorem Back.publishedKeysPass : Surface.New.publishedKeysPass → Stated.publishedKeysPass := keys_old
theorem Back.checkAllInSteps : Surface.New.checkAllInSteps → Goal.checkAllInSteps := inSteps_iff.2
