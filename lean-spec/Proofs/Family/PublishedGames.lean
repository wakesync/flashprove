-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PublishedBatches
import Proofs.Family.PublishedFiles
import Proofs.Family.PublishedGamesBridge
import Proofs.Stated.PublishedGames

/-! The theorems of Section 1 and weight interoperability, from their earlier forms. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
open Proofs Proofs.Games2 Statements

theorem Proofs.Games2.decision_eq (P : HolographicProtocol) (layout key C strings) : P.decision layout key C strings = fun (r, client, opening) =>
    layout.any fun p => (decides (P.checkAll C strings.safeguardCommitment r (p, key, { strings with slotString := client }) opening)).evaluate blake2bHash :=
  funext fun (_, _, _) => by cases layout <;> rfl
theorem Bridged.publishedWeightsAreInteroperable : delta% Stated.publishedWeightsAreInteroperable :=
  let ⟨E, E', k⟩ := Bridged.publishedProtocolsBindAndAreSound; ⟨⟨E, E'⟩, (published (k fun _ => none)).2, fun files => (published (k files)).1⟩
theorem Bridged.publishedArgumentsAreKnowledgeSound : delta% Stated.publishedArgumentsAreKnowledgeSound := Bridged.publishedWeightsAreInteroperable.imp fun _ k => k.2
theorem Bridged.publishedArgumentsAreComplete [∀ n : Published, n.Expands] : delta% Stated.publishedArgumentsAreComplete := fun files n =>
  let ⟨a, e, k⟩ := Bridged.publishedProtocolsAreComplete files n
  ⟨a, fun r => let ⟨_, x, m, _⟩ := e r; ⟨_, x, m, rfl⟩, fun _ u => let ⟨b, c, d⟩ := k _ (old_mem u); ⟨bound_old.1 b, fun y => complete_old.1 (c y), d⟩⟩
theorem Bridged.publishedArgumentsAreZeroKnowledge : delta% Stated.publishedArgumentsAreZeroKnowledge := fun files n chosen c =>
  (Bridged.publishedProtocolsHide files n chosen c).imp fun _ k p u steps => zk_of (stateful_old p chosen ▸ k _ (old_mem u) steps) fun _ _ _ => (zk_eq ..).ge
theorem Bridged.explicitVerifiersDecideAsCompiled [∀ n : Published, n.Expands] : delta% Stated.explicitVerifiersDecideAsCompiled := fun files n =>
  (Bridged.publishedVerifiersAreTheVerifiers files n).imp fun _ k => ⟨k.1, fun _ _ _ _ _ _ _ => by rw [decision_eq]; exact k.2 ..⟩
theorem Bridged.publishedClassesAreOfFiles : delta% Stated.publishedClassesAreOfFiles := fun n => by
  obtain ⟨a, ⟨files, values, b, c⟩, d⟩ := Bridged.publishedContentsAreOfFiles n
  refine ⟨a, ⟨files, values, b, c.trans ?_⟩, d⟩
  rw [List.flatMap_def, List.zip, List.map_zipWith]
