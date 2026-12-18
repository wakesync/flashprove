-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Compiler
import Proofs.Bridge.Stated.CommitKeys
import Proofs.Stated.PublishedGamesSlots
import Proofs.Core.Slot
/-! A commitment fixes its label, in both forms. -/
namespace Statements.Bridge
theorem passes_as {A} (S : Encoding A) (r : Surface.Role) {h C head} : (∃ l s key π, ((S.as r).checkProof l s key (C, head) π).Passes h) ↔ ∃ l draw key π, (S.verify r.flag l draw key (C, head) π).evaluate h = true := by
  simp only [checkProof_as]
  refine exists_congr fun l => ⟨fun ⟨s, key, π, k⟩ => ⟨pure s, key, π, k⟩, fun ⟨d, key, π, k⟩ => ⟨d.evaluate (ruledHash h), key, π, ?_⟩⟩
  simp only [Encoding.verify, Check.Passes, decides, evaluate_workRuled, OptionT.run_bind, Option.elimM, DeterministicAlgorithm.evaluate_bind, OptionT.run_monadLift, monadLift_self, map_eq_pure_bind, DeterministicAlgorithm.evaluate_pure, Option.elim_some] at k ⊢
  exact k
theorem label_new (k : Stated.commitmentFixesCommitKeyLabel) : Surface.New.commitmentFixesCommitKeyLabel := fun {r r' _ _} S S' h C a b u v =>
  k S.old S'.old h C a b ⟨_, (passes_as S.old r).1 u⟩ ⟨_, (passes_as S'.old r').1 v⟩
theorem label_old (k : Surface.New.commitmentFixesCommitKeyLabel) : Stated.commitmentFixesCommitKeyLabel := fun S S' h C a b ⟨o, u⟩ ⟨o', v⟩ => by
  obtain ⟨r, rfl⟩ : ∃ r : Surface.Role, o = r.flag := by cases o; exacts [⟨.weights, rfl⟩, ⟨.safeguard, rfl⟩]
  obtain ⟨r', rfl⟩ : ∃ r : Surface.Role, o' = r.flag := by cases o'; exacts [⟨.weights, rfl⟩, ⟨.safeguard, rfl⟩]
  exact k (S.as r) (S'.as r') h C a b ((passes_as S r).2 u) ((passes_as S' r').2 v)
end Statements.Bridge
