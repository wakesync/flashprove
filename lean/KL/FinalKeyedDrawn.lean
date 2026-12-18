-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedDrawn.lean: statements 4 and 5 under a key, with drawn routines and with draws from the provider's secret keys. -/
import KL.FinalKeyedServe
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
namespace Keyed.Proof
open Final.Proof
theorem asksOnce {p} [Big p] {S : Spun p} {H W} (first trees) (yes : S.passes) (x) : ((S.dressed H W first trees).service x).AsksAtMost S.toPair.sizes.start S.toPair.batchEffort 0 := by
  have none {α : Type} [Fintype α] [Nonempty α] n : (withSalts (CodeToy.uniform α) trees (2 ^ 35) n).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  have drawn {α β γ : Type} {a : RandomizedOracleAlgorithm α} {d : α → DeterministicOracleAlgorithm β} {f : α → β → γ} {n m} (h : a.QueryBound 0) (k : ∀ y, Few (d y) n Any) (le : n ≤ m) :
      (a.bind fun y => (d y).asExperimentStep.bind fun z => .done (f y z)).QueryBound m := QueryBound.bind' (fun y => ManyProofsKit.qb_bind (n := 0) (few_le (k y) le).queryBound fun _ => by exact trivial) _ h
  have e : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  exact ⟨fun _ => True, drawn (none _) (fun r => Counted.step (Spun.few_start first trees yes first x r) (fun _ _ => done trivial) le_rfl) le_rfl, always_true _, fun ⟨r, _⟩ _ => ⟨fun mode _ =>
    ⟨drawn (none _) (fun tape => Spun.few_proving (Spun.few_start first trees yes mode x r) (of_decide_eq_true yes).2.1 rfl rfl (S.few_string yes) (Spun.few_batch first trees yes mode x r tape _ _)) (show _ + 37 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega),
      always_true _⟩, fun _ _ => ⟨trivial, always_true _⟩⟩⟩
end Keyed.Proof
end KL.Final
