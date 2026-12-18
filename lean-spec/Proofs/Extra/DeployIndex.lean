-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.SharedSites
import Proofs.Extra.DeployRead
import Proofs.Framing.JudgeCosts

open scoped Proofs.Conditions

/-! The indexer of a deployment makes few queries. -/

set_option backward.isDefEq.respectTransparency false
namespace Proofs.Extra.Deploy
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Core.Shared Proofs.Keys

theorem judge_index {I : KeyedIOP ProverDescription} {J : Judge} {x} (e : I.iop = J.iop.under x) (plans : JudgeProverSetup J) (p : J.iop.BatchLayout) (spec) : DB (I.forSpec spec (pure true)).index (2 ^ 54) Any := by
  have one {Secret} {S : Encoding Secret} (k : ∀ J ∈ S.index, Light J) : Costs S.indexer (2 ^ 39) := by
    unfold Encoding.indexer; cases e : S.index; exacts [.pure trivial, costs_index (k _ e) _]
  have a : ∀ I ∈ (J.iop.under x).weights.index, Light I := fun _ m => by obtain ⟨I, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact ((Judged.light J x).1 I e :)
  have b : ∀ I ∈ (J.iop.under x).safeguard.index, Light I := fun _ m => by obtain ⟨I, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact ((Judged.light J x).2.1 I e :)
  have c := (Judged.cheap_under plans x p).indexer
  rw [← e] at a b c
  rw [index_unfolded, pure_bind]
  refine (db_of (Costs.bound (n := 2 ^ 52 + 2 ^ 40) (Q := fun _ => True) ?_)).mono (by norm_num) fun _ => id
  exact Costs.step ⟨c⟩ (by omega) fun _ _ _ _ => (one a).step (by omega) fun _ _ _ _ => (one b).step (by omega) fun _ _ _ _ => .pure trivial

theorem index_few {z : Whole} {r : Reading z} (f : r.Fill) : z.translated.index.toRandomized.QueryBound (2 ^ 60) := by
  have a i : DB ((z.batchProver i).translated.forSpec (z.batchProver i).onTensors (pure true)).index (2 ^ 54) Any := by
    refine Honest.index_few (by exact trivial) ?_ ?_ <;> rw [SeparatedParameters.translated, (r.chose i).tools]
    exacts [string_short _, light_with _ _]
  have b j := judge_index (I := (z.judge j).translated) (congrArg (fun I : KeyedIOP _ => I.iop.under (z.judge j).separators) (r.is j).interpret) (r.setup j) (f.place j) (z.judge j).onTensors
  obtain ⟨-, -, c, d⟩ := r.check_gives
  refine bound_mono (m := z.batchProvers * 2 ^ 54 + (z.judges * 2 ^ 54 + 0)) ?_ (by omega)
  rw [KeyedSystem.index, toRandomized_bind]
  refine At.bound_bind (all_few fun i => (a i).bound) fun | none => trivial | some _ => ?_
  dsimp only
  rw [toRandomized_bind]
  exact At.bound_bind (all_few fun j => (b j).bound) fun _ => trivial

end Proofs.Extra.Deploy
