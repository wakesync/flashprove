-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadVariant.lean: the two variants of a model block in bf16 open one commitment to one network. -/
import KL.ReadTop
namespace KL.Dsl
open Eval Ends
/-- **Short and long read one network**, up to the two fields of a variant. X is any key's frame on these weights. -/
theorem Spec.opened_variant {short long : Spec} {Z n P w} (a : short.walk = .ok (.exact Z n 1 0)) (b : long.walk = .ok (.far Z n 1 0 P)) {X : Bf16.Whole} (z : X.Z = Z) (v : X.ends.vocabulary = 8 * n * 1 * 32)
    (F : X.Format w) (formed : Says.Words.formed X.Z) : ∃ N, short.opened w = some (.bf16 N) ∧ long.opened w = some (.bf16 (Eval.Bf16.variant N long.context .rounded_scores)) := by
  obtain ⟨model, one, -, ⟨-, _, -, ⟨⟩⟩ | ⟨-, k⟩⟩ | k := Spec.walk_ok b; swap; · obtain ⟨_, _, _, ⟨⟩, -⟩ := Spec.framed_ok k
  obtain ⟨G, fit, e⟩ := Model.floats_ok k
  have l : G.long := by by_contra c; rw [Floats.lineup, if_neg c] at e; cases x : G.mix <;> rw [x] at e <;> cases e
  have g : X.Z = G.Z := by rw [Floats.lineup, if_pos l] at e; cases e; exact z
  have bound := (Eval.Bf16.facts fit).2.2.2.1.1 l
  have groups : G.Z.groups := by have h := fit.limits; simp only [Floats.limits, List.forall_mem_cons, decide_eq_true_eq] at h; tauto
  have o := Eval.Bf16.opened (K := ⟨0, 0, 0, 0, 0, 0, 0⟩) (n := 0) (P := P) (w := w) z v
  refine ⟨Eval.Bf16.read X false w, by rw [Spec.opened, a]; exact congrArg (Option.map _) o.1, ?_⟩
  rw [Spec.opened, b, Eval.Bf16.told fit one, Floats.context, if_pos l, ← g, ← Eval.Bf16.read_variant F formed (g ▸ Eval.Bf16.plain_rows fit) (g ▸ bound) (g ▸ groups)]
  exact congrArg (Option.map _) o.2.2
end KL.Dsl
