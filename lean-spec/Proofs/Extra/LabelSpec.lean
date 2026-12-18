-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LabelChecks
import Proofs.Goals.ExtraSpecLabels

open Statements KL KL.Final KL.Bridge Proofs.Core Proofs.Front Proofs.Picked
namespace Proofs.Extra.Labels
attribute [local irreducible] Dsl.readKey Dsl.keyText Dsl.Spec.text Dsl.Spec.guardText Dsl.readBlocks Statements.attachFiles
theorem titles {x : Dsl.Inputs} {T L text} (tie : x.Ties T L text) : (∃ a, Dsl.modelText text = "spec 3\n" ++ a ∧ Dsl.readModel a = .ok x.spec.modelAlone) ∧
    ∃ a, Dsl.guardText text = "spec 3\n" ++ a ∧ (Dsl.readBlocks a).toOption = some x.spec.inner.blocks := by
  have key := Dsl.readKey_keyText (Dsl.ok_of tie.whole.1)
  obtain ⟨-, b, c⟩ := tie.framed; obtain ⟨a, u, -⟩ := (Option.any_eq_true ..).mp b; obtain ⟨a', v, c⟩ := (Option.any_eq_true ..).mp c
  exact ⟨⟨a, (Dsl.modelText_key key).trans (congrArg Dsl.tagged (Dsl.ok_of u)), Dsl.Spec.read_text (Dsl.ok_of u)⟩, a', (Dsl.guardText_key key).trans (congrArg Dsl.tagged (Dsl.ok_of v)), (of_decide_eq_true c).2⟩

theorem _root_.Proved.separatorsFixSpec : delta% Statements.Goal.separatorsFixSpec := by
  refine fun pp => ⟨?_, fun pp' i i' h pass => ?_⟩
  · obtain ⟨-, -, ⟨-, yes, -⟩, -⟩ := check_gives pp.passes
    obtain ⟨s, e, k⟩ := (Option.any_eq_true ..).mp (of_decide_eq_true yes).1.1
    exact ⟨_, s, e, of_decide_eq_true k⟩
  obtain ⟨a, b, H, inj, u, v⟩ := both pass
  obtain ⟨_, x⟩ := a.ties; obtain ⟨_, y⟩ := b.ties
  obtain ⟨⟨m, p, q⟩, g, r, s⟩ := titles x; obtain ⟨⟨m', p', q'⟩, g', r', s'⟩ := titles y
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have k := u.model _ (modelPart_eq a.c.reads); rw [show a.picked.frame = b.picked.frame from e] at k
    cases (String.append_right_inj _).1 (p.symm.trans ((text_only inj k (v.model _ (modelPart_eq b.c.reads))).trans p'))
    exact Except.ok.inj (q.symm.trans q')
  · have k := u.part _ (part_eq a.c.reads); rw [show a.picked.safeguardFrame = b.picked.safeguardFrame from e] at k
    cases (String.append_right_inj _).1 (r.symm.trans ((text_only inj k (v.part _ (part_eq b.c.reads))).trans r'))
    exact Option.some.inj (s.symm.trans s')
  · obtain ⟨-, -, states, -⟩ := described inj u v e
    have text : a.c.spec = b.c.spec := text_only inj (u.whole _ rfl) (Eq.mpr (congrArg (Tie.Names H _) states) (v.whole _ rfl))
    exact Dsl.keyText_one (Dsl.ok_of x.whole.1) (text ▸ Dsl.ok_of y.whole.1)
end Proofs.Extra.Labels
