-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.FastestClassifier.Spec
import Sets.Fastest.Ropes
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.FastestClassifier
#lift spec contents read A M G
theorem filled_eq : spec.inner.filled contents = read := by quick
theorem roping : type_of% (of_roped (R := read) (base := 500000) (by quick) (List.forall_mem_singleton.2 _root_.Fastest.evens)) := of_roped (by quick) (List.forall_mem_singleton.2 _root_.Fastest.evens)
theorem read_eq : spec.inner.resolved contents = read := by rw [Spec.resolved, filled_eq, roping.1]
theorem keyed : read.keyed = .ok () := roping.2.2.1
theorem turns : (spec.inner.filled contents).turnsFound := filled_eq ▸ roping.2.1
theorem plain : spec.readsPlainly contents := Texts.plain (read_eq ▸ (by quick : plainly spec read = true))
theorem model : spec.modelAlone.text.toOption = some M ∧ Dsl.meant (tag ++ M) = some (blank (tag ++ M)) := by quick
theorem whole : spec.text.toOption = some A := of_decide_eq_true (by quick)
theorem offered : read.offered = .ok () := by quick
theorem paired : spec.paired.toOption.isSome ∧ spec.blocks.length ≤ 1 ∧ spec.judging.isNone := by quick
theorem ofSpec (parameters key) : OfSpec ⟨spec, parameters, key, [], contents⟩ A M := ⟨whole, model, turns, plain, paired.1⟩
end Sets.FastestClassifier
