-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Spec
import Consts.Texts.Copies
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Hidden128K
#lift spec contents read A M G
theorem read_eq : spec.inner.resolved contents = read := of_decide_eq_true (by quick)
theorem keyed : read.keyed = .ok () := by quick
theorem turns : (spec.inner.filled contents).turnsFound := by quick
theorem plain : spec.readsPlainly contents := Texts.plain (read_eq ▸ (by quick : plainly spec read = true))
theorem model : spec.modelAlone.text.toOption = some M ∧ Dsl.meant (tag ++ M) = some (blank (tag ++ M)) := by quick
theorem whole : spec.text.toOption = some A := of_decide_eq_true (by quick)
theorem offered : read.offered = .ok () := by quick
theorem paired : spec.paired.toOption.isSome ∧ spec.blocks.length ≤ 1 ∧ spec.judging.isNone := by quick
theorem ofSpec (parameters key) : OfSpec ⟨spec, parameters, key, [], contents⟩ A M := ⟨whole, model, turns, plain, paired.1⟩
end Sets.Hidden128K
