-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open KL KL.Dsl KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec KL.Eval.Int Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
noncomputable def model : Dsl.Model := ⟨.transformer, bare.families.flatMap (·.fields) ++ [("layers", .list layers)], [], []⟩
noncomputable def read : Dsl.Spec := { bare with families := [model] }
noncomputable def numbers : Numbers := ⟨Read.ends fun k => (model.field k).inLayer 48, layers.map reading⟩
#copy numbers
theorem rules : numbers.rules.all (·.1) := by swift
theorem ends : (numbers.ends.fields.forM fun f => Walk.admit false f.1 ((model.field f.1).inLayer 48) f.2) = .ok () := by swift
end Fastest
