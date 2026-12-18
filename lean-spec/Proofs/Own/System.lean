-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.FinalStatements
import Proofs.Own.Extend

open scoped Proofs.Conditions

/-! The compiled system reads tables at its own secrets alone. -/

namespace Proofs.Own
open Statements

attribute [local irreducible] drawSalts withWorkFallback

theorem Same.alone {P : HolographicProtocol} {H : HonestProvers P} {c o s} (k : Same H c o s) : (swap H c o).proveAlone s = H.proveAlone s := by
  have eo p := congrFun k.online p
  have ec₁ : c.1 s.1 = H.modelCommitter s.1 := funext₂ fun ρ ρ' => congrArg (·.1) (congrFun₂ k.committers ρ ρ')
  have ec₂ : c.2 s = H.safeguardCommitter s := funext₂ fun ρ ρ' => congrArg (·.2) (congrFun₂ k.committers ρ ρ')
  funext ρ p r
  simp only [HonestProvers.proveAlone, HonestProvers.commitOutputs, HonestProvers.committers, ec₁, ec₂, eo]

theorem via {P : HolographicProtocol} {H H' : HonestProvers P} {c o w g} (k : Same H c o (w, g)) (e : H' = swap H c o) (n) :
    (compile ⟨P, H', n, g⟩).sampleCommitmentRandomness ≍ (compile ⟨P, H, n, g⟩).sampleCommitmentRandomness ∧
    (compile ⟨P, H', n, g⟩).commit w ≍ (compile ⟨P, H, n, g⟩).commit w ∧ (compile ⟨P, H', n, g⟩).prove w ≍ (compile ⟨P, H, n, g⟩).prove w := by
  subst e
  have ec₁ : c.1 w = H.modelCommitter w := funext₂ fun ρ ρ' => congrArg (·.1) (congrFun₂ k.committers ρ ρ')
  refine ⟨HEq.rfl, heq_of_eq ?_, heq_of_eq ?_⟩
  · simp only [compile, HonestProvers.system, ec₁]
  · simp only [compile, HonestProvers.system, k.alone]

end Proofs.Own
