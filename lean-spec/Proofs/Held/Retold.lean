-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Wrapper.Congruence

/-! What a simulator gets at an ask may be put in another form. -/

noncomputable section
namespace Proofs.Held
open Statements Proofs.Wrapper
variable {I : Interface} {A B B' : Type}

theorem retold {S : ServiceSimulator I A B'} (g : B → B') {ask} (same : ∀ σ k a b, ask σ k a b = S.ask σ k a (g b)) {Z leak leak' limits ε}
    (e : ∀ b, leak' b = (leak b).map (Prod.map id g)) (z : ZeroKnowledgeBy ⟨S.State, S.start, S.query, S.batch, ask⟩ Z leak limits ε) : ZeroKnowledgeBy S Z leak' limits ε := fun run => by
  have w : Worlds (S.world leak' run.batchCount) (ServiceSimulator.world ⟨S.State, S.start, S.query, S.batch, ask⟩ leak run.batchCount) limits fun _ s t => s = (t.1, t.2.map g) := by
    refine ⟨Lift.maps fun _ => ⟨rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_⟩
    · rintro _ _ t i rfl; exact Lift.maps fun _ => ⟨rfl, rfl⟩
    · rintro _ _ t b rfl - -
      simp only [ServiceSimulator.world, e, bind_is, pure_is, PMF.bind_map]
      exact Lift.same fun _ => Lift.same fun _ => Lift.pure ⟨rfl, by simp⟩
    · rintro _ _ t k a rfl -
      simp only [ServiceSimulator.world, List.getElem?_map, same]
      cases t.2[k]?
      exacts [Lift.pure ⟨rfl, rfl⟩, Lift.maps fun _ => ⟨rfl, rfl⟩]
  have := z run
  dsimp only at this ⊢
  rwa [w.experiment run]

end Proofs.Held
