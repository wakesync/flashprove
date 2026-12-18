-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.LateSites
import Proofs.Bridge.UnderReference
/-! Requests under a reference commitment, where commitments to weights are named with the proofs. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
open Statements
namespace Statements.Bridge
variable {j : ℕ} {T : Fin j → ExplicitSameWeights} {P : Fin j → HolographicProtocol} {s : Fin j → KL.Dsl.Spec} {X : Fin j → Commitment → Trace → Option KL.Eval.LanguageModel} {E' : Fin j → Commitment → Trace → Option KL.Eval.ConstraintSet}
attribute [local irreducible] Prob decides ExplicitSameWeights.accepts Surface.ExplicitSameWeights.accepts HolographicProtocol.checkAll Surface.HolographicIOP.checkAll in
theorem late_new {ε} (z : Proofs.Family.LateGames T P s X E' ε) : Surface.ExplicitSameWeights.IsKnowledgeSoundForLateCommitments (T · |>.slim) (P · |>.slim) s X E' fun a b k => ε (a + b) k := fun tC tP k A => by
  let m (C₀ : Commitment) (C' : Fin j → Commitment) : (Σ i, Commitment × ((T i).slim.Proof ⊕ ProofRequest × (P i).slim.Proof × Surface.SlotProof)) → Σ i, Commitment × (((T i).iop.BatchLayout × ProofRequest × ProofStrings × Bytes) ⊕ ProofRequest × (P i).Proof × Bytes)
    | ⟨i, C, .inl π⟩ => ⟨i, C, .inl ((T i).oldProof (π.old C₀))⟩
    | ⟨i, C, .inr (r, π, y)⟩ => ⟨i, C, .inr (r, oldProof (π.old (C' i) y.1), y.2)⟩
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (z tC tP k ⟨(fun y => (y.1, ⟨(A.secondStage y.2).1.old (m y.1.1 y.1.2), (bound_old _).2 (A.secondStage y.2).2⟩)) <$> (A.firstStage ()).1, (Proofs.Games.queryBound_map ..).2 (A.firstStage ()).2⟩)
  simp only [trace_map, bind_map_left]
  refine bind_congr fun (((C₀, C'), st), tr) => ?_
  simp only [Prod.map, id, run_old, bind_map_left]
  congr 1
  · congr 1; funext ⟨i, C, x⟩; rcases x with π | ⟨r, π, a, o⟩
    exacts [accepts_eq .., congrArg decides (checkAll_slim ..)]
  funext l
  refine congrArg pure (propext ⟨fun ⟨i, C, π₀, r, rest, a, b, c⟩ => ⟨i, C, _, r, _, List.mem_map_of_mem (f := Prod.map (m C₀ C') id) a, List.mem_map_of_mem (f := Prod.map (m C₀ C') id) b, c⟩, fun ⟨i, C, π₀, r, rest, a, b, c⟩ => ?_⟩)
  obtain ⟨⟨⟨_, D, π | π⟩, _⟩, a, ⟨⟩⟩ := List.mem_map.1 a
  obtain ⟨⟨⟨_, D, π' | ⟨r', π', y⟩⟩, _⟩, b, ⟨⟩⟩ := List.mem_map.1 b
  exact ⟨_, _, _, _, _, a, b, c⟩
end Statements.Bridge
