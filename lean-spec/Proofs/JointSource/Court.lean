-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.JointSource.Seats
/-! With the board, searches and other seats. The proofs follow KL/FinalJointJudge. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts
open Compiler.Joint (Who who)
namespace Chair
variable (s : Chair) (T : s.Tables) (x : s.Secrets)
theorem few_links (renews : s.Renews) : s.budget.links ≤ 2 ^ 15 := by
  cases s with
  | sealed => exact renews.2.1
  | judge _ _ _ r => exact r.2.2.1
end Chair
namespace HallBy
open Compiler.Joint hiding Seat court
variable {G : FloorBy} {J : HallBy G} {x standIn : J.Secrets} (Note : Type) {n r} {K : Fin r → Star.Stock}
variable (x standIn) in
set_option maxHeartbeats 1600000 in
theorem tells_eq : (fun i => ((sites x standIn).node i).tells (x.held i)) = fun i => (J.node i).tells (x.held i) :=
  funext₂ fun _ => fun | ⟨none, _⟩ | ⟨some _, _⟩ => by computes
abbrev seatsSimulator (standIn : J.Secrets) := (seatsProgram standIn).simulator.extend (Star.same _).remembering
variable (K) in
abbrev courtSimulator (standIn : J.Secrets) (other : Fin n → Chair) (T : ∀ j, (other j).Tables) (u : Fin n → Stamps) :=
  (courtProgram Note K (seatsProgram standIn) fun j => (other j).stampedNode (T j) (u j)).simulator.extend (Star.same _).remembering
end HallBy
end KL.Final
