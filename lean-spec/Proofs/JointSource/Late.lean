-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.JointSource.Court
/-! The simulators of halls and courts can show files later, as in KL/FinalShownMore. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
open scoped ENNReal Classical
namespace KL.Final.HallBy
open KL.Klv KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Compiler.Joint (Who who)
variable {G : FloorBy} {J : HallBy G} (standIn : J.Secrets)

theorem few_slots (s : Chair) (T made room) : ((s.stampedTroupe T made).room room).slots ≤ 2 ^ 26 := (((s.steady T).1.1.one.small.2 room).1.1.2 :).trans (by norm_num)

def seatsOpening : Opening (seatsProgram standIn).simulator Unit Bool := Later.begun (Later.sites (J.fleet.sites standIn.held)) _
def seatsGood : Later.Good (seatsOpening standIn) fun m _ c => m.2.map fun _ => (c, List.range c.length) :=
  .begun (Afterwards.fleet J.fleet standIn.held fun i : Fin J.n => few_slots (J.seat i) (J.tables i) _)

variable {n r} (K : Fin r → Star.Stock) (other : Fin n → Chair) (T : ∀ j, (other j).Tables) (u : Fin n → Stamps)

def memberOpening : ∀ w, Opening (Compiler.Joint.memberProgram Unit (seatsProgram standIn) (fun j => (other j).stampedNode (T j) (u j)) w).simulator Unit Bool
  | .first => Later.begun (seatsOpening standIn) _ | .board => Later.begun (Later.board _) _ | .other j => Later.begun (Later.program ((other j).stampedNode (T j) (u j))) _
def courtOpening : Opening (Compiler.Joint.courtProgram Unit K (seatsProgram standIn) fun j => (other j).stampedNode (T j) (u j)).simulator Unit Bool :=
  Later.begun (Later.all fun i => memberOpening standIn other T u (who i)) _
variable (J) in
def passes : ∀ w : Who n, w.Turn J.seated.Mode Unit (fun j => (other j).Tagged) → Unit → List Bool → Option (List Bool × List ℕ)
  | .first => fun m _ c => m.2.map fun _ => (c, List.range c.length) | .board => fun _ _ _ => none | .other _ => fun m _ c => m.map fun _ => (c, List.range c.length)

end KL.Final.HallBy
