-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Ahead
import Proofs.Extra.LiftCourtBench
import Proofs.Extra.LiftRing

/-! Halls with searches and further seats, after given answers. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option maxHeartbeats 2000000
noncomputable section
namespace KL.Final.HallBy
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical Proofs.Blind.Kernel
open Compiler.Joint hiding Seat court
attribute [local irreducible] FlashProve.Compiler.withSalts
variable {G : FloorBy} {J : HallBy G} {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets} {n r : ℕ} {K : Fin r → Star.Stock}

theorem seated_of [Star.At.Given] [Lifetime] {Mode Files : Type} {s : Service (ownFace Mode Files ℕ)} {P told admits copies} (a : Proofs.Blind.Staged s P told admits copies) (b : Proofs.Blind.StagedAt s P told admits copies) :
    Proofs.Blind.Seated s P told admits (copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) :=
  ⟨a.meet, a.turns, fun q le run E => (b.near q le run E).trans (add_le_add le_rfl (by gcongr <;> first | (split <;> norm_num) | norm_num))⟩

theorem close_as {I : Interface} {A B l} {sim : ServiceSimulator I A B} {s leak leak' limits ε} (e : leak = leak') (k : Given.Close l sim s leak limits ε) : Given.Close l sim s leak' limits ε := e ▸ k

variable [Lifetime] {asked : ℕ} {l : QueryLog} (fewer : asked + l.length ≤ 2 ^ 68 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn)
  (room' : (J.redo O).HasRoom) (k : Tied x) (searches : Searches K) (other : Fin n → Chair) (T₀ T : ∀ j, (other j).Tables) (u : Fin n → Stamps) (most : n ≤ 16)
  (renews : ∀ j, (other j).Formed ∧ (other j).Renews ∧ ∀ y, (other j).Quiet y)
include fewer room quiet stands room' k searches most renews
attribute [local irreducible] Given.Close Star.At.Below

theorem court_below (lines y) :
    Given.Close l ((courtProgram Unit K (seatsProgram standIn) fun j => (other j).stampedNode (T₀ j) (u j)).simulatorFrom (l.lookup ·)) (court (J := J.redo O) x Unit K lines other T y u)
      (fun b => PMF.pure (courtTells (J := J.redo O) x Unit other T y u b)) (.all (courtTakes (J := J.redo O) x Unit other T y) Lifetime.turns asked (2 ^ 64))
      (J.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 160 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167) + 4 * Given.stuckAt l) := by
  let _ : Star.At.Given := ⟨l⟩
  have near := (seated_of (staged room quiet stands room' k) (stagedAt room quiet stands room' k)).bench fewer Unit searches other T₀ T u most renews lines y
  rw [add_right_comm] at near
  have := Proofs.Blind.close_of_below (l := l) near
  exact same% this

theorem court_close (lines y t) : let I := courtFace J.seated.Mode Unit (fun j => (other j).Tagged) J.seated.Published ℕ r
    Given.Close (I := I) l ((courtProgram Unit K (seatsProgram (standIn.mark t)) fun j => (other j).stampedNode (T₀ j) (u j)).simulatorFrom (l.lookup ·)) (courtAt x t Unit K lines other T y u)
      (fun b => PMF.pure (courtTagged other x T y b)) (.all (courtTakes (J := J.redo O) x Unit other T y) Lifetime.turns asked (2 ^ 64))
      (J.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 160 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167) + 4 * Given.stuckAt l) := by
  intro I
  have z := court_below (J := J.mark t) (O := O.mark _) (standIn := standIn.mark _) (x := x.mark t) fewer (room.mark _) quiet stands (room'.mark _) k searches other T₀ T u most renews lines y
  exact close_as (congrArg (fun f b => PMF.pure (f b)) (court_tells other (x.mark t) T y u)) (same% z)
end KL.Final.HallBy
