-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Picked

open scoped Proofs.Conditions

/-! Every start has one value for each commitment, and ties that pass. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)

theorem fixed_well {n} {V : Installation n} [V.Total] (consistent : V.Consistent) (c S y M h) :
    ∀ a ∈ ((fixedInner V c S y M).start.run h).support, Well V h a.2.1.1 a.2.1.2.1 := by
  obtain ⟨Z, fill⟩ := seating_exists V c consistent y
  obtain ⟨x, holds⟩ := (Z.markAt h).holds_exists V.cells rfl y fill
  intro a m
  rw [Seating.run_seats] at m
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨shared, drawn, a, m, f, -, rfl⟩ := m
  obtain ⟨ν, drawn, shares⟩ := (Seating.draws (Z := Z.markAt h) h rfl _ (ruledHash h)).left drawn
  obtain ⟨b, -, k⟩ := (Seating.seats_coupled holds h (Z.marked h) shares drawn).left m
  exact k.well

theorem picked_well {S} (R : InstallationRule S) [∀ x, (R.pick x).Total] (y c h) : ∀ a ∈ ((pickedInner R y c).start.run h).support,
    R.values a.2.1 = a.2.1.1 ∧ Well (R.pick a.2.1.1) h a.2.1.2.1 a.2.1.2.2.1 := by
  choose Z fill using fun x => seating_exists (R.pick x) (c.cast (R.choices x)) (R.consistent x) (y.each x)
  let Z' x := (Z x).markAt h
  choose X holds using fun x => (Z' x).holds_exists (longest R) (same_leaves Z' x) (y.each x) (fill x)
  obtain ⟨B⟩ := stocks_exist (y.collections R.usual)
  intro a m
  obtain ⟨b, -, s, t, _, rfl, k, e⟩ := (picked_coupled (Z := Z') (most := 0) (X := X) holds B h fun x => (Z x).marked h).left m
  exact ⟨e, k.well⟩

end Proofs.Joint
