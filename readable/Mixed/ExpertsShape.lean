-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of the half with several experts stand for the variables of KL.Bf16.Mix.Experts. -/
import Dyadic.Norm
import Protocol.Mixed.Experts
set_option linter.unusedSimpArgs false
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Model Model Readable.Mixed
open KL.Bf16.Mix (Experts)
instance : Names Mixed.turns ["turn0", "turn1", "turn2"] := by unfold Mixed.turns; exact names_ofD
instance : Names (Mixed.turns.take 2) ["turn0", "turn1"] := by unfold Mixed.turns; exact names_ofD
instance : Names (Mixed.turns.drop 2) ["turn2"] := by unfold Mixed.turns; exact names_ofD
instance : Stands Experts.lap (Mixed.turns.take 2) 147 := ⟨rfl, by decide⟩
instance : Stands Experts.turn (Mixed.turns.drop 2) 148 := ⟨rfl, by decide⟩
variable [M : Mixed]
abbrev several : Experts := M.sizes.experts
/-- The seats of scores and ranks, and a second axis of picks. -/
def places : Axes := splitAxis "place" (Readable.volume pool) [4, 32]
def routed : Axes := places.take 2 ++ [axis "seat2" 32]
def earlierPick := axis "earlier" pick.size
instance : Name Mixed.member "member" := ⟨rfl, rfl, rfl⟩
instance : Name pick "pick" := ⟨rfl, rfl, rfl⟩
instance : Name earlierPick "earlier" := ⟨rfl, rfl, rfl⟩
instance : Names pool ["keeper", "member"] := by unfold pool; infer_instance
instance : Names (pool.take 1) ["keeper"] := inferInstanceAs (Names [axis "keeper" _] _)
instance : Names places ["place0", "place1", "place2"] := by unfold places; exact names_ofD
instance : Names (places.take 2) ["place0", "place1"] := by unfold places; exact names_ofD
instance : Names routed ["place0", "place1", "seat2"] := inferInstanceAs (Names (places.take 2 ++ [axis "seat2" 32]) (["place0", "place1"] ++ ["seat2"]))
instance : Names latent ["l0", "l1", "l2", "l3"] := by unfold latent; exact names_ofD
instance : Names pickedNeurons ["a0", "a1", "a2"] := by unfold pickedNeurons; exact names_ofD
instance : Names sharedNeurons ["s0", "s1", "s2", "s3"] := by unfold sharedNeurons; exact names_ofD
instance : Names (sharedNeurons.take 3) ["s0", "s1", "s2"] := by unfold sharedNeurons; exact names_ofD
instance : Names (sharedNeurons.drop 3) ["s3"] := by unfold sharedNeurons; exact names_ofD
class Manifold : Prop where
  (ok : several.ok) (pool : 128 ∣ M.sizes.pool)
variable [S : Short] [E : Manifold]
theorem volume_held {a : Axis} (h : a.size = M.cards) : Readable.volume [a, Mixed.member] = M.sizes.pool := by
  have : M.cards ∣ M.sizes.pool := S.cards ▸ (show 8 ∣ 128 by decide).trans E.pool
  simpa [h, Mixed.member, axis] using Nat.mul_div_cancel' this
theorem volume_pool : Readable.volume pool = M.sizes.pool := volume_held rfl
theorem pool_pos : 0 < M.sizes.pool := E.ok.1.1.trans_le E.ok.1.2.1
instance : Stands several.member pool 140 := ⟨rfl, volume_pool.trans (Nat.sub_add_cancel pool_pos).symm⟩
instance : Stands several.member [owner, Mixed.member] 140 := ⟨rfl, (volume_held rfl).trans (Nat.sub_add_cancel pool_pos).symm⟩
theorem seat_top : several.seat.top = several.member.top := by
  have := E.pool; simp only [Experts.seat_top, Experts.member_top, Bf16.Mix.Sizes.experts]; omega
instance : Stands several.seat places 141 := ⟨rfl, by rw [places, volume_splitAxis (by simp), seat_top]; exact Stands.size⟩
theorem sizes_routed : sizes places = sizes routed := by
  have : 32 ∣ Readable.volume pool := volume_pool ▸ (show 32 ∣ 128 by decide).trans E.pool
  simp [routed, places, splitAxis, sizes, axis, largestDivisor_eq this]
instance : Stands several.seat routed 141 := ⟨rfl, (congrArg List.prod sizes_routed).symm.trans (Stands.size (A := places))⟩
instance : Stands several.pick [pick] 142 := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel E.ok.1.1).symm⟩
instance : Stands several.before [earlierPick] 143 := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel E.ok.1.1).symm⟩
instance : Stands several.entry latent 144 := stands_split E.ok.2.1.1
instance : Stands several.neuron pickedNeurons 145 := stands_split E.ok.2.2.1.1
theorem inch_size : Readable.volume (sharedNeurons.drop 3) = 32 :=
  (mul_one _).trans (largestDivisor_eq (Nat.dvd_of_mod_eq_zero E.ok.2.2.2.2.2))
instance : Stands Experts.inch (sharedNeurons.drop 3) 149 := ⟨rfl, inch_size⟩
instance : Stands several.band (sharedNeurons.take 3) 146 := ⟨rfl, by
  have v : Readable.volume sharedNeurons = M.sizes.shared := volume_splitAxis (by simp)
  rw [← List.take_append_drop 3 sharedNeurons, volume_append, inch_size] at v
  have := E.ok.2.2.2; simp only [Experts.band_top, Bf16.Mix.Sizes.experts] at *; omega⟩
end Readable.Direct.Dy
