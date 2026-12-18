-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Committed entries are small, by the model's format. -/
import Floats.Small
import Mixed.Booking
namespace Readable.Mixed
open KL Direct List Model Bfloat
variable [M : Mixed] {X : Bf16.Whole} (frame : X.Z = M.frame) (lines : X.ends.lines = volume embeddingLines) (all : M.frame.mix = [] ∧ M.cards = 8)
include frame lines all
theorem named_small {T} (F : (M.sizes.laid M.frame).Format X T) : ∀ q ∈ Bfloat.weightNames kinds more, ∀ is, In is (tops q.2.2.dropLast) → ∀ l < 4,
    |T q.2.1.layer q.2.1.key (is ++ [l])| ≤ 2 ^ 71 := by
  rw [Bf16.Mix.Sizes.laid, if_pos all.1] at F
  have old := Bfloat.named_small frame lines (Bf16.Mix.Core.Format.frame F)
  have sets := (forall_mem_append.1 F.1).2
  refine forall_mem_append.2 ⟨?_, forall_mem_flatMap.2 fun i h => forall_mem_map.2 (forall_mem_append.2 ⟨fun s m => ?_, fun s m is j l lt => ?_⟩)⟩
  · rw [map_append]; refine forall_mem_append.2 ⟨fun q m => old q (mem_append_left _ (by rwa [append_nil])), forall_mem_singleton.2 fun is j l lt => ?_⟩
    refine limb_small (sets _ (.head _)) rfl ?_ lt
    simpa [tops, Bf16.Mix.bitsOf, Bf16.Mix.Sizes.bits, top_each, tenants, axis, roundUp, ceilDiv, all.2, layers] using j
  · exact old _ (Bfloat.named_layer (mem_range.1 h) (mem_append_left _ m))
  · replace sets q m := sets q (.tail _ (mem_flatMap.2 ⟨i, h, m⟩))
    replace j : In is (s.2.map (·.top)) := by simpa [tops] using j
    rcases m with _ | ⟨_, m⟩; · exact limb_small (sets _ (.head _)) rfl j lt
    obtain ⟨P, a, b⟩ := mem_flatMap.1 m
    refine limb_small (sets _ (.tail _ (mem_flatMap.2 ⟨P, a, mem_map_of_mem b⟩))) ((all_eq_true (p := (loose ·.2))).1 ?_ s m) j lt
    rfl
omit frame lines all in
theorem bits_iff {q y} {j : ℕ} (m : q ∈ stock) (h : q.1[j]? = some y) : y.bits = 0 ↔ q.2.stack = 0 := by
  rcases m with _ | ⟨_, m⟩
  · rcases j with _ | _ | _ <;> cases h <;> simp [guard_stack]
  refine iff_of_true ?_ (layout_stack _ (of_mem_zip m).2)
  have : ∀ x ∈ matrices, x.1.bits = 0 := by simp [matrices, Bfloat.matrices, Bfloat.small]
  refine (?_ : ∀ o ∈ oracles.map (·.2), ∀ y ∈ o, y.bits = 0) _ (of_mem_zip m).1 y (mem_of_getElem? h)
  simp +contextual only [oracles, Bfloat.oracles, tenants, map_cons, map_append, map_map, forall_mem_cons, forall_mem_append, forall_mem_map, forall_mem_flatMap,
    Function.comp_def, mem_filter, and_imp, Bfloat.small, this, implies_true, and_self, not_mem_nil, false_imp_iff, map_nil]
theorem stocked_small (fit : Fit ∧ guardFits) {w g q j y l} (F : (M.sizes.laid M.frame).Format X (weightsIn w)) (m : q ∈ stock) (z : q.2.stack = 0)
    (h : q.1[j]? = some y) (n) (four : l < 4) : |(stocked w g q [j, n, l]).valMinAbs| ≤ 2 ^ 71 := by
  rw [stocked, held_units.1, (cutOff_eq fit m h).2, if_pos z, Direct.volume_append]
  split_ifs with lt; swap; · simp
  rcases m with _ | ⟨_, m⟩; · cases z
  obtain ⟨i, o, a, d, c⟩ := stock_at m; obtain ⟨-, _, _, u⟩ := rows_cut fit.1 a (d ▸ h :) c
  obtain ⟨v, r⟩ := limbs_read fit.1 a (d ▸ h :) c u; obtain ⟨s, t⟩ := Run.flat_unflat (v ▸ lt :)
  rw [← t, ← d, ← r w _ s l four, weightsIn, Bridge.tensors, ZMod.coe_valMinAbs]
  exact named_small frame lines all F _ u _ (by simpa using s) l four
end Readable.Mixed
