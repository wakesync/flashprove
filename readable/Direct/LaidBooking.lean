-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layout, as a batch reads it. -/
import Direct.LaidFlat
import Direct.LaidGuard
import Direct.Booking
import Direct.World
namespace Readable
open KL Bridge Model Direct

theorem groups_flat {g : List Axes} {η} (r : InRange η) (p : ∀ n ∈ g.map volume, 0 < n) : In (g.map (index · η)) (tops (g.map volume)) ∧
    KL.flat (tops (g.map volume)) (g.map (index · η)) = index g.flatten η ∧ KL.volume (tops (g.map volume)) = volume g.flatten := by
  induction g with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons A g ih =>
    obtain ⟨a, b, c⟩ := ih fun B m => p B (.tail _ m); have := p _ (.head _)
    refine ⟨.cons (Nat.le_sub_one_of_lt (index_lt r this)) a, ?_⟩
    simp only [tops, List.map_cons, KL.flat, KL.volume_cons, List.flatten_cons, index_append, Direct.volume_append, Nat.sub_add_cancel this] at b c ⊢
    rw [b, c, mul_comm]; exact ⟨rfl, rfl⟩
theorem Spot.sizes_pos {x : Spot} {cards run} (h : x.fits cards run) : ∀ n ∈ x.sizes, 0 < n :=
  (of_decide_eq_true h).1.2 ▸ List.forall_mem_map.2 fun _ _ => KL.volume_pos _
/-- u has, by name, the entries that the safeguards' stack holds. -/
def GuardLays [Outline] (s : Blocks.Rows) (u : String → ℕ → F) : Prop := ∀ (j : ℕ) x, guardOracle[j]? = some x →
  ∀ n < volume x.rows * volume x.columns, u x.name n = s (guardLayout.entry 8 (2 ^ 20) j (volume x.columns) n)
theorem guard_booked [Outline] (fit : guardFits) {s u} (h : GuardLays s u) {j x} {g : List Axes} (e : guardOracle[j]? = some x) (m : spot ⟨.guard, 0, x.name⟩ x (g.map volume) guardLayout j ∈ guardSpots)
    {η} (r : InRange η) : (guardIn s 0 x.name (g.map (index · η)) : F) = u x.name (index g.flatten η) := by
  have f := List.all_eq_true.1 (of_decide_eq_true fit).1.1 _ (List.mem_append_left _ m)
  obtain ⟨a, b, -⟩ := groups_flat r (Spot.sizes_pos f)
  rw [← b, h j x e _ ((KL.flat_lt a).trans_eq (((Spot.size f).trans (mul_one _)).trans (congrArg (· * _) (of_decide_eq_true f).2.2.1.1.symm)))]
  exact (congrArg _ (guard_reads fit (List.mem_append_left _ m) s _ a)).trans (ZMod.coe_valMinAbs _)
/-- **What a batch reads.** named is booked_named. -/
theorem booked_reads [M : Model] (fit : modelFits ∧ guardFits) {w s u} (h : Lays modelOracles w u) (h' : GuardLays s u) {W : Spec.World} (a : W.weights = weightsIn w) (b : W.guard = guardIn s)
    {q} (m : q ∈ booking) (named : q.2.1.kind = .weight → (q.1, q.2.1, q.2.2.map volume) ∈ weightNames) {η} (r : InRange η) :
    (W q.2.1 (q.2.2.map (index · η)) : F) = u q.1 (index q.2.2.flatten η) := by
  by_cases k : q.2.1.kind = .weight
  · suffices p : ∀ q ∈ weightNames, ∀ n ∈ q.2.2, 0 < n by
      obtain ⟨x, y, -⟩ := groups_flat (g := q.2.2) r (p _ (named k))
      rw [← y, ← named_lists fit.1 h (named k) _ x, ← a, Spec.World.weights, ← k]
    have := M.settings.dims.fit; have := M.settings.code.axes
    exact List.forall_mem_cons.2 ⟨by simp; omega, List.forall_mem_cons.2 ⟨by simp; omega, List.forall_mem_flatMap.2 fun i _ => List.forall_mem_map.2 (by simp)⟩⟩
  rcases List.mem_append.1 m with m | m
  · simp only [endBooking, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl; iterate 2 exact absurd rfl k
    · exact (congrArg _ (congrFun (congrFun₂ b ..) _)).trans (guard_booked fit.2 h' (j := 0) rfl (by simp [guardSpots, guardOracle, probe, axis]; exact .inr rfl) r)
    · exact (congrArg _ (congrFun (congrFun₂ b ..) _)).trans (guard_booked fit.2 h' (j := 1) rfl (by simp [guardSpots, guardOracle, state, axis]; exact .inl rfl) r)
  · obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact absurd rfl k
end Readable
