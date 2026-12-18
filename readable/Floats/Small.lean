-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Committed entries are small, by the model's format. -/
import Floats.Booking
import KL.Bf16Once
namespace Readable.Bfloat
open KL Direct List Model
def varsOf : Spec.Ix → List Var | .on vs => vs | _ => []
/-- Indices that take all values. -/
def loose (ixs : List Spec.Ix) : Bool := ixs.all (· matches .on _) ∧ ((ixs.map varsOf).flatten.map (·.name)).Nodup
theorem limb_small {q : Spec.Among} {T is l} (h : q.Holds T) (u : loose q.ixs) (i : In is (q.ixs.map (·.top))) (lt : l < 4) :
    |T q.layer q.key (is ++ [l])| ≤ 2 ^ 71 := by
  obtain ⟨a, b⟩ := of_decide_eq_true u
  have k {α : Type} {f g : _ → α} (e : ∀ vs, f (.on vs) = g (.on vs)) : q.ixs.map f = q.ixs.map g :=
    map_congr_left fun x m => by cases x; exacts [e _, nomatch all_eq_true.1 a _ m]
  obtain ⟨e, ok, rfl⟩ := Readable.exists_groups (l := is) (b.of_map _)
    (in_groups.2 (by rwa [tops, map_map, map_map, k (g := (·.top)) (by exact fun _ => rfl)]))
  obtain ⟨n, x, -, y⟩ := h e ok
  rw [map_map, k (g := Spec.Ix.val e) (by exact fun _ => rfl)]; exact ((congrArg _ (y l lt)).trans_lt (Spec.abs_limbOf x l)).le
variable [M : Bfloat] {X : Bf16.Whole} (frame : X.Z = M.frame) (lines : X.ends.lines = volume embeddingLines)
include frame lines
theorem named_small {T} (F : X.Format T) : ∀ q ∈ weightNames kinds [], ∀ is, In is (tops q.2.2.dropLast) → ∀ l < 4,
    |T q.2.1.layer q.2.1.key (is ++ [l])| ≤ 2 ^ 71 := by
  have k {i s} (h : (X.among i s).Holds T) (u : loose s.2) is (j : In is (s.2.map (·.top))) l (lt : l < 4) :
      |T i s.1 (is ++ [l])| ≤ 2 ^ 71 := by
    unfold Bf16.Whole.among at h; split_ifs at h <;> exact limb_small h u j lt
  refine forall_mem_append.2 ⟨?_, forall_mem_flatMap.2 fun i h => forall_mem_map.2 fun s m is j => ?_⟩
  · have a s m := k (F.last (s := s) m)
    simp only [Bf16.lastShapes, Bf16.Whole.endShapes, cons_append, nil_append, forall_mem_cons, top_each, frame] at a
    simp only [append_nil, map_cons, forall_mem_cons, ← lines]
    exact ⟨a.2.2.1 rfl, a.2.2.2.1 rfl, a.2.2.2.2.1 rfl, a.1 rfl, a.2.1 rfl, nofun⟩
  · refine k (i := i) (F.word (by rw [frame]; exact mem_range.1 h) (by rwa [frame]))
      ((all_eq_true (p := (loose ·.2))).1 ?_ s m) is
      (by simpa [tops] using j)
    unfold kinds Bf16.words Bf16.shapes; split <;> split <;> rfl
theorem matches_exact (cards : X.B.cards = 8) (manner : X.ends.toManner = M.terms.toManner) (pos : 0 < M.frame.width)
    (v : X.ends.vocabulary = M.terms.vocabulary) : Matches X.ends :=
  ⟨cards, congrArg (·.layers + 1) frame, (congrArg (·.width - 1 + 1) frame).trans
    ((Nat.sub_add_cancel pos).trans (volume_splitAxis (by simp)).symm), lines, congrArg (·.test.patterns) manner, manner, v⟩
omit frame lines in
theorem bits_iff {q y} {j : ℕ} (m : q ∈ stock) (h : q.1[j]? = some y) : y.bits = 0 ↔ q.2.stack = 0 := by
  rcases m with _ | ⟨_, m⟩
  · rcases j with _ | _ | _ <;> cases h <;> simp [guard_stack]
  refine iff_of_true ?_ (layout_stack _ (of_mem_zip m).2)
  have : ∀ x ∈ matrices, x.1.bits = 0 := by simp [matrices, small]
  refine (?_ : ∀ o ∈ oracles.map (·.2), ∀ y ∈ o, y.bits = 0) _ (of_mem_zip m).1 y (mem_of_getElem? h)
  simp +contextual only [oracles, map_cons, map_append, map_map, forall_mem_cons, forall_mem_append, forall_mem_map,
    forall_mem_flatMap, Function.comp_def, mem_filter, and_imp, small, this, implies_true, and_self, not_mem_nil,
    false_imp_iff, map_nil]
theorem stocked_small (fit : Fit ∧ guardFits) {w g q j y l} (F : X.Format (weightsIn w)) (m : q ∈ stock) (z : q.2.stack = 0)
    (h : q.1[j]? = some y) (n) (four : l < 4) : |(stocked w g q [j, n, l]).valMinAbs| ≤ 2 ^ 71 := by
  rw [stocked, held_units.1, (cutOff_eq fit m h).2, if_pos z, Direct.volume_append]
  split_ifs with lt; swap; · simp
  rcases m with _ | ⟨_, m⟩; · cases z
  obtain ⟨i, o, a, d, c⟩ := stock_at m; obtain ⟨-, _, _, u⟩ := rows_cut fit.1 a (d ▸ h :) c
  obtain ⟨v, r⟩ := limbs_read fit.1 a (d ▸ h :) c u; obtain ⟨s, t⟩ := Run.flat_unflat (v ▸ lt :)
  rw [← t, ← d, ← r w _ s l four, weightsIn, Bridge.tensors, ZMod.coe_valMinAbs]
  exact named_small frame lines F _ u _ (by simpa using s) l four
end Readable.Bfloat
