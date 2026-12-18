-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowDenseLayer.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowDenseValues
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Allow.DenseEq
open Finset Function KL KL.Spec KL.Ints KL.Sized
open KL.Nemotron hiding Layer cell line
open KL.Llama (Dial turnBits pA cA member position)
open KL.Menu (Mask wide layers)
open Conditions (Everywhere HasBits Unsigned IsSingle NeuronsInRange innerOver productBound HasRadius activationPart ActivationFits SmallCoefficients NormTakes)
open Conditions.Dense (LayerInRange HeadFits AttentionFits NeuronsFit LengthsFit)
variable [ρ : Reach] {w : Tensors} {i : ℕ}
theorem holds_iff {key axes lo hi n} {w : Layer} : Range.Holds ⟨key, axes, lo, hi, n⟩ w ↔ Everywhere (axes.map (·.top + 1)) fun l => lo ≤ w key l ∧ w key l < hi + 1 := by
  simp only [Range.Holds, Conditions.Everywhere, tops, List.forall₂_map_right_iff, Nat.lt_succ_iff, Int.lt_add_one_iff]
theorem ev_nil {P : List ℕ → Prop} : Conditions.Everywhere [] P ↔ P [] := by simp [Conditions.Everywhere]
theorem ev_cons {n s} {P : List ℕ → Prop} : Everywhere (n :: s) P ↔ ∀ x < n, Everywhere s fun l => P (x :: l) :=
  ⟨fun h _ a _ b => h _ (.cons a b), fun h l k => by obtain _ | ⟨a, b⟩ := k; exact h _ a _ b⟩
theorem half_iff {w : Layer} {half} {us : List Var} {g : Var} : (∀ r ∈ @halfRanges Sized.rooms half us g, r.Holds w) ↔ NeuronsInRange w half (us.map (·.top + 1)) (g.top + 1) := by
  simp only [Sized.halfRanges, curveRanges, List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append, List.forall_mem_cons, holds_iff, NeuronsInRange, HasBits, Unsigned, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  norm_num; tauto
def LayerInRange' (w : Layer) : Prop :=
  (∀ x ∈ [("q", 8, [16, 32, 2, 64, 3, 8192]), ("k", 8, [32, 2, 64, 3, 8192]), ("v", 8, [32, 2, 64, 3, 8192]), ("o", 10, [8192, 16, 32, 2, 64]), ("router", 16, [512, 8192])], HasBits x.2.1 x.2.2 (w x.1)) ∧
  ∀ x ∈ [("q", 16, [16, 32, 64]), ("k", 16, [32, 64]), ("o", 44, [16, 32]), ("q_reach", 40, [16, 32]), ("k_reach", 40, [32]), ("q_length", 22, [16, 32]), ("k_length", 22, [32])], Unsigned x.2.1 x.2.2 (w ("words/" ++ x.1))
theorem ranges_iff {w : Layer} : (∀ r ∈ @Sized.ranges _ (i + 1) Sized.rooms, r.Holds w) ↔ LayerInRange' w ∧ NeuronsInRange w "" [] 256 ∧ NeuronsInRange w "routed_" [512] 128 := by
  simp only [Sized.ranges, Nat.add_one_ne_zero, if_false, List.forall_mem_append, half_iff, and_assoc]
  refine and_congr ?_ Iff.rfl
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, holds_iff, LayerInRange', HasBits, Unsigned, List.not_mem_nil, false_imp_iff, implies_true, and_true, String.reduceAppend]
  norm_num; tauto
theorem angles_iff {w : Layer} : (∀ r ∈ @Sized.ranges _ 0 Sized.rooms, r.Holds w) ↔ ∀ name ∈ ["words/cos", "words/sin"], HasBits 14 [Conditions.hiddenPositions Reach.long, 64] (w name) := by
  simp only [Sized.ranges, if_true, List.map_cons, List.map_nil, List.forall_mem_cons, holds_iff, HasBits, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rw [Allow.ClassKind.positions_eq, show position.top + 1 = 32 * Reach.spans by have := Reach.is; rw [Llama.position_top]; omega]; norm_num
/-- The plain conditions (KL/CondDense), on tensors whose groups lie as the family has them. -/
def Own (n : ℕ) (C : KL.Ints.Cells) (w : Tensors) : Prop :=
  ((∀ i ≤ n, ∀ x ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56)], IsSingle (w i) x.1 x.2) ∧
  (∀ i < n, LayerInRange (w (i + 1)) ∧ NeuronsInRange (w (i + 1)) "" [] 256 ∧ NeuronsInRange (w (i + 1)) "routed_" [512] 128) ∧
  (∀ name ∈ ["words/cos", "words/sin"], HasBits 14 [Conditions.hiddenPositions Reach.long, 64] (w 0 name)) ∧ ∀ e < 512, w 0 "live/experts" [e] = w 0 "mask/expert0*" [e % 64]) ∧
  (w 0 "mask/ints/family" [0] = 1 → Start w) ∧
  ∀ i < n, w (i + 1) "mask/ints/block" [0] = 1 → let own := range ((denseMask (i + 1)).live w); let routed := range (groupMask.live w)
    AttentionFits C Reach.long w (i + 1) ∧ NeuronsFit w (i + 1) own routed ∧ LengthsFit w (i + 1) own routed
variable [Z : Shape]
def ShortGroup (w : Layer) (half : String) (l : List ℕ) : Prop := ∀ name ∈ ["gate", "up"], ∀ j < 128, innerG gaugeFine (w (half ++ name)) (l ++ [j]) (l ++ [j]) ≤ w "words/inner_cap" [0]
structure LayerOk (w : Tensors) (i : ℕ) (spare top : ℤ) (R : ℕ) : Prop where
  plain : Plain w i spare top R
  firsts : ∀ r ∈ firsts, r.Holds (w i)
  lines : ∀ q ≤ Z.g, ∀ h ≤ Z.h, ∀ p < 2, ∀ k < 64, innerG gaugeFinest (w i "q") [q, h, p, k] [q, h, p, k] ≤ w i "words/cap" [0] ∧
    innerG gaugeFinest (w i "k") [h, p, k] [h, p, k] ≤ w i "words/cap" [0] ∧ innerG gaugeFinest (w i "v") [h, p, k] [h, p, k] ≤ w i "words/cap" [0]
  radii : ∀ q ≤ Z.g, ∀ h ≤ Z.h, HasRadius (headMatrix (w i) "q" [q, h] 0) (w i "words/q_reach" [q, h]) ∧ HasRadius (headMatrix (w i) "k" [h] (w i "first_k")) (w i "words/k_reach" [h])
  own : ∀ g ≤ Z.n, SmallCoefficients (w i) "" g ∧ ActivationFits (w i) "" g ∧ ShortGroup (w i) "" [g]
  routed : ∀ g < R, SmallCoefficients (w i) "routed_" g ∧ (w i "mask/ints/experts" [0] = 1 → ActivationFits (w i) "routed_" g ∧ ∀ e < 512, w 0 "live/experts" [e] = 1 → ShortGroup (w i) "routed_" [e, g])
theorem firsts_iff {w : Layer} : (∀ r ∈ Sized.firsts, r.Holds w) ↔ ∀ h ≤ Z.h, ∀ name ∈ ["first_k", "first_v"], HasBits 23 [2, 64] (w name <| h :: ·) := by
  simp only [Sized.firsts, List.forall_mem_cons, holds_iff, HasBits, List.map_cons, List.map_nil, ev_cons, ev_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true, hA_top, Nat.lt_succ_iff (n := Z.h)]
  exact ⟨fun k h hh => ⟨k.1 h hh, k.2 h hh⟩, fun k => ⟨fun h hh => (k h hh).1, fun h hh => (k h hh).2⟩⟩
def IsSpare (C : KL.Ints.Cells) (spare top : ℤ) : Prop := (∀ a b : ℤ, (∀ x ≤ 2 ^ C.cell * C.units.length, a + 512 * 2 ^ Reach.more * Conditions.cellsValue C (x : ℕ) < b) ↔ a + spare < b) ∧ Conditions.cellsValue C 0 = top
theorem layer_iff {C spare top R} (z : Sizes w R) (s : IsSpare C spare top) :
    AttentionFits C Reach.long w i ∧ NeuronsFit w i (range (Z.n + 1)) (range R) ∧ LengthsFit w i (range (Z.n + 1)) (range R) ↔ LayerOk w i spare top R := by
  simp only [AttentionFits, NeuronsFit, HeadFits, z.c, z.g, z.h, Allow.ClassKind.extra_eq, s.1 _ _, s.2, Nat.lt_add_one_iff (n := Z.h), Nat.lt_add_one_iff (n := Z.g), Nat.lt_add_one_iff (n := Z.n), mem_range, mem_product, String.reduceAppend]
  constructor
  · rintro ⟨⟨a, b, c, d, H⟩, ⟨e, own, routed⟩, l⟩
    have Q q hq h hh := (H h hh).2.2.2 q hq
    exact ⟨⟨a, e, b, c, d, fun q hq h hh k hk => ⟨((Q q hq h hh).1.1 (0, k) (by simp; omega)).2, ((H h hh).1.1 (0, k) (by simp; omega)).2⟩,
      fun q hq h hh => ⟨(Q q hq h hh).1.2.2, (H h hh).1.2.2, (Q q hq h hh).2⟩, l⟩, firsts_iff.2 fun h hh => (H h hh).2.1,
      fun q hq h hh p hp k hk => ⟨((Q q hq h hh).1.1 (p, k) ⟨hp, hk⟩).1, ((H h hh).1.1 (p, k) ⟨hp, hk⟩).1, (H h hh).2.2.1 p hp k hk⟩,
      fun q hq h hh => ⟨(Q q hq h hh).1.2.1, (H h hh).1.2.1⟩, own, routed⟩
  · rintro ⟨P, f, L, r, own, routed⟩
    have o := Nat.zero_le Z.g
    exact ⟨⟨P.cap, P.often, P.root, P.peak, fun h hh => ⟨⟨fun x m => ⟨(L 0 o h hh _ m.1 _ m.2).2.1, (P.scale 0 o h hh _ (Nat.le_of_lt_succ m.2)).2⟩, (r 0 o h hh).2, (P.heads 0 o h hh).2.1⟩,
      firsts_iff.1 f h hh, fun p hp k hk => (L 0 o h hh p hp k hk).2.2, fun q hq => ⟨⟨fun x m => ⟨(L q hq h hh _ m.1 _ m.2).1, (P.scale q hq h hh _ (Nat.le_of_lt_succ m.2)).1⟩, (r q hq h hh).1, (P.heads q hq h hh).1⟩,
        (P.heads q hq h hh).2.2⟩⟩⟩, ⟨P.innerCap, own, routed⟩, P.lengths⟩
omit Z in
theorem live_is (m : Mask) (W : Tensors) : Conditions.live (W m.layer m.name.key) (m.axis.top + 1) = m.live W := by unfold Conditions.live Mask.live; exact Nat.count_eq_card_filter_range ..
omit Z in
theorem live_le (m : Mask) (W : Tensors) : m.live W ≤ m.axis.top + 1 := (card_filter_le _ _).trans (card_range _).le
omit Z in
theorem sizes_of [Dial] [Menu.Depth] (T : Sized.family.Tidy w) (hi : i < layers) (up : w (i + 1) "mask/ints/block" [0] = 1) :
    @Sizes (shape (i + 1) w) w (groupMask.live w) ∧ (denseMask (i + 1)).live w = (shape (i + 1) w).n + 1 := by
  have p (m) (k : m ∈ Sized.whole (i + 1)) : m.live w = m.live w - 1 + 1 :=
    (Nat.sub_add_cancel (T.needs i hi ("block", m) (List.mem_append_left _ (List.mem_map_of_mem k)) ((on_is "block").trans up))).symm
  refine ⟨@Sizes.mk (shape (i + 1) w) _ _ ((live_is wide w).trans (p _ (by simp [Sized.whole]))) ((live_is queryMask w).trans (p _ (by simp [Sized.whole]))) ((live_is headMask w).trans (p _ (by simp [Sized.whole]))) fun f => ?_, p _ (by simp [Sized.whole])⟩
  have gm : ∀ j ≤ 127, w 0 "mask/routed0*" [j] = if j < groupMask.live w then 1 else 0 := (T.masks 0 (Nat.zero_le _) groupMask (by simp [Sized.family])).2
  have le : groupMask.live w ≤ 128 := live_le _ _
  rw [sum_congr rfl fun g m => by rw [gm g (Nat.le_of_lt_succ (mem_range.1 m)), ite_mul, one_mul, zero_mul], ← sum_filter]
  congr 1; ext; simp only [mem_filter, mem_range]; omega
end Allow.DenseEq
