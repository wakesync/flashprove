-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms on pairs of words, and the axes of a move. -/
import Third.Deck
import Chain.SwitchMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd
open KL Finset Readable.Chain Thd.Sumcheck
inherit_typeT WordsG
inherit_structureT Switched
inheritT Table.asHashed
variable [Setting] {a : ArrV}
def LeafV.wordsG (x : LeafV) : WordsG.V := ⟨{ x.held with shape := x.shape ++ [2] }⟩
@[denT] theorem den_wordsG {ω} {x : Leaf} {y} (h : den ω x y) : den ω x.wordsG y.wordsG :=
  WordsG.mk.den ((show x.shape = y.shape from h.1.1) ▸ Direct.den_reshaped h.1)
twinT switched
theorem stored_at {l} (h : InBox l a.shape) : a.stored.wordsG.at l = a l :=
  (WordsG.V.at_eq rfl h).trans ((congrFun (pair_pairs ..) l).trans (clip_in _ (List.forall₂_map_right_iff.2 (h.imp fun _ _ => Nat.le_sub_one_of_lt))))
theorem stored_short : a.stored.wordsG.Short := fun l => by
  simp only [bitAt, WordsG.V.bits, binaryF, clip, LeafV.wordsG, LeafV.held, ArrV.stored, pairsOf, storeG]
  split; swap; · rfl
  refine if_neg ?_; split; swap; · simp
  have := (a l).toNat_lt
  rw [ZMod.val_cast_of_lt ((Nat.mod_lt _ (by positivity)).trans (by decide))]
  simpa using Nat.testBit_lt_two_pow (by omega)
theorem gives_switched [Judge] {t column pair ns} (e : a.shape = cardCount :: ns) : Sumcheck.Gives (Chain.switched.V t a column pair) fun y =>
    y.table = Table.asHashed.V t ∧ y.W.Short ∧ ∀ θ w, y.worth θ w =
      overAll a.shape fun l => a l * (Table.asHashed.V t).weighed θ l[0]! (32 * column l + pair l) w :=
  gives_pure ⟨rfl, stored_short, fun θ w => by
    rw [overAll_congr fun l m => by rw [← stored_at m], e, show ns = (a.shape ++ [2]).tail.dropLast by simp [e]]; rfl⟩
/-- The coins of an axis of this size from round first on. -/
def coinsAt (r : List CoinV) (first size : ℕ) : List CoinV := (r.drop first).take (log2 size)
/-- Axis a of y is bound from round first on. -/
structure OnAxis (r : List CoinV) (y : Reduced.V) (a first size : ℕ) : Prop where
  (points : y.points[a]! = coinsAt r first size) (length : (coinsAt r first size).length = log2 size) (shape : y.weights[a]!.shape = [size])
  eq : ∀ i < size, Reduced.eq.V y a i = eqAtV (coinsAt r first size) i
theorem axis_of {x : Summand.V} {r y} (lanes : x.lanes = none) (left : IsLeft x r y) (within : x.Within r.length) {a} (h : a < x.dims.length) :
    OnAxis r y a x.dims[a]!.first x.dims[a]!.size := by
  have fit b (u : b < log2 x.dims[a]!.size) : x.dims[a]!.first + b < r.length :=
    within.1 _ (List.mem_flatMap.2 ⟨x.dims[a]!, by simp [h], by simp only [Dim.rounds, List.mem_range'_1]; omega⟩)
  refine ⟨by simp [left.points, h, Dim.point.V, coinsAt], ?_, (left.weights a h).1, fun i u => ?_⟩
  · rw [coinsAt, List.length_take, List.length_drop]; have := fit (log2 x.dims[a]!.size - 1); omega
  · rw [coinsAt, eqAtV_take fit]; exact ((left.weights a h).2 i u).trans (if_neg (by simp [lanes]))
end Readable.Direct.Thd
