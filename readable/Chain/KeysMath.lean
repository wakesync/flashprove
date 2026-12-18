-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sums of step 1, in other orders. -/
import Chain.KeysTwins
import Chain.Spots
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Readable.Chain Finset Model
/-- Both sides sum over this range first. -/
macro "outermost" t:term:max x:ident h:ident : tactic =>
  `(tactic| ((try simp only [sum_comm (t := range $t)]); refine sum_congr rfl fun $x $h => ?_; rw [mem_range] at $h:ident))
theorem flatten_room : ∀ (l : List (List ℕ)) k, (l.take k).flatten.length + l[k]!.length ≤ l.flatten.length
  | [], _ => by simp [default]
  | _ :: _, 0 => by simp
  | _ :: l, k + 1 => by have := flatten_room l k; simp at this ⊢; omega
variable [Setting]
theorem sum_byPlace {α} (l : List α) (f : ℕ → α → F) : (l.mapIdx f).sum = ∑ i ∈ range l.length, l[i]?.elim 0 (f i) := by
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn, sum_range]; simp
theorem sum_byPlace' {α} (l : List α) (f : α → F) : (l.map f).sum = ∑ i ∈ range l.length, l[i]?.elim 0 f := by
  rw [← sum_byPlace l fun _ => f]; exact congrArg _ (List.ext_getElem (by simp) (by simp))
theorem residue_at {a : ArrV} {l} (h : InBox l a.shape) : a.residue l = a l :=
  if_pos (List.forall₂_map_right_iff.2 (h.imp fun _ _ => Nat.le_sub_one_of_lt))
/-- Three limbs of 42 bits. -/
theorem limbs_of {x : LeafV} (h : x.Residue) : let y := digitsBy x.shape (x.raw · |>.valMinAbs) 42 3 false
    (∀ l, (y l).val < 2 ^ 42) ∧ ∀ l, InBox l x.shape → ∑ k ∈ range 3, 2 ^ (42 * k) * ((y (l ++ [k])).val : F) = x l := by
  have val n k : (((KL.digitOf n 42 3 false k : Direct.F).val : ℤ) = KL.digitOf n 42 3 false k) ∧ KL.digitOf n 42 3 false k < 2 ^ 42 := by
    have := KL.digit_within n 42 3 false k; simp only [KL.digitOff, Bool.false_eq_true, if_false] at this
    exact ⟨by rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt (by omega) (lt_trans (b := 2 ^ 42) (by omega) (by decide)), by omega⟩
  refine ⟨fun l => ?_, fun l box => ?_⟩
  · simp only [digitsBy, KL.clip]; split; swap; · simp
    zify; rw [(val ..).1]; exact (val ..).2
  have short := h.short l; have zero : KL.digitBase 42 3 false = 0 := rfl
  have e : (x.raw l).valMinAbs = (x.held l).val := (ZMod.valMinAbs_def_pos _).trans (if_pos (short.le.trans (by decide)))
  rw [← h.lift, ← KL.digits_sum (n := (x.held l).valMinAbs) (w := 42) (k := 3) (signed := false)
    (by erw [e, zero]; omega) (by erw [e, zero]; omega), Int.cast_sum]
  refine sum_congr rfl fun k m => ?_
  simp only [digitsBy, KL.clip]
  erw [if_pos (List.forall₂_map_right_iff.2 ((List.rel_append box (.cons (mem_range.1 m) .nil)).imp fun _ _ => Nat.le_sub_one_of_lt))]
  rw [← Int.cast_natCast, (val ..).1]; simp [mul_comm]; rfl
variable [M : Far] {y : Folds.V} {P R} {θ : Tabs F} {onBand : Values} {onM : ℕ → F}
local notation "c" => Setting.parameters.cards
omit [Setting] in
theorem curves_length : curves.length = if isTotal then 2 else 1 := by unfold curves; split <;> rfl
theorem keys_of_rows {coef : ℕ → F} (e : ∀ card < c, ∀ seat < seats, ∀ n < layers, ∀ band < bands,
    onBand [card, seat, n, band] = y.all[n]?.elim 0 fun z => coef n * LeafV.of z.2.a [bands * (c * seat + card) + band]) :
    ∑ n ∈ range layers, coef n * ∑ m ∈ range g, onM m * onRowsOf y n 0 θ [m] = ∑ k ∈ range curves.length, ∑ card ∈ range c, ∑ seat ∈ range seats,
      ∑ n ∈ range layers, ∑ key ∈ range (volume tokens), foldByKey y θ onBand onM k card seat n key * weighed y θ k card seat n key := by
  outermost layers n lt
  replace e card a seat b := e card a seat b n lt
  unfold onRowsOf foldByKey; cases u : y.all[n]?; · simp [weighed, u]
  simp only [u, Option.elim, mul_sum, sum_mul, List.getElem!_cons_zero] at e ⊢
  outermost c card a; outermost seats seat b; outermost bands band d; rw [e _ a _ b _ d]
  outermost curves.length k i; outermost g m j; exact sum_congr rfl fun _ _ => by ring
theorem pieces_eq {limbs : Direct.Values} {onCurve : ℕ → F} (cards : c = M.cards) (e : ∀ m < g, ∀ piece < curves.flatten.length,
    ∑ k ∈ range 3, 2 ^ (42 * k) * ((limbs [m, piece, k]).val : F) = ∑ k ∈ range curves.length, ∑ j ∈ range curves[k]!.length,
      (if piece = (curves.take k).flatten.length + j then 1 else 0) * onM m * (curves[k]!)[j]! * onCurve k) {card seat n band key} (lt : n < layers) :
    (byPieces (lowOf (y.lows (onlyBits θ))) limbs card (layers * seat + n) band key : F) =
      ∑ k ∈ range curves.length, onCurve k * ∑ m ∈ range g, onM m * weightIn y θ card seat n (g * band + m) key k := by
  simp only [byPieces, byRows, weightIn, weightBy, cards, Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.mul_add_mod, Nat.div_eq_of_lt lt,
    Nat.mod_eq_of_lt lt, add_zero, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sum]
  outermost g m a
  rw [sum_comm, sum_congr rfl fun piece b => by simp only [← mul_assoc, ← sum_mul]; rw [e m a piece (mem_range.1 b)]]
  simp only [sum_mul]; outermost curves.length k b; rw [sum_comm]; refine sum_congr rfl fun j d => ?_
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, sum_ite_eq']
  rw [if_pos (mem_range.2 (by have := flatten_room curves k; have := mem_range.1 d; omega))]; ring
/-- At the point that r has on (card, seat, layer, key). -/
def atKeys (r : Reduced.V) (f : ℕ → ℕ → ℕ → ℕ → F) : F := ∑ card ∈ range c, ∑ seat ∈ range seats, ∑ n ∈ range layers,
  ∑ key ∈ range (volume tokens), Reduced.eq.V r 0 card * (Reduced.eq.V r 1 seat * (Reduced.eq.V r 2 n * (Reduced.eq.V r 3 key * f card seat n key)))
theorem bands_eq {r onAll} {onUnit : Values} {onCurve : ℕ → F} {u : ℕ → ℕ → ℕ → ℕ → F} (e : ∀ card seat, ∀ n < layers, ∀ band key,
    u card (layers * seat + n) band key = ∑ k ∈ range curves.length, onCurve k * ∑ m ∈ range g, onM m * weightIn y θ card seat n (g * band + m) key k)
    (e' : ∀ card < c, ∀ seat < seats, ∀ n < layers, ∀ band < bands, onUnit [card, layers * seat + n, band] =
      onAll * (Reduced.eq.V r 0 card * (Reduced.eq.V r 1 seat * (Reduced.eq.V r 2 n * onBand [card, seat, n, band])))) :
    ∑ k ∈ range curves.length, onAll * onCurve k * atKeys r (foldByKey y θ onBand onM k) = ∑ card ∈ range c, ∑ unit ∈ range units,
      ∑ band ∈ range bands, onUnit [card, unit, band] * ∑ key ∈ range (volume tokens), Reduced.eq.V r 3 key * u card unit band key := by
  simp only [atKeys, foldByKey, units, KL.sum_range_mul _ seats, mul_sum (range c), mul_sum (range seats), mul_sum (range layers),
    mul_sum (range bands), mul_sum (range (volume tokens))]
  outermost c card a; outermost seats seat b; outermost layers n d; outermost bands band i; outermost (volume tokens) key j
  rw [e _ _ _ d, e' _ a _ b _ d _ i, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
variable (h : Chain.Folded y P R)
include h
theorem rows_eq {n z} (e : y.all[n]? = some z) :
    ∑ m ∈ range g, LeafV.of z.2.onM [m] * onRowsOf y n 0 θ [m] = z.2.summed (P (onlyBits θ)) n (z.1.toM.val θ) := by
  obtain ⟨v, -, heads, -, -, v'⟩ := framed_volumes h.framed
  rw [← Nat.div_mul_cancel (h.framed.cards ▸ h.framed.heads.1 : M.cards ∣ M.frame.heads), ← seats, ← h.cards] at heads
  simp only [onRowsOf, e, Option.elim, Fold.V.summed, Fold.V.weigh, heads, KL.sum_range_mul _ seats, mul_sum (range c), mul_sum (range seats),
    mul_sum (range bands)]
  outermost seats seat a; outermost c card b; outermost bands band d; outermost g m i
  rw [mul_left_comm, ← mul_assoc]; congr 1
  simp only [weightIn, weighed, e, h.lows, lowOf_lows, Pairs.implicit, v, v', curves_length, show weightBy (P _).low = (P _).weight from rfl]
  generalize range (2 ^ 17) = S
  split <;> simp only [sum_range_succ, sum_range_zero, keyed, mul_add, sum_add_distrib, ← sum_mul, LeafV.of, Option.elim, if_true,
    if_neg one_ne_zero, Pi.one_apply, List.getElem!_cons_zero] <;> push_cast <;> ring
theorem reads_only {θ'} (e : ∀ j ∈ R, θ j = θ' j) : weightIn y θ = weightIn y θ' ∧ weighed y θ = weighed y θ' := by
  refine ⟨by unfold weightIn; simp only [h.lows, h.pairs (onlyBits θ) (onlyBits θ') fun j m => by unfold onlyBits; rw [e j m]], ?_⟩
  funext k card seat n key; unfold weighed keyed; cases u : y.all[n]?; · simp only [Option.elim]
  obtain ⟨good, sub, -⟩ := h.keys _ (List.mem_of_getElem? u)
  simp only [Option.elim, funext fun η => good.toM.val_reads (η := η) fun j m => e j (sub (Dy.toM_tensorReads ▸ m))]
end Readable.Direct.Mod
