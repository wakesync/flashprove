-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 2: from bands to cells. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Chain.ByKeys
import Chain.OnKeys
import Chain.Cells
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Readable.Chain Finset Model
variable [Setting] [M : Far] {ω : World} (T : Chain.Tiling) (lows : Tabs Direct.F → Direct.Values) (limbs : Direct.Values) (onKey : Values)
local notation "c" => Setting.parameters.cards
twinM Chain.byTiles Chain.primeRun
/-- The term on u. -/
def onCells (rows : List LeafV) (onPlace : Values) : Rider := fun θ => ((T.lots.zip rows).map fun q => q.1.rows 3 fun card unit k i =>
  q.2 [card, unit, k, i] * ∑ p ∈ range page, onPlace [p] * uOfCell T (lowOf (lows (onlyBits θ))) limbs card unit k (q.1.first + i) p).sum
omit [Setting] M in
theorem digit_lt {n m a b : ℕ} (h : a < m) (k : b < n) : n * a + b < m * n := by nlinarith
omit M in
theorem rest_three {s : Summand.V} {a b e r y θ} (h : s.dims = stacked [a, b, e]) (u : s.unknown = [(List.range 3, 1)]) : s.rest r y θ = ∑ i ∈ range a,
    ∑ j ∈ range b, ∑ k ∈ range e, Reduced.coef.V r 0 * (Reduced.eq.V r 0 i * Reduced.eq.V r 1 j * Reduced.eq.V r 2 k * y 0 θ [i, j, k]) := by
  simp [Summand.V.rest, h, u, stacked, overAll, List.range_succ, mul_sum, Reduced.coef.V, mul_assoc]
variable [Walk] {T} {y P R J lucky first G E d w} {limbs onUnit : LeafV} {key : List CoinV}
theorem goes_byTiles (h : Chain.Folded y P R) (tiles : T.Tiles) (A : Aging R J lucky) (len : key.length = 17) (shape : onUnit.shape = [c, units, bands])
    (s : Ahead R J first G E d w fun θ => ∑ card ∈ range c, ∑ unit ∈ range units, ∑ band ∈ range bands, onUnit [card, unit, band] *
      ∑ i ∈ range (bands * g), eqAtV key i * byPieces (lowOf (y.lows (onlyBits θ))) limbs.raw card unit band i) :
    Goes (Chain.byTiles.V T y.lows limbs key onUnit) d w fun x d' w' => (d'.sources = d.sources ∧ d'.vectors = d.vectors) ∧
      List.Forall₂ (fun lot a => a.Residue ∧ a.shape = [c, units, 3, lot.pages]) T.lots x.1 ∧
      ∃ G', Ahead R J first G' E d' w' (onCells T y.lows limbs.raw x.1 x.2) := by
  obtain ⟨v, -, -, -, -, -⟩ := framed_volumes h.framed
  have two : 2 ^ log2 g = g ∧ log2 g ≤ 17 ∧ g ≠ 1 ∧ bands ≠ 1 := by unfold bands; rw [v]; rcases h.framed.g with e | e <;> rw [e] <;> decide +kernel
  have same {θ θ' : Tabs F} (e : ∀ j ∈ R, θ j = θ' j) : y.lows (onlyBits θ) = y.lows (onlyBits θ') := by
    simp only [h.lows, h.pairs _ _ fun j m => onlyBits_congr (e j m)]
  have shaped (a : ArrV) : a.residue.shape = a.shape := rfl
  unfold Chain.byTiles.V; rw [shape]
  refine .bind (.liftPure (.bind (s.make A (makes_eqArray two.2.2.1) fun onKey _ low s => .bind (s.make A (makes_eqArray two.2.2.2) fun onBlock _ high s =>
    .bind ((Ahead.move A (List.forall_mem_singleton.2 rfl) (fun _ _ _ _ e => by unfold byBands; simp only [same e]) (s.congr fun θ => ?_)).mono
      fun _ _ _ q => q.then ?_)))))
  · simp [totals, Summand.V.total, Summand.dense.V, stacked, overAll, List.range_succ, byBands, KL.sum_range_mul]
    outermost c card a; outermost units unit b; outermost bands band e; congr 1; outermost bands i u; outermost g j z
    have l : (key.take (log2 g)).length = log2 g := by simp; omega
    rw [low j z, high i u, mul_comm (eqAtV _ i), List.splitAt_eq, ← eqAtV_append _ (by rwa [l, two.1]), l, two.1, List.take_append_drop]
  rintro (_ | ⟨r, _ | _⟩) d₁ w ⟨k₁, -, c₁, s⟩; exact .fail; swap; exact .fail
  refine .bind (s.make A makes_given_pick fun square _ pick s => ?_)
  erw [List.mapM_pure]; refine .bind (.liftPure ?_); generalize hf : (fun lot : Lot => (_ : Summand.V)) = form
  refine .bind ((Ahead.move A (List.forall_mem_map.2 fun _ _ => hf ▸ rfl) (fun _ _ _ _ e => by unfold byCells; simp only [same e]) (s.congr fun θ => ?_)).mono
    fun _ _ _ q => q.then ?_)
  · let z (q : ℕ × ℕ) := ∑ card ∈ range c, ∑ unit ∈ range units, ∑ j ∈ range g, ∑ k ∈ range 3, Reduced.coef.V r 0 * Reduced.eq.V r 0 card *
      (Reduced.eq.V r 2 q.1 * onBlock [q.2] * (Reduced.eq.V r 1 unit * onKey [j] * 2 ^ (42 * k) *
        byRows (lowOf (y.lows (onlyBits θ))) limbs.raw card unit k q.1 (g * q.2 + j)))
    refine .trans ?_ ((tiles.sum z fun q off => ?_).trans ?_)
    · refine ((add_zero _).trans (rest_three rfl rfl)).trans ?_; simp [byBands, byPieces, z, mul_sum]
      outermost c card a; outermost units unit b
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ m => by simp [h.lows, lowOf_lows, byRows_off (mem_range.1 m) off]
    rw [totals, sum_byPlace, sum_byPlace', List.length_map]; outermost T.lots.length n lt
    simp [lt, ← hf, Summand.V.total, stacked, overAll, List.range_succ, shaped]
    outermost T.lots[n].pages i a; outermost perPage t b
    have m := tiles.lt (List.getElem_mem lt) a b
    rw [residue_at (.cons a (.cons b .nil))]
    simp only [onFirst, onNone, byCells, lt, getElem!_pos, List.getElem!_cons_succ, List.getElem!_cons_zero, mul_sum (range units), mul_sum (range g),
      mul_sum (range 3)]
    cases e : (T.tiles[perPage * (T.lots[n].first + i) + t]?.join) with
    | none => exact .symm (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ u => by simp [cell_at (mem_range.1 u), e])
    | some q =>
    have e' := Option.join_eq_some_iff.1 e; have ⟨u, v⟩ := tiled_lt (tiles.fine q (List.mem_of_getElem? e'))
    rw [sum_congr (s₁ := range bands) rfl fun x u => sum_congr rfl fun y v => by rw [pick _ m _ (sq bands ▸ (digit_lt (mem_range.1 u) (mem_range.1 v)).trans (Nat.lt_succ_self _))]]
    have := sum_split (digit_lt u v) fun x y => Reduced.eq.V r 2 x * onBlock [y]
    simp [split v] at this; simp [e', z, mul_comm q.1, eq_comm (b := bands * q.1 + q.2), this]
    outermost c card a; outermost units unit b; outermost g j o; outermost 3 k p; simp [cell_at o, e, Reduced.eq.V]; ring
  rintro left d₂ w ⟨k₂, ⟨D, n, lv⟩, c₂, s⟩
  erw [List.mapM_pure]; rw [List.forall₂_map_left_iff] at lv; have ll := lv.length_eq
  refine .bind (.pure (.bind (.liftPure (.pure ⟨⟨k₂.1.trans k₁.1, k₂.2.trans k₁.2⟩, ?_, _, s.congr fun θ => ?_⟩))))
  · exact List.forall₂_map_right_iff.2 (List.forall₂_iff_get.2 ⟨by simp [ll], fun _ _ _ => ⟨residue_define _, by simp [ArrV.residue]⟩⟩)
  simp only [rests, onCells, sum_byPlace, sum_byPlace', List.length_zip, List.length_map, ← ll, min_self]; outermost T.lots.length i lt
  have tile : ∀ j < perPage, Reduced.eq.V left[i] 2 j = Reduced.eq.V left.head! 2 j := by
    cases left; · exact absurd (ll ▸ lt) nofun
    exact (lv.get lt _).same (lv.get (i := 0) (by omega) (by simp)) (x := ⟨perPage, 0⟩) (i := 2) (by rw [← hf]; rfl) (by rw [← hf]; rfl) (by rw [← hf])
  rw [← (page_eq h.framed).1]; generalize hp : ArrV.residue ⟨[perPage * g], _⟩ = onPlace
  simp [lt, ← ll, rest_three (s := form T.lots[i]) (a := c) (b := T.lots[i].pages) (e := perPage) (by rw [← hf]; rfl) (by rw [← hf]), byCells, Lot.rows,
    ← h.cards, KL.sum_range_mul, mul_sum]
  outermost c card a; outermost units unit b; outermost 3 k e; outermost T.lots[i].pages j u; outermost perPage t o; outermost g x z
  have := digit_lt o z
  rw [residue_at (.cons a (.cons b (.cons e (.cons u .nil)))), ← hp, residue_at (.cons this .nil), tile t o]
  simp only [onFirst, onNone, mul_assoc, sum_split this, split z]; ring
end Readable.Direct.Mod
