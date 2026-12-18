-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldBin.lean: a binary root's points are ready, and its tosses unfold, but for their errors. -/
import KL.BinLaw
import KL.BinCodes
import KL.BinOpen
set_option linter.unusedSectionVars false
namespace KL.Bin
open Finset Function Lines RulesKit CodesKit
open scoped ENNReal NNRat Classical
theorem card_coins : #(univ.image (coinE coinBits)) = 2 ^ coinBits := by rw [card_image_of_injective _ (coinE_inj (by decide))]; simp
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {made : List (ℕ × ℕ × Made)} {σ₀ : Leaves (ZMod p)} {σ : Raw → Leaves (ZMod p)}
  (hσ : ∀ raw i q, made.lookup i = some q → σ raw i = q.2.val gen (raw q.1)) (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) {w : ℕ} {O : Root}
include hσ fit
theorem ready_bound {plan} (old : ∀ raw, ∀ i ∈ (Luck.ready O plan).old, σ raw i = σ₀ i) (fits : (Luck.ready O plan).fits made w) :
    Pr counts (fun raw => ¬ (Luck.ready O plan).Says (σ raw)) ≤ up ((Luck.ready O plan).err p w) := by
  obtain ⟨⟨h, top⟩, ok, room⟩ := of_decide_eq_true fits
  have spans : Spans basis O.code.len := enc_poly (Bin.fits top (johnson_iff.1 h).1)
  have a := apart_count spans (points_inj point_inj top) h (O.more + 1) (2 ^ O.bits) (O.words σ₀ [])
  have b := ready_count (m := O.more + 1) spans (points_inj point_inj top) (univ.image (coinE coinBits)) plan ok (O.words σ₀ [])
  have key (j : Fin (O.more + 1)) := coin_spot gen hσ fit (j := 8 * O.z + 2) (i := j) (w := coinBits) (room ▸ j.2) (by rw [room])
  have spots raw : O.spots (σ raw) = _ := funext fun j => (view_ext ..).symm.trans ((key j).2.2.1 raw)
  simp only [Luck.Says, Root.Ready, spots, fun raw => Root.words_congr (ks := []) (old raw _ (.head _)) (List.forall_mem_nil _)]
  refine (law_coins (by decide) (fun q : Fin (O.more + 1) × Fin coinBits => spot made (8 * O.z + 2) q.1 q.2) (fun a b e => ?_) (fun a => let ⟨_, _, _, _, _, h⟩ := key a.1; (h _ a.2.2).1 ▸ (h _ a.2.2).2.1)
    fun z => let has := Lines.member basis point O.code z O.code.e (2 ^ O.bits) (O.words σ₀ []); ¬ ((∀ ans w w', has ans w → has ans w' → ∀ c < O.code.len, O.code.skip ≤ c → ∀ r < 2 ^ O.bits, w c r = w' c r) ∧
      ready basis point O.code z (univ.image (coinE coinBits)) O.code.e (O.words σ₀ []) plan)).trans_le (up_mono ?_)
  · obtain ⟨-, -, -, _, -, h⟩ := key a.1
    have := (h _ a.2.2).2.2 _ _ b.2.2 (congrArg Prod.snd e)
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  rw [Fintype.card_fin, Luck.err, add_mul]
  gcongr
  refine le_trans ?_ (add_le_add ((Nat.cast_le.2 a).trans_eq (by push_cast; rfl)) b)
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (card_le_card fun z hz => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union, mem_univ, true_and] at hz ⊢
  exact not_and_or.1 hz.2
theorem coins_law {js : List ℕ} {qs} (labels : (js.map (· / 8)).mapM (made.lookup ·) = some qs) (apart : (qs.map (·.1)).Nodup) (room : ∀ k ∈ js, coinRoom made k = (1, coinBits)) (P : List E → Prop) :
    Pr counts (fun raw => P (js.map (view (σ raw) · [0]))) ≤ up (#{ks ∈ tuples (univ.image (coinE coinBits)) js.length | P ks} / (2 ^ coinBits) ^ js.length) := by
  have key (j : Fin js.length) := coin_spot gen hσ fit (j := js[j]) (i := 0) (w := coinBits) (by simp [room]) (by simp [room])
  have all := List.forall₂_iff_get.1 (mapM_some labels)
  have coins raw : js.map (view (σ raw) · [0]) = List.ofFn _ := (List.ofFn_getElem_eq_map ..).symm.trans (congrArg _ (funext fun j => (key j).2.2.1 raw))
  simp only [coins]
  refine (law_coins (by decide) (fun q : Fin js.length × Fin coinBits => spot made js[q.1] 0 q.2) (fun a b e => ?_) (fun a => let ⟨_, _, _, _, _, h⟩ := key a.1; (h _ a.2.2).1 ▸ (h _ a.2.2).2.1)
    fun v => P (.ofFn v)).trans_le (up_mono ?_)
  · obtain ⟨a, x⟩ := a; obtain ⟨b, y⟩ := b
    obtain ⟨-, -, -, q, l, h⟩ := key a
    obtain ⟨-, -, -, q', l', h'⟩ := key b
    have len : js.length = qs.length := (List.length_map _).symm.trans all.1
    have at' (j : Fin js.length) : made.lookup (js[j] / 8) = some (qs[j]'(len ▸ j.2)) := by simpa using all.2 j (by simp) (len ▸ j.2)
    cases l.symm.trans (at' a); cases l'.symm.trans (at' b)
    obtain rfl : a = b := Fin.ext ((List.Nodup.getElem_inj_iff apart (hi := by simp [← len]) (hj := by simp [← len])).1 (by simpa using (h _ x.2).1.symm.trans ((congrArg Prod.fst e).trans (h' _ y.2).1)))
    exact Prod.ext rfl (Fin.ext ((h _ x.2).2.2 _ _ y.2 (congrArg Prod.snd e)).2)
  rw [Fintype.card_fin]
  gcongr
  refine card_le_card_of_injOn List.ofFn (fun v hv => ?_) List.ofFn_injective.injOn
  simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset, mem_tuples, List.length_ofFn, List.forall_mem_ofFn_iff, true_and] at hv ⊢
  exact hv
theorem halve_bound {ks e js t rest qs} (old : ∀ raw, ∀ i ∈ (Luck.halve O ks e js t rest).old, σ raw i = σ₀ i) (labels : (js.map (· / 8)).mapM (made.lookup ·) = some qs) (apart : (qs.map (·.1)).Nodup)
    (fits : (Luck.halve O ks e js t rest).fits made w) : Pr counts (fun raw => ¬ (Luck.halve O ks e js t rest).Says (σ raw)) ≤ up ((Luck.halve O ks e js t rest).err p w) := by
  obtain ⟨len, room⟩ := of_decide_eq_true fits
  have o raw := List.forall_mem_append.1 (old raw)
  simp only [Root.ids, List.forall_mem_cons] at o
  refine (Pr_mono fun raw h => ?_).trans (Pr_unless (P := ¬ O.Ready σ₀ ks e (t :: rest)) fun yes => (coins_law gen hσ fit labels apart room fun x =>
    ¬ unfolds basis point O.code (O.spots σ₀) e (leftBy e t.1) (2 ^ rest.bits) (O.words σ₀ ks) (O.pair σ₀ ks) x ∨
    ¬ ready basis point O.code (O.spots σ₀) (univ.image (coinE coinBits)) (leftBy e t.1) (Lines.fold x <| O.words σ₀ ks ·) rest).trans (up_mono ?_))
  · rw [Luck.Says, Classical.not_imp, not_and_or, Root.ready_congr (o raw).1.2.1 (o raw).1.2.2.2.1 (o raw).2] at h
    refine ⟨?_, not_not.2 h.1⟩
    have := h.2
    unfold Root.Unfolds Root.Ready Root.words Root.spots Root.pair at *
    by_cases none : O.code.skip = 0 <;> simp only [none, if_true, if_false] at o this ⊢ <;>
      simpa only [o raw, coins_congr (o raw).2, List.map_append, Lines.fold, List.foldl_append] using this
  obtain ⟨a, b⟩ := not_not.1 yes
  have a := a (O.pair σ₀ ks)
  rw [card_coins] at a b
  rw [len, Luck.err, filter_congr_decidable, filter_or, div_le_iff₀ (by positivity), add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine (Nat.cast_le.2 (card_union_le _ _)).trans ((Nat.cast_add ..).trans_le (add_le_add ?_ ?_)) <;> rw [le_div_iff₀ (by positivity)]
  · exact_mod_cast a
  · rw [one_mul, mul_comm]; exact_mod_cast b
end KL.Bin
