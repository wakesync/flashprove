-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinWatch.lean: what a draw is to make true over E fails with at most its error. -/
import KL.FoldBin
import KL.ShortRules
import KL.ThirdWatch
set_option linter.unusedSectionVars false
namespace KL
open Finset Function Bin RulesKit
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
theorem cells_val {n t cell count s : ℕ} (h : (Made.cells n t cell).fits count) (hs : s < t) (x) (i) : (Made.cells n t cell).val gen x [s, i] = if i = cellPlace n cell x s then 1 else 0 :=
  hot_val hs (cellPlace_lt h x hs) _ _ rfl
theorem cells_oneHot {n t cell count : ℕ} (h : (Made.cells n t cell).fits count) (x) : oneHotF ((Made.cells n t cell).val gen x) t n :=
  fun _ hs => ⟨_, cellPlace_lt h x hs, cells_val gen h hs x⟩
variable {made : List (ℕ × ℕ × Made)} {l : Luck} {err : ℚ≥0}
theorem Luck.watch_new {q : ℕ} (h : l.watch q made = some err) : ∀ i ∈ l.new, ∃ q, made.lookup i = some q := fun i hi => by
  obtain ⟨qs, a, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hi
  exact ⟨_, (List.forall₂_iff_get.1 (mapM_some a)).2 n hn ((mapM_some a).length_eq ▸ hn)⟩
theorem Luck.bound {σ₀ : Leaves (ZMod p)} {σ : Raw → Leaves (ZMod p)} (few : counts.sum ≤ 2 ^ 60) (hσ : ∀ raw i q, made.lookup i = some q → σ raw i = q.2.val gen (raw q.1))
    (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) (old : ∀ raw, ∀ i ∈ l.old, σ raw i = σ₀ i) (h : l.watch p made = some err) :
    Pr counts (fun raw => ¬ l.Says (σ raw)) ≤ up err := by
  classical
  simp only [watch, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨qs, labels, apart, w, hw, rfl⟩ := h
  have fits := List.find?_some hw
  replace hw : w ≤ 64 * (extTop + 1) := by rcases List.mem_pair.1 (List.mem_of_find?_eq_some hw) with rfl | rfl <;> decide
  cases l
  case settle now c =>
    have old raw := under_congr (old raw)
    refine (Pr_mono fun raw h => ⟨(Classical.not_imp.1 h).1, mt (Claim.on_congr (old raw)).2 (Classical.not_imp.1 h).2⟩).trans
      (Pr_unless fun no => settle_catch gen hσ fit no hw fits (fun k a k' a' b b' q d q' d' e => ?_) old)
    have mem {k : Name} (a : k ∈ names c.terms) (b : k.1 = now) : k.2 / 8 ∈ (settle now c).new := List.mem_map_of_mem (List.mem_dedup.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true b⟩)))
    have all := mapM_some labels
    obtain ⟨n, hn, x⟩ := List.getElem_of_mem (mem a b)
    obtain ⟨n', hn', x'⟩ := List.getElem_of_mem (mem a' b')
    have y := (List.forall₂_iff_get.1 all).2 n hn (all.length_eq ▸ hn)
    have y' := (List.forall₂_iff_get.1 all).2 n' hn' (all.length_eq ▸ hn')
    simp only [List.get_eq_getElem, x, x'] at y y'
    cases y.symm.trans d; cases y'.symm.trans d'
    obtain rfl : n = n' := (List.Nodup.getElem_inj_iff apart (hi := by simpa using all.length_eq ▸ hn) (hj := by simpa using all.length_eq ▸ hn')).1 (by simpa using e)
    exact x.symm.trans x'
  case outside O =>
    obtain ⟨a, b⟩ := of_decide_eq_true fits
    obtain ⟨S, size, good⟩ := outside_count a.2 a.1 (O.words σ₀ []) (2 ^ O.bits)
    refine (Pr_mono fun raw => Not.imp_symm fun h => ?_).trans (coin_in gen hσ fit b S size)
    rw [Says, Root.words_congr (old raw _ (.head _)) (List.forall_mem_nil _)]
    exact good _ (view_ext (σ := σ raw) .. ▸ h)
  case fold O ks k =>
    obtain ⟨a, lt, b, one⟩ := of_decide_eq_true fits
    obtain ⟨S, size, good⟩ := fold_count a.2 a.1 (O.words σ₀ ks) (Bin.fold (ks.map (view σ₀ · [0])) fun r => ext (σ₀ O.ans) [r]) (ext (σ₀ O.z) [0]) (2 ^ (O.bits - (ks.length + 1)))
    refine (Pr_mono fun raw => Not.imp_symm fun h w' hw' => ?_).trans (coin_in gen hσ fit b S size)
    obtain ⟨o, o'⟩ := List.forall_mem_append.1 (old raw)
    rw [Root.has_congr o o']
    simp only [Root.has_one one.1 one.2] at hw' ⊢
    rw [show O.bits - ks.length = O.bits - (ks.length + 1) + 1 by omega, pow_succ']
    refine good _ h w' ?_
    unfold Root.words at hw'
    unfold Root.words
    simpa only [Bin.fold, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
      o O.f (by simp [Root.ids]), o O.ans (by simp [Root.ids]), o O.z (by simp [Root.ids]), List.map_congr_left (l := ks) (f := (view (σ raw) · [0])) (g := (view σ₀ · [0])) fun k a => by rw [under_congr (fun i a => o' i (under_sub a)) k a]] using hw'
  case ready => exact ready_bound gen hσ fit old fits
  case halve => exact halve_bound gen hσ fit old labels apart fits
  case cells O ks g M t cell =>
    obtain ⟨⟨lab, m⟩, a, b⟩ := (Option.any_eq_true _ _).1 fits
    obtain rfl : m = _ := of_decide_eq_true b
    let B := {i ∈ range O.code.n | O.words σ₀ ks i 0 ≠ enc (view σ₀ g [·]) O.code.len (Bin.point i)}
    refine (Pr_mono fun raw h => ?_).trans (Pr_unless (P := #B ≤ O.code.e) fun no => cells_catch lab O.code.e (fit _ _ a) few B (filter_subset _ _) (not_le.1 no))
    rw [Says, Root.words_congr (old raw _ (.head _)) fun i a => old raw i (.tail _ (.tail _ a)), view_congr (old raw _ (.tail _ (.head _))), hσ raw _ _ a, Classical.not_imp] at h
    refine ⟨fun q hq x => (mem_filter.1 x).2 (h.1 q hq _ (cellPlace_lt (fit _ _ a) _ hq) ((cells_val gen (fit _ _ a) hq _ _).trans (if_pos rfl))), fun x => h.2 ⟨B, x, fun i hi y r hr => ?_⟩⟩
    obtain rfl : r = 0 := by omega
    exact by_contra fun u => y (mem_filter.2 ⟨mem_range.2 hi, u⟩)
  case point D x ny nx =>
    obtain ⟨a, lt⟩ := of_decide_eq_true fits
    obtain ⟨⟨lab, m⟩, a, b⟩ := (Option.any_eq_true _ _).1 a
    obtain rfl : m = _ := of_decide_eq_true b
    simp only [Says, old _ D (.head _), hσ _ _ _ a]
    exact point_catch gen lab ny nx (fit _ _ a) few lt _
  case late q now c => exact late_bound gen hσ fit old labels apart fits
  case sieve => exact Sieve.bound gen hσ fit old fits
  case lots => exact Lots.bound gen hσ fit old fits
  case along D x pre n =>
    obtain ⟨a, lt⟩ := of_decide_eq_true fits
    obtain ⟨⟨lab, m⟩, a, b⟩ := (Option.any_eq_true _ _).1 a
    obtain rfl : m = _ := of_decide_eq_true b
    simp only [Says, old _ D (.head _), hσ _ _ _ a, Classical.not_imp]
    refine Pr_unless fun no => ?_
    simp only [not_forall] at no
    obtain ⟨h, hh, l, hl, no⟩ := no
    refine le_trans ?_ (point_catch gen lab n 0 (fit _ _ a) few lt fun u => σ₀ D (u.headD 0 :: l))
    refine Pr_mono fun raw z y => no (y ?_ h (by omega) 0 le_rfl)
    simpa using z l hl
  case prime => exact prime_bound gen hσ fit old fits
  case third => exact third_bound gen few hσ fit old labels apart fits
  case round => exact round_bound gen few hσ fit old fits
  case net => exact net_bound gen few hσ fit old labels apart fits
  case foldOutside => exact foldOutside_bound gen few hσ fit old fits
  case foldCells => exact foldCells_bound gen few hσ fit old fits
end KL
