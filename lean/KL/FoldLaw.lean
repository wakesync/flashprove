-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldLaw.lean: the outside points and the positions of folded trees. -/
import KL.BinLaw
import KL.BinCells
import KL.BinCodes
import KL.BinTail
namespace KL.Fold
open Finset Function Bin HashCore
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
/-- Binary coins tell the list apart. -/
theorem outside_catch {C : FoldCode} (ok : C.ok) (V : ℕ → ℕ → Bf) (l : ℕ) {m} (fit : (Made.ext m).fits (counts.getD l 0)) :
    Pr counts (fun raw => ¬ ∀ c ∈ lst C V, ∀ c' ∈ lst C V, (∀ i < m, evK C.len (past C.skip c) (ext ((Made.ext m).val gen (raw l)) [i]) = evK C.len (past C.skip c') (ext ((Made.ext m).val gen (raw l)) [i])) → past C.skip c = past C.skip c') ≤
      up ((C.list ^ 2 * C.len ^ m : ℕ) / (2 ^ coinBits) ^ m) := by
  classical
  have : coinBits < 256 := by decide
  have four : m ≤ counts.getD l 0 := (of_decide_eq_true fit).2
  refine (Pr_mono fun raw h => ?_).trans ((law_coins (ι := Fin m) (w := coinBits) (by decide) (fun q => (l, 256 * q.1 + q.2)) (fun a b e => ?_) (fun a => ?_)
    fun z => ∃ c ∈ lst C V, ∃ c' ∈ lst C V, past C.skip c ≠ past C.skip c' ∧ ∀ i, evK C.len (past C.skip c) (z i) = evK C.len (past C.skip c') (z i)).trans_le (up_mono ?_))
  · simp only [not_forall] at h
    obtain ⟨c, a, c', b, e, ne⟩ := h
    exact ⟨c, a, c', b, ne, fun i => by simpa only [ext_val gen i.2] using e i i.2⟩
  · have e : 256 * a.1.1 + a.2.1 = 256 * b.1.1 + b.2.1 := congrArg Prod.snd e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · show 256 * a.1.1 + a.2.1 < 256 * counts.getD l 0; omega
  · rw [Fintype.card_fin]
    gcongr
    generalize coinBits = w
    refine (card_le_card fun z hz => ?_).trans (outside_count ok V (univ.image (coinE w)) m)
    simp only [mem_filter, Fintype.mem_piFinset] at hz ⊢
    exact hz
/-- One draw for many trees: if all opened leaves agree, all words are on their lists. -/
theorem leaves_catch {α : Type} (all : List α) (C : α → FoldCode) (V : α → ℕ → ℕ → Bf) (c : α → ℕ → Bf) {l n t cell : ℕ} (fit : (Made.cells n t cell).fits (counts.getD l 0))
    (few : counts.sum ≤ 2 ^ 60) (size : ∀ a ∈ all, (C a).n = n ∧ (C a).agree ≤ n) (short : ∀ a ∈ all, ∀ i, (C a).len ≤ i → c a i = 0) :
    Pr counts (fun raw => ¬ ((∀ a ∈ all, ∀ q < t, Agree (C a).len (V a) (c a) (cellPlace n cell (raw l) q)) → ∀ a ∈ all, c a ∈ lst (C a) (V a))) ≤
      up ((all.map fun a => errSpots n (n - (C a).agree) t).foldr max 0) := by
  classical
  simp only [Classical.not_imp]
  refine Pr_unless fun no => ?_
  simp only [not_forall] at no
  obtain ⟨a, m, off⟩ := no
  obtain ⟨rfl, le⟩ := size a m
  refine le_trans (Pr_mono fun raw h q hq x => ?_) ((cells_catch l _ fit few _ (filter_subset _ _) (off_list (short a m) le off)).trans (up_mono ?_))
  · exact (mem_filter.1 x).2 (h a m q hq)
  exact List.le_max_of_le (List.mem_map_of_mem m) le_rfl
/-- Rows that are near a table of words are words. -/
theorem near_words {C : Code} (top : C.n ≤ 2 ^ 32) (ex : C.exact) {w f : ℕ → ℕ → E} {rows : ℕ} (h : near w f rows C) (low : ∀ i r, f i r = .ofB (f i r).c0) :
    ∀ c < C.len, ∀ r < rows, w c r = .ofB (w c r).c0 := fun c hc r hr => by
  obtain ⟨B, few, agree⟩ := h
  refine enc_unique top ex (w := (w · r)) (w' := fun c => .ofB (w c r).c0) B few (fun i hi out => ?_) c hc
  obtain ⟨b, hb⟩ := point_word i
  choose a ha using fun c => basis_word c b
  have first (n : ℕ) : (∑ c ∈ range n, w c r * .ofB (a c)).c0 = ∑ c ∈ range n, (w c r).c0 * a c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, sum_range_succ, Ef.c0_add, ih, Ef.c0_mul]
  rw [← agree i hi out r hr, low, agree i hi out r hr]
  simp only [enc, hb, ha, first]
  exact (map_sum Ef.ofBHom _ _).trans (sum_congr rfl fun _ _ => Ef.ofB_mul _ _)
end KL.Fold
