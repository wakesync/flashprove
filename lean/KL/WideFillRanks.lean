-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WideFillRanks.lean: the wide router's tables can be filled when its numbers fit. -/
import KL.WideRanks
namespace KL.Wide
open Finset Function Spec Ints
open Nemotron hiding Layer Row cell
open Llama (shares)
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {w : Layer} {L : ℕ → ℤ}

theorem first_is (f : ℕ → ℤ) : ∀ n, first f n ≤ n ∧ (∀ k ≤ n, f k ≤ f (first f n)) ∧ ∀ k < first f n, f k < f (first f n)
  | 0 => by simp [first]
  | n + 1 => by
    obtain ⟨p, q, r⟩ := first_is f n
    rw [first]; split_ifs
    · exact ⟨le_rfl, fun k m => m.eq_or_lt.elim (· ▸ le_rfl) fun _ => by have := q k (by omega); omega, fun k _ => by have := q k (by omega); omega⟩
    · exact ⟨by omega, fun k m => m.eq_or_lt.elim (by rintro rfl; omega) fun _ => q k (by omega), r⟩

/-- The router's numbers fit their planes. -/
structure Ranks (w : Layer) (L : ℕ → ℤ) : Prop where
  logits : ∀ k < 256, |L k| ≤ 2 ^ 41 + 2 ^ 40
  lift : |word w "words/lift"| ≤ 2 ^ 41
  grade : ∀ k < 256, 0 ≤ word w "words/by_sigmoid" * sigmoidOf w L k + w "words/bonus" [k] ∧ word w "words/by_sigmoid" * sigmoidOf w L k + w "words/bonus" [k] < 2 ^ 14 - 1
  shares : ∀ r < 12, (0 ≤ mark w L r ∧ mark w L r < 2 ^ 24) ∧ (0 < total w L r ∧ total w L r ≤ 2 ^ 56) ∧ 2 ^ 32 * mark w L r / total w L r < 2 ^ 16
  addresses : ∀ b < 18, 0 ≤ ∑ r ∈ range 12, w "words/addresses" [b, r, ranked w L r] ∧ ∑ r ∈ range 12, w "words/addresses" [b, r, ranked w L r] ≤ 319
variable (w L)
def stepOf (r : ℕ) : ℤ := keyOf w L (ranked w L r) - if r < 11 then keyOf w L (ranked w L (r + 1)) + 1 else -2 ^ 51
def routerTables : List (String × (List ℕ → List (ℕ × ℤ))) := [("share", fun _ => sigmoidAt.fields (largest L 255 + sigmoidAt.offset) []), ("choice", fun _ => [(8, first L 255)]),
  ("lines", fun l => let k := l.getD 0 0; fineSigmoid.fields (lifted w L k + fineSigmoid.offset) (fineExp.fields (gap L k + fineExp.offset) [(66, keyOf w L k - keyOf w L (ranked w L 11) + 2 ^ 65)])),
  ("ranks", fun l => let r := l.getD 0 0; [(66, stepOf w L r), (12, sigmoidOf w L (ranked w L r)), (31, level w L r + 2 ^ 30), (23, powerOf L (ranked w L r)), (24, mark w L r),
    (16, 2 ^ 32 * mark w L r / total w L r), (56, 2 ^ 32 * mark w L r % total w L r), (56, total w L r - 1 - 2 ^ 32 * mark w L r % total w L r)]),
  ("near", fun l => let x := level w L (l.getD 0 0); let y := level w L (l.getD 1 0); [(40, 2 ^ 39 + 50 * y - 49 * x), (40, 2 ^ 39 + 49 * y - 50 * x), (1, near w L (l.getD 0 0) (l.getD 1 0))]),
  ("picks", fun l => [(1, if l.getD 1 0 = ranked w L (l.getD 0 0) then 1 else 0)]), ("shelves", fun l => [(1, if l.getD 1 0 = address w L (l.getD 0 0) / 8 then 1 else 0)]),
  ("spots", fun l => [(1, if l.getD 1 0 = address w L (l.getD 0 0) % 8 then 1 else 0)])]
variable {w L}
theorem hot_fill {key k n j} (hj : j < n) (h : ∀ l, Laid W ⟨.cell, i, key⟩ [a, s, t, k, l] [(1, if l = j then 1 else 0)]) : Hot W i key a s t k n j :=
  ⟨hj, fun l _ => spell_one.symm.trans ((h l).2.1 (by dsimp only; omega) (by dsimp only; omega))⟩
theorem Hot.holds {key} {u v : Var} {j} (h : Hot W i key a s t (e u) (v.top + 1) j) (H : Here B a s t e) (hv : 4 ≤ v.name ∧ u.name ≠ v.name := by simp) : (oneHot B i key u v).At W e := by
  refine ⟨List.forall_mem_singleton.2 ?_, List.forall_mem_singleton.2 fun k m => ?_, nofun⟩
  · have := h.pick H 1 hv
    simp only [Ex.val_sum, Ex.val_mul, Ex.val_one, mul_one] at this
    simp only [Ex.val_sub, Ex.val_sum, this, Ex.val_one, sub_self, dvd_zero]
  · values [hot, H.tok, Nat.lt_one_iff.1 m, h.2 _ (Nat.lt_succ_of_le (H.ok v))]; omega
end KL.Wide
