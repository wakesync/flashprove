-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Gains in a row, and batching under eq. -/
import Direct.Logic
import Direct.IndexBits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {α β J : Type} {s s' s'' : State} {n : ℕ} {δ δ' : Meanings → F}
theorem eqAtV_eq (r : List CoinV) : eqAtV r = eqBy (·.val 0) r := rfl
theorem wp_eqArray [Judge] {r : List CoinV} {Q} (one : n = 1 → r = []) (h : ∀ w : ArrV, w.shape = [n] → (∀ i < n, w [i] = eqAtV r i) → Q w s) :
    wp (eqArray.V r n) s Q := by
  unfold eqArray.V; split
  · obtain rfl := one ‹_›; subst n; exact wp_pure (h _ rfl fun _ _ => rfl)
  · exact wp_bind (wp_define fun y a b => wp_pure (h _ a fun i hi => b [i] (.cons hi .nil)))
theorem wp_coinArray {apart Q} (c : J → F) (a : J → ℕ → F) (h : ∀ (w : ArrV) u o, w.shape = [n] →
    ((∀ j, c j + ∑ i ∈ range n, w [i] * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < n, a j i = 0) → Q w (s.at u o)) :
    wp (coinArray.V [n] apart) s Q := by
  unfold coinArray.V
  simp only [List.prod_singleton]
  exact wp_bind (wp_batch c a fun k u o _ luck => wp_pure (h _ u o rfl (by simpa [Coin.shaped.V, digits.V] using luck)))
/-- Arrays that were fixed before vanish if they do so under eq at a fresh point. -/
theorem wp_point {Q} (y : J → ℕ → F) (h : ∀ (r : List CoinV) u o, r.length = n →
    ((∀ j, ∑ i ∈ range (2 ^ n), eqAtV r i * y j i = 0) → ∀ j, ∀ i < 2 ^ n, y j i = 0) → Q r (s.at u o)) : wp (V.point n false) s Q := by
  let z j i := if i < 2 ^ n then y j i else 0
  let A (r : List CoinV) j h := ∑ i ∈ range (2 ^ r.length), eqAtV r i * z j (2 ^ r.length * h + i)
  refine wp_mono (wp_mapM (fun done r s' => r.length = done.length ∧ (∃ u o, s' = s.at u o) ∧ ((∀ j h, A r j h = 0) → ∀ j i, z j i = 0))
    ⟨rfl, ⟨_, _, rfl⟩, fun g j i => by simpa [A, eqAtV] using g j i⟩ ?_) ?_
  · rintro done _ _ r _ - ⟨len, ⟨u, o, rfl⟩, back⟩
    refine wp_batch (fun q : J × ℕ => A r q.1 (2 * q.2)) (fun q _ => A r q.1 (2 * q.2 + 1) - A r q.1 (2 * q.2)) fun k u o size luck =>
      ⟨by simp [len], ⟨u, o, rfl⟩, fun g => back fun j h => ?_⟩
    have := luck (fun q => ?_) (j, h / 2)
    · have a := this.1; have b := this.2 0 one_pos
      rw [a, sub_zero] at b
      rcases Nat.mod_two_eq_zero_or_one h with e | e
      · rwa [show 2 * (h / 2) = h by omega] at a
      · rwa [show 2 * (h / 2) + 1 = h by omega] at b
    rw [← g q.1 q.2]
    simp only [A, List.length_append, List.length_singleton, pow_succ, mul_two, sum_range_add, range_one, sum_singleton, CoinV.entry, size, if_true,
      mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have a := eqBy_append (fun k : CoinV => k.val 0) [k] 0 (mem_range.1 hi)
    have b := eqBy_append (fun k : CoinV => k.val 0) [k] 1 (mem_range.1 hi)
    simp only [mul_zero, zero_add, mul_one, eqBy_cons, eqBy_nil] at a b
    rw [eqAtV_eq, eqAtV_eq, a, b]; simp; ring_nf
  · rintro r _ ⟨len, ⟨u, o, rfl⟩, back⟩
    rw [List.length_range] at len
    refine h r u o len fun g j i hi => (if_pos hi).symm.trans (back (fun j h => ?_) j i)
    simp only [A, len]
    rcases h with _ | h
    · exact (sum_congr rfl fun i hi => by simp [z, mem_range.1 hi]).trans (g j)
    · exact sum_eq_zero fun i _ => by simp only [z]; rw [if_neg (by rw [mul_add]; omega), mul_zero]
/-- The weights may add up to 1, so c stays beside each entry. -/
theorem wp_eqCoins {least Q} (c : J → F) (a : J → ℕ → F) (h : ∀ (w : ArrV) r u o, w.shape = [n] →
    ((∀ j, c j + ∑ i ∈ range n, w [i] * a j i = 0) → ∀ j, ∀ i < n, c j + a j i = 0) → Q (w, r) (s.at u o)) :
    wp (eqCoins.V n least) s Q := by
  unfold eqCoins.V; split
  · exact wp_bind (wp_coinArray c a fun w u o e luck => wp_pure (h w _ u o e fun g j i hi => by rw [(luck g j).1, (luck g j).2 i hi, add_zero]))
  refine wp_bind (wp_point (fun j i => c j + if i < n then a j i else 0) fun r u o len luck => wp_bind (wp_eqArray
    (fun e => List.length_eq_zero_iff.1 (by rw [len, e]; rfl)) fun w e is => wp_pure (h w _ u o e fun g j i hi => ?_)))
  refine (by rw [if_pos hi] : _ = _).trans (luck (fun j => ?_) j i (hi.trans_le (le_log2 n)))
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  rw [← len, eqAtV_eq, eqBy_total, len, one_mul, ← sum_subset (range_mono (le_log2 n)) fun i _ no => by rw [if_neg (by simpa using no), mul_zero]]
  exact (congrArg _ (sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi), is i (mem_range.1 hi), eqAtV_eq])).trans (g j)

/-! ## For every judge: luck counts if the judge is Sound -/
def Sure [j : Judge] : Prop := j = strict
theorem sure : Sure := rfl
variable [j : Judge]
theorem wp_batch_if {C} (c : J → F) (a : J → ℕ → F) (h : ∀ (k : CoinV) u o, k.size = n →
    (Sure → (∀ j, c j + ∑ i ∈ range n, k i * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < n, a j i = 0) → C k (s.at u o)) :
    wp (V.coins n (degreeRisk 1)) s C := by
  by_cases e : j = strict
  · subst e; exact wp_batch c a fun k u o x y => h k u o x fun _ => y
  · exact wp_coins_all fun k u o x _ => h k u o x (absurd · e)
theorem wp_coinArray_if {apart Q} (c : J → F) (a : J → ℕ → F) (h : ∀ (w : ArrV) u o, w.shape = [n] →
    (Sure → (∀ j, c j + ∑ i ∈ range n, w [i] * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < n, a j i = 0) → Q w (s.at u o)) :
    wp (coinArray.V [n] apart) s Q := by
  by_cases e : j = strict
  · subst e; exact wp_coinArray c a fun k u o x y => h k u o x fun _ => y
  · exact wp_bind (wp_coins_all fun k u o _ _ => wp_pure (h _ u o rfl (absurd · e)))
theorem wp_eqCoins_if {least Q} (c : J → F) (a : J → ℕ → F) (h : ∀ (w : ArrV) r u o, w.shape = [n] →
    (Sure → (∀ j, c j + ∑ i ∈ range n, w [i] * a j i = 0) → ∀ j, ∀ i < n, c j + a j i = 0) → Q (w, r) (s.at u o)) :
    wp (eqCoins.V n least) s Q := by
  by_cases e : j = strict
  · subst e; exact wp_eqCoins c a fun k r u o x y => h k r u o x fun _ => y
  refine wp_ite (fun _ => wp_bind (wp_coinArray_if c a fun w u o x _ => wp_pure (h w _ u o x (absurd · e)))) fun _ =>
    wp_then (wp_mapM (fun _ _ s' => ∃ u o, s' = s.at u o) ⟨_, _, rfl⟩ ?_) ?_
  · rintro _ _ _ _ _ - ⟨u, o, rfl⟩; exact wp_coins_all fun _ u o _ _ => ⟨u, o, rfl⟩
  · rintro r _ ⟨u, o, rfl⟩; exact wp_bind (wp_eqArray_if fun w x _ => wp_pure (h w _ u o x (absurd · e)))
end Readable.Direct
