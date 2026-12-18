-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DiagonalsCount.lean: the total of 2 ^ (rows that meet no column of a set), by a walk over windows of 11 columns. -/
import KL.Draws
namespace KL.Diag
open Finset

abbrev offs : List ℕ := [0, 1, 4, 9, 11]
/-- The weight of a row, from the columns that start at it: 2 if the columns 0, 1, 4, 9 and 11 are all outside the set. -/
def wt (v : ℕ) : ℕ := cond (Nat.beq (Nat.land v 2579) 0) 2 1
/-- Evaluates a. -/
noncomputable def force (a : ℕ) (k : ℕ → ℕ) : ℕ := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) a
/-- From the window x, all ways to go on by n columns. -/
noncomputable def walk (fin : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := Nat.rec fin (fun _ ih x => force (Nat.div x 2) fun y =>
  Nat.add (ih (Nat.add y 1024)) (Nat.mul (wt x) (ih y))) n
/-- The last four rows don't count the columns 7 to 10. -/
def tail (y : ℕ) : ℕ := wt y * wt (y / 2) * wt (y / 4) * wt (y / 8)
/-- The columns 0 to 6 come round again; each setting of them has a digit of its own. -/
def last (y : ℕ) : ℕ := Nat.shiftLeft (tail y) (201 * (y / 16))
noncomputable def total (n : ℕ) : ℕ := Nat.rec 0 (fun x ih => Nat.add ih (Nat.mod (Nat.shiftRight (walk last 124 x) (201 * (x % 128))) (2 ^ 201))) n
theorem total_le : Nat.ble (total 2048) (2 ^ 141) = true := by decide +kernel

theorem wt_eq (v : ℕ) : wt v = if ∃ d ∈ offs, v.testBit d then 1 else 2 := by
  have : v &&& 2579 = 0 ↔ ¬ ∃ d ∈ offs, v.testBit d := by
    constructor
    · rintro h ⟨d, hd, hv⟩
      have := congrArg (·.testBit d) h
      simp only [Nat.testBit_and, hv, Nat.zero_testBit] at this
      clear hv; revert this d; decide
    · refine fun h => Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < 12
      · have : ∀ i < 12, Nat.testBit 2579 i → i ∈ offs := by decide
        by_contra g
        simp only [Bool.not_eq_false, Bool.and_eq_true] at g
        exact h ⟨i, this i hi g.2, g.1⟩
      · rw [Nat.testBit_lt_two_pow (x := 2579) (lt_of_lt_of_le (by norm_num : 2579 < 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))), Bool.and_false]
  unfold wt
  split
  · next h => rw [show Nat.beq (Nat.land v 2579) 0 = false from Bool.eq_false_iff.2 fun g => this.1 (Nat.eq_of_beq_eq_true g) h]; rfl
  · next h => rw [show Nat.land v 2579 = 0 from this.2 h]; rfl
theorem wt_le (v : ℕ) : wt v ≤ 2 := by rw [wt_eq]; split <;> omega
theorem wt_mono {v v' : ℕ} (h : ∀ d < 12, v.testBit d → v'.testBit d) : wt v' ≤ wt v := by
  rw [wt_eq, wt_eq v]
  split_ifs with a b b <;> try omega
  obtain ⟨d, hd, hv⟩ := b
  exact absurd ⟨d, hd, h d (by clear hv; revert d; decide) hv⟩ a
theorem wt_mod (v : ℕ) : wt (v % 4096) = wt v := by
  have (d) (hd : d < 12) : (v % 4096).testBit d = v.testBit d := by simpa [hd] using Nat.testBit_mod_two_pow v 12 d
  exact le_antisymm (wt_mono fun d hd h => by rwa [this d hd]) (wt_mono fun d hd h => by rwa [← this d hd])
theorem walk_succ (fin : ℕ → ℕ) (n x : ℕ) : walk fin (n + 1) x = walk fin n (x / 2 + 1024) + wt x * walk fin n (x / 2) := by
  show force (x / 2) (fun y => walk fin n (y + 1024) + wt x * walk fin n y) = _
  cases x / 2 <;> rfl
theorem sum_two (f : ℕ → ℕ) (m : ℕ) : ∑ c ∈ range (2 * m), f c = ∑ c ∈ range m, (f (2 * c + 1) + f (2 * c)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [mul_add_one, sum_range_succ, sum_range_succ, sum_range_succ, ih]; omega
/-- The weight of n rows of u, times the end's. -/
def path (fin : ℕ → ℕ) (n u : ℕ) : ℕ := (∏ s ∈ range n, wt (u / 2 ^ s)) * fin (u / 2 ^ n)
theorem path_succ (fin : ℕ → ℕ) (n u : ℕ) : path fin (n + 1) u = wt u * path fin n (u / 2) := by
  simp only [path, prod_range_succ', pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, Nat.div_one]; ring
theorem walk_eq (fin : ℕ → ℕ) (n : ℕ) : ∀ x < 2048, walk fin n x = ∑ c ∈ range (2 ^ n), path fin n (x + 2048 * c) := by
  induction n with
  | zero => intro x _; simp [walk, path]
  | succ n ih =>
    intro x hx
    rw [walk_succ, ih _ (by omega), ih _ (by omega), pow_succ', sum_two, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    have one : wt (x + 2048 * (2 * c + 1)) = 1 := by
      rw [wt_eq, if_pos ⟨11, by simp, by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)⟩]
    rw [path_succ, path_succ, one, one_mul, ← wt_mod (x + 2048 * (2 * c)), show (x + 2048 * (2 * c)) % 4096 = x by omega]
    congr 3 <;> omega
theorem walk_sum (m : ℕ) (f : ℕ → ℕ → ℕ) (k : ℕ → ℕ) (n : ℕ) : ∀ x, walk (fun y => ∑ z ∈ range m, f z y * k z) n x = ∑ z ∈ range m, walk (f z) n x * k z := by
  induction n with
  | zero => intro; rfl
  | succ n ih => intro x; simp only [walk_succ, ih, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
theorem walk_congr {f g : ℕ → ℕ} (h : ∀ y < 2048, f y = g y) (n x : ℕ) (hx : x < 2048) : walk f n x = walk g n x := by
  induction n generalizing x with
  | zero => exact h x hx
  | succ n ih => rw [walk_succ, walk_succ, ih _ (by omega), ih _ (by omega)]
theorem walk_le {f : ℕ → ℕ} {b : ℕ} (h : ∀ y, f y ≤ b) (n : ℕ) : ∀ x, walk f n x ≤ 3 ^ n * b := by
  induction n with
  | zero => exact fun x => (h x).trans_eq (one_mul b).symm
  | succ n ih =>
    intro x
    have := ih (x / 2 + 1024)
    have := Nat.mul_le_mul (wt_le x) (ih (x / 2))
    rw [walk_succ, pow_succ, mul_right_comm]; omega
theorem digit {K : ℕ} (a : ℕ → ℕ) (h : ∀ z, a z < K) {j : ℕ} : ∀ m, j < m → (∑ z ∈ range m, a z * K ^ z) / K ^ j % K = a j
  | m + 1, hm => by
    have pos : 0 < K ^ j := pow_pos (Nat.zero_lt_of_lt (h 0)) _
    rw [sum_range_succ]
    obtain rfl | g := (Nat.le_of_lt_succ hm).eq_or_lt
    · have := FlashProve.Blocks.digits_lt a j fun z _ => h z
      simp only [mul_comm (K ^ _)] at this
      rw [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt this, zero_add, Nat.mod_eq_of_lt (h j)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt g
      rw [show a (j + k + 1) * K ^ (j + k + 1) = a (j + k + 1) * K ^ k * K * K ^ j by ring, Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right, digit a h _ g]
def ends (z y : ℕ) : ℕ := if y / 16 = z then tail y else 0
theorem ends_le (z y : ℕ) : ends z y ≤ 16 := by
  unfold ends; split
  · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (wt_le _) (wt_le _)) (wt_le _)) (wt_le _)
  · omega
theorem total_eq : ∀ n ≤ 2048, total n = ∑ x ∈ range n, walk (ends (x % 128)) 124 x
  | 0, _ => rfl
  | n + 1, hn => by
    rw [sum_range_succ, ← total_eq n (by omega)]
    show total n + walk last 124 n >>> (201 * (n % 128)) % 2 ^ 201 = _
    rw [walk_congr (g := fun y => ∑ z ∈ range 128, ends z y * (2 ^ 201) ^ z) (fun y hy => ?_) _ _ (by omega), walk_sum, Nat.shiftRight_eq_div_pow, pow_mul,
      digit (fun z => walk (ends z) 124 n) (fun z => (walk_le (ends_le z) _ _).trans_lt (by norm_num)) _ (by omega)]
    simp only [ends, ite_mul, zero_mul, sum_ite_eq, mem_range, show y / 16 < 128 by omega, if_true, ← pow_mul]
    exact Nat.shiftLeft_eq _ _
/-- The weight of a set of columns. -/
def weight (T : Fin 128 → Bool) : ℕ := ∏ s : Fin 128, if ∃ d ∈ offs, T ⟨(s + d) % 128, Nat.mod_lt _ (by norm_num)⟩ then 1 else 2
theorem weight_le (T : Fin 128 → Bool) {t : ℕ} (ht : t = Nat.ofBits T) : weight T ≤ path (ends (t % 128)) 124 (t + 2 ^ 128 * (t % 128)) := by
  have lt : t < 2 ^ 128 := ht ▸ Nat.ofBits_lt_two_pow T
  generalize hu : t + 2 ^ 128 * (t % 128) = u
  have bit (i) (h : u.testBit i) : T ⟨i % 128, Nat.mod_lt _ (by norm_num)⟩ := by
    rw [← hu, add_comm, Nat.testBit_two_pow_mul_add _ lt] at h
    split at h
    · next g => rw [ht, Nat.testBit_ofBits_lt _ _ g] at h; simpa only [Nat.mod_eq_of_lt g] using h
    · rw [show 128 = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ht, Nat.testBit_ofBits_lt _ _ (by omega)] at h
      convert h.2 using 2; exact Fin.ext (show i % 128 = i - 2 ^ 7 by omega)
  have : path (ends (t % 128)) 124 u = ∏ s ∈ range 128, wt (u / 2 ^ s) := by
    rw [path, ends, if_pos (by omega), tail]
    simp only [prod_range_succ (n := 127), prod_range_succ (n := 126), prod_range_succ (n := 125), prod_range_succ (n := 124), Nat.div_div_eq_div_mul, mul_assoc]
    norm_num
  rw [this, prod_range]
  refine prod_le_prod' fun s _ => ?_
  rw [wt_eq]
  split_ifs with a b b <;> try omega
  obtain ⟨d, hd, h⟩ := b
  rw [Nat.testBit_div_two_pow, add_comm] at h
  exact absurd ⟨d, hd, bit _ h⟩ a
theorem sum_paths {α : Type} (S : Finset α) (t w : α → ℕ) (inj : Function.Injective t) (lt : ∀ a, t a < 2 ^ 128)
    (h : ∀ a, w a ≤ path (ends (t a % 128)) 124 (t a + 2 ^ 128 * (t a % 128))) {N n : ℕ} (hN : N = 2048) (hn : n = 124) : ∑ a ∈ S, w a ≤ total N := by
  have e : total N = ∑ x ∈ range N, ∑ c ∈ range (2 ^ n), path (ends (x % 128)) n (x + 2048 * c) := by
    rw [total_eq _ hN.le, ← hn]
    exact sum_congr rfl fun x hx => walk_eq _ _ x (hN ▸ mem_range.1 hx)
  rw [e, ← sum_product' (f := fun x c => path (ends (x % 128)) n (x + 2048 * c))]
  let f (t : ℕ) : ℕ × ℕ := (t % 2048, t / 2048 + 2 ^ 117 * (t % 128))
  refine le_trans ?_ (sum_le_sum_of_subset (s := S.image fun a => f (t a)) fun q hq => ?_)
  · rw [sum_image fun a _ a' _ e => inj ?_]
    · refine sum_le_sum fun a _ => (h a).trans_eq ?_
      simp only [f]
      rw [hn, show t a % 2048 % 128 = t a % 128 by omega, show t a % 2048 + 2048 * (t a / 2048 + 2 ^ 117 * (t a % 128)) = t a + 2 ^ 128 * (t a % 128) by omega]
    · have := lt a; have := lt a'
      simp only [f, Prod.mk.injEq] at e
      omega
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hq
    have := lt a
    refine mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩ <;> simp only [f, hn] <;> omega
theorem bits_inj (n : ℕ) : Function.Injective (Nat.ofBits : (Fin n → Bool) → ℕ) := fun _ _ e => (Law.digits n).injective (Fin.ext e)
attribute [irreducible] total
theorem sum_weight (S : Finset (Fin 128 → Bool)) : ∑ T ∈ S, weight T ≤ 2 ^ 141 := by
  have h1 := sum_paths S Nat.ofBits weight (bits_inj 128) Nat.ofBits_lt_two_pow (fun T => weight_le T rfl) rfl rfl
  have h2 := Nat.le_of_ble_eq_true total_le
  exact le_trans h1 h2
end KL.Diag
