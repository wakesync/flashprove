-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecKit.lean: shared lemmas for the functions' debts: values, digits, small multiples of the prime, floors, roots, sums. -/
import KL.Spec
namespace KL.Spec
open Finset Function
variable {W W' : World} {e : Env}
/-! ## Values -/
@[simp] theorem Ex.val_num (c : ℤ) : (Ex.num c).val W e = c := rfl
@[simp] theorem Ex.val_cast (c : ℤ) : ((c : ℤ) : Ex).val W e = c := rfl
@[simp] theorem Ex.val_ofNat (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : Ex).val W e = (OfNat.ofNat n : ℤ) := rfl
@[simp] theorem Ex.val_zero : (0 : Ex).val W e = 0 := rfl
@[simp] theorem Ex.val_one : (1 : Ex).val W e = 1 := rfl
@[simp] theorem Ex.val_leaf (n ixs) : (Ex.leaf n ixs).val W e = W n (vals e ixs) := rfl
@[simp] theorem Ex.val_tie (a b) : (Ex.tie a b).val W e = if a.val e = b.val e then 1 else 0 := rfl
@[simp] theorem Ex.val_add (a b : Ex) : (a + b).val W e = a.val W e + b.val W e := rfl
@[simp] theorem Ex.val_mul (a b : Ex) : (a * b).val W e = a.val W e * b.val W e := rfl
@[simp] theorem Ex.val_neg (a : Ex) : (-a).val W e = -a.val W e := neg_one_mul _
@[simp] theorem Ex.val_sub (a b : Ex) : (a - b).val W e = a.val W e - b.val W e := by
  rw [sub_eq_add_neg, ← Ex.val_neg]; rfl
@[simp] theorem Ex.val_sum (v) (a : Ex) : (Ex.sum v a).val W e = ∑ i ∈ range (v.top + 1), a.val W (update e v i) := rfl
@[simp] theorem Ex.sums_nil (a : Ex) : a.sums [] = a := rfl
@[simp] theorem Ex.sums_cons (v vs) (a : Ex) : a.sums (v :: vs) = .sum v (a.sums vs) := rfl
@[simp] theorem Ex.val_total (l : List Ex) : (Ex.total l).val W e = (l.map (·.val W e)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a.val W e + ·) ih
theorem sum_map_range (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := rfl
@[simp] theorem vals_nil : vals e [] = [] := rfl
@[simp] theorem vals_cons (i l) : vals e (i :: l) = i.val e :: vals e l := rfl
@[simp] theorem vals_append (k l) : vals e (k ++ l) = vals e k ++ vals e l := List.map_append
@[simp] theorem Ix.val_num (n) : (Ix.num n).val e = n := rfl
@[simp] theorem Ix.val_one (v) : (Ix.on [v]).val e = e v := by simp [Ix.val]
theorem Ix.val_on (vs) : (Ix.on vs).val e = (radix vs).val e := rfl
@[simp] theorem Cell.val_plane (t : Cell) (k) : (t.plane k).val W e = t.bits W e k := rfl

/-- The tensors that an expression reads. -/
def Ex.names : Ex → List Nm
  | .leaf n _ => [n] | .add a b | .mul a b => a.names ++ b.names | .sum _ a => a.names | _ => []
theorem Ex.val_congr : ∀ (a : Ex) (e : Env), (∀ n ∈ a.names, W' n = W n) → a.val W' e = a.val W e
  | .num _, _, _ | .tie .., _, _ => rfl
  | .leaf n _, _, h => by simp [h n (by simp [names])]
  | .add a b, e, h | .mul a b, e, h => by
    simp only [val, a.val_congr e fun n m => h n (by simp [names, m]), b.val_congr e fun n m => h n (by simp [names, m])]
  | .sum _ a, _, h => sum_congr rfl fun _ _ => a.val_congr _ h

/-! ## Digits -/
/-- Bit k of an integer, in two's complement. -/
def bit (x : ℤ) (k : ℕ) : ℤ := x / 2 ^ k % 2
/-- The number that n planes from first on spell. -/
def spell (b : ℕ → ℤ) (first n : ℕ) : ℤ := ∑ k ∈ range n, 2 ^ k * b (first + k)
/-- A form on the planes from first on. -/
def weigh (b : ℕ → ℤ) (first : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c * b first + weigh b (first + 1) cs
def Bits (b : ℕ → ℤ) (n : ℕ) : Prop := ∀ k < n, b k = 0 ∨ b k = 1
variable {b b' : ℕ → ℤ} {w first n m k : ℕ} {x y : ℤ}
theorem Rules.At.bitsOf {R : Rules} (h : R.At W e) {t : Cell} (m : (t, n) ∈ R.bits) : Bits (t.bits W e) n := h.bits _ m
theorem Bits.le (h : Bits b w) (hk : k < w) : 0 ≤ b k ∧ b k ≤ 1 := by have := h k hk; omega
theorem bit_bits (x : ℤ) (n) : Bits (bit x) n := fun k _ => by unfold bit; omega
@[simp] theorem Cell.val_form (t : Cell) (cs) : ∀ first, (t.form first cs).val W e = weigh (t.bits W e) first cs := by
  induction cs with
  | nil => intro; rfl
  | cons c cs ih => intro f; simp [Cell.form, weigh, ih]
theorem weigh_range (f : ℕ → ℤ) (n first) : weigh b first ((List.range n).map f) = ∑ k ∈ range n, f k * b (first + k) := by
  induction n generalizing f first with
  | zero => rfl
  | succ n ih => simp only [List.range_succ_eq_map, List.map_cons, List.map_map, weigh, ih, sum_range_succ', comp, add_zero, add_assoc, add_comm 1]; ring
@[simp] theorem Cell.val_number (t : Cell) (first n) : (t.number first n).val W e = spell (t.bits W e) first n := by
  rw [Cell.number, Cell.val_form, weigh_range]; rfl
theorem weigh_congr {first' : ℕ} (cs : List ℤ) (h : ∀ k < cs.length, b (first + k) = b' (first' + k)) : weigh b first cs = weigh b' first' cs := by
  induction cs generalizing first first' with
  | nil => rfl
  | cons c cs ih =>
    have := h 0 (by simp)
    simp only [add_zero] at this
    simp only [weigh, this]
    rw [ih (first' := first' + 1) fun k hk => by simpa [add_assoc, add_comm 1] using h (k + 1) (by simpa using hk)]
/-- The least and the most of a form on bits. -/
theorem weigh_le (h : Bits b w) (cs : List ℤ) (hw : first + cs.length ≤ w) :
    (cs.map (min 0)).sum ≤ weigh b first cs ∧ weigh b first cs ≤ (cs.map (max 0)).sum := by
  induction cs generalizing first with
  | nil => simp [weigh]
  | cons c cs ih =>
    simp only [List.length_cons] at hw
    have := ih (first := first + 1) (by omega)
    rcases h first (by omega) with h | h <;> simp only [weigh, h, List.map_cons, List.sum_cons] <;> omega
@[simp] theorem spell_zero : spell b first 0 = 0 := rfl
@[simp] theorem spell_one : spell b first 1 = b first := by simp [spell]
theorem spell_add (n m) : spell b first (n + m) = spell b first n + 2 ^ n * spell b (first + n) m := by
  simp only [spell, sum_range_add, mul_sum, pow_add, mul_assoc, add_assoc]
theorem spell_succ (n) : spell b first (n + 1) = spell b first n + 2 ^ n * b (first + n) := sum_range_succ _ _
theorem spell_congr {first' : ℕ} (h : ∀ k < n, b (first + k) = b' (first' + k)) : spell b first n = spell b' first' n :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]
theorem Bits.spell (h : Bits b w) (first n) (hw : first + n ≤ w := by omega) : 0 ≤ spell b first n ∧ spell b first n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (by omega)
    rcases h (first + n) (by omega) with h | h <;> rw [spell_succ, h, pow_succ] <;> omega
theorem two_pow_pos (n : ℕ) : (0 : ℤ) < 2 ^ n := by positivity
theorem two_pow_le (h : n ≤ m) : (2 : ℤ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h
/-- A quotient and its remainder. -/
theorem floor_eq {q r d : ℤ} (h : x = r + d * q) (h0 : 0 ≤ r) (h1 : r < d) : x / d = q ∧ x % d = r :=
  (Int.ediv_emod_unique (by omega)).2 ⟨h.symm, h0, h1⟩
theorem Bits.floor (h : Bits b w) (hx : x = Spec.spell b first n + 2 ^ n * y) (hw : first + n ≤ w := by omega) : x / 2 ^ n = y :=
  (floor_eq hx (h.spell first n hw).1 (h.spell first n hw).2).1
/-- The planes are the bits of what they spell, whatever lies above. -/
theorem Bits.bit (h : Bits b w) (hx : x = Spec.spell b first n + 2 ^ n * y) (hk : k < n) (hw : first + n ≤ w := by omega) : b (first + k) = bit x k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have : x / 2 ^ k = b (first + k) + 2 * (Spec.spell b (first + k + 1) j + 2 ^ j * y) :=
    h.floor (first := first) (by rw [hx, show k + j + 1 = k + (1 + j) by omega, spell_add, spell_add, spell_one]; ring)
  have := h (first + k) (by omega)
  unfold Spec.bit; omega
theorem Bits.bit_spell (h : Bits b w) (hk : k < n) (hw : first + n ≤ w := by omega) : b (first + k) = Spec.bit (Spec.spell b first n) k :=
  h.bit (y := 0) (by simp) hk hw
theorem Bits.inj (h : Bits b w) (h' : Bits b' w) (hx : Spec.spell b' first n = Spec.spell b first n) (h1 : first ≤ k) (h2 : k < first + n)
    (hw : first + n ≤ w := by omega) : b' k = b k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [h.bit_spell (n := n) (by omega), h'.bit_spell (n := n) (by omega), hx]
theorem Bits.zero (h : Bits b w) (hx : Spec.spell b first n = 0) (hk : k < n) (hw : first + n ≤ w := by omega) : b (first + k) = 0 := by
  rw [h.bit_spell hk hw, hx]; simp [Spec.bit]
theorem bit_div (x : ℤ) (n k) : bit (x / 2 ^ n) k = bit x (n + k) := by
  rw [bit, bit, Int.ediv_ediv_of_nonneg (by positivity), pow_add]

/-! ## Small multiples of the prime -/
theorem prime_val : prime = 340282366920938463463374607393113505793 := by norm_num [prime]
theorem zero_of_small (h : prime ∣ x) (hx : |x| < prime) : x = 0 := Int.eq_zero_of_abs_lt_dvd h hx
theorem zero_of_le (h : prime ∣ x) (h1 : -2 ^ 127 ≤ x) (h2 : x ≤ 2 ^ 127) : x = 0 :=
  zero_of_small h (by rw [abs_lt, prime_val]; omega)
/-- A stored tensor is its definition. -/
theorem eq_of_small (h : prime ∣ x - y) (hx : 2 * |x| < prime) (hy : |y| ≤ 2 ^ 126) : x = y := by
  have := zero_of_small h (by have := abs_sub x y; rw [prime_val] at *; omega)
  omega
theorem abs_mul_le {A B : ℤ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B :=
  abs_mul x y ▸ mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
theorem abs_add_le' {A B : ℤ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x + y| ≤ A + B := (abs_add_le _ _).trans (add_le_add hx hy)
theorem abs_sum_le {f : ℕ → ℤ} {A : ℤ} (h : ∀ i < n, |f i| ≤ A) : |∑ i ∈ range n, f i| ≤ n * A := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul (range n) _ A fun i hi => h i (mem_range.1 hi)
/-- An entry rule: one of two small factors is 0. -/
theorem never {A B : ℤ} (h : prime ∣ x * y) (hx : |x| ≤ A) (hy : |y| ≤ B) (hp : A * B ≤ 2 ^ 127 := by norm_num) : x = 0 ∨ y = 0 :=
  mul_eq_zero.1 (zero_of_small h ((abs_mul_le hx hy).trans_lt (hp.trans_lt (by norm_num [prime]))))
theorem Bits.abs_spell (h : Bits b w) (first n) (hw : first + n ≤ w := by omega) : |Spec.spell b first n| ≤ 2 ^ n := by
  have := h.spell first n hw; rw [abs_le]; omega
theorem abs_div_le {A d : ℤ} (hd : 0 < d) (h : |x| ≤ d * A) : |x / d| ≤ A := by
  rw [abs_le] at *
  exact ⟨Int.le_ediv_of_mul_le hd (by linarith [h.1]), Int.ediv_le_of_le_mul hd (by linarith [h.2])⟩

/-! ## Roots, one-hots, Cauchy-Schwarz -/
theorem sqrt_eq {r s : ℤ} (h : x = r * r + s) (hr : 0 ≤ r) (h0 : 0 ≤ s) (h1 : s ≤ 2 * r) : Int.sqrt x = r := by
  lift r to ℕ using hr
  lift s to ℕ using h0
  rw [h, Int.sqrt, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, Nat.sqrt_add_eq r (by omega)]
theorem exists_of_sum_ne {f : ℕ → ℤ} (h : ∑ i ∈ range n, f i ≠ 0) : ∃ i < n, f i ≠ 0 := by
  simpa using exists_ne_zero_of_sum_ne_zero h
theorem Bits.sum (h : Bits b n) : 0 ≤ ∑ i ∈ range n, b i ∧ ∑ i ∈ range n, b i ≤ n :=
  ⟨sum_nonneg fun i hi => (h.le (mem_range.1 hi)).1, by simpa using sum_le_card_nsmul (range n) _ 1 fun i hi => (h.le (mem_range.1 hi)).2⟩
theorem Bits.one_hot (h : Bits b n) (hs : ∑ i ∈ range n, b i = 1) : ∃ j < n, ∀ i < n, b i = if i = j then 1 else 0 := by
  obtain ⟨j, hj, h1⟩ := exists_of_sum_ne (hs.trans_ne one_ne_zero)
  have h1 := (h j hj).resolve_left h1
  rw [← add_sum_erase _ _ (mem_range.2 hj), h1, add_eq_left, sum_eq_zero_iff_of_nonneg fun i hi => (h.le (by simp_all)).1] at hs
  exact ⟨j, hj, fun i hi => by split_ifs with e; exacts [e ▸ h1, hs i (by simp [*])]⟩
theorem sum_hot {j : ℕ} (hj : j < n) (h : ∀ i < n, b i = if i = j then 1 else 0) (f : ℕ → ℤ) : ∑ i ∈ range n, b i * f i = f j := by
  rw [sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]]; simp [hj]
theorem cauchy {f g : ℕ → ℤ} {A : ℤ} (hA : 0 ≤ A) (h : (∑ i ∈ range n, f i ^ 2) * ∑ i ∈ range n, g i ^ 2 ≤ A ^ 2) : |∑ i ∈ range n, f i * g i| ≤ A :=
  abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ f g).trans h) hA
end KL.Spec
