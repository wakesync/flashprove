-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordOk.lean: the words are the field, their loops are the plain ones, and the evaluator on them gives sumT. -/
import KL.RunTermOk
import KL.WordRun
import HashCoreProof.F128.Prime
set_option exponentiation.threshold 400
namespace KL.Word
open KL.Run hiding rd
open HashCore.F128 Finset Function
local notation "P" => 340282366920938463463374607393113505793

def toZ (a : W) : ZMod p128 := a.val
theorem cast_mod (n : ℕ) : ((n % P : ℕ) : ZMod p128) = n := p128_eq ▸ ZMod.natCast_mod n p128
theorem toZ_inj : Injective toZ := fun a b h => W.ext (by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [p128_eq, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at this)
theorem toZ_ofNat (n : ℕ) : toZ (ofNat n) = n := by rw [toZ, val_ofNat, cast_mod]
def ofZ (z : ZMod p128) : W := ofNat z.val
theorem toZ_ofZ (z) : toZ (ofZ z) = z := by rw [ofZ, toZ_ofNat, ZMod.natCast_zmod_val]
theorem cast_P : ((P : ℕ) : ZMod p128) = 0 := p128_eq ▸ ZMod.natCast_self p128
theorem toZ_add (a b : W) : toZ (a + b) = toZ a + toZ b := by simp only [toZ, val_add, cast_mod, Nat.cast_add]
theorem toZ_mul (a b : W) : toZ (a * b) = toZ a * toZ b := by simp only [toZ, val_mul, cast_mod, Nat.cast_mul]
theorem toZ_sub (a b : W) : toZ (a - b) = toZ a - toZ b := by simp only [toZ, val_sub, cast_mod, Nat.cast_add, Nat.cast_sub b.val_lt.le, cast_P]; ring
theorem toZ_int (z : ℤ) : toZ z = z := by
  refine (toZ_ofNat (z % P).toNat).trans ?_
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), show (P : ℤ) = p128 from congrArg Nat.cast p128_eq.symm]
  exact ZMod.intCast_mod z p128
/-- The field whose sum, difference and product are those of Word. -/
noncomputable instance : Field W :=
  letI : Neg W := ⟨fun a => ofZ (-toZ a)⟩; letI : Inv W := ⟨fun a => ofZ (toZ a)⁻¹⟩; letI : Div W := ⟨fun a b => ofZ (toZ a / toZ b)⟩
  letI : SMul ℕ W := ⟨fun n a => ofZ (n • toZ a)⟩; letI : SMul ℤ W := ⟨fun n a => ofZ (n • toZ a)⟩
  letI : SMul ℚ≥0 W := ⟨fun n a => ofZ (n • toZ a)⟩; letI : SMul ℚ W := ⟨fun n a => ofZ (n • toZ a)⟩
  letI : Pow W ℕ := ⟨fun a n => ofZ (toZ a ^ n)⟩; letI : Pow W ℤ := ⟨fun a n => ofZ (toZ a ^ n)⟩
  letI : NatCast W := ⟨ofNat⟩; letI : NNRatCast W := ⟨fun q => ofZ q⟩; letI : RatCast W := ⟨fun q => ofZ q⟩
  toZ_inj.field toZ Nat.cast_zero Nat.cast_one toZ_add toZ_mul (fun _ => toZ_ofZ _) toZ_sub (fun _ => toZ_ofZ _) (fun _ _ => toZ_ofZ _) (fun _ _ => toZ_ofZ _)
    (fun _ _ => toZ_ofZ _) (fun _ _ => toZ_ofZ _) (fun _ _ => toZ_ofZ _) (fun _ _ => toZ_ofZ _) (fun _ _ => toZ_ofZ _) toZ_ofNat toZ_int (fun _ => toZ_ofZ _) (fun _ => toZ_ofZ _)
/-- **The words are ZMod p.** -/
noncomputable def words : W ≃+* ZMod p128 := ⟨⟨toZ, ofZ, fun _ => toZ_inj (toZ_ofZ _), toZ_ofZ⟩, toZ_mul, toZ_add⟩

/-! ## Loops -/

theorem succ_n {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 ∧ i.toNat < n.toNat := by
  have := UInt64.lt_iff_toNat_lt.1 h; have := n.toNat_lt; rw [UInt64.toNat_add]; simp; omega
theorem low_plus {s0 s1 s2 t0 t1 t2 : UInt64} {a : W}
    (h : t0.toNat + 2 ^ 64 * t1.toNat + 2 ^ 128 * t2.toNat = s0.toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat + (a.lo.toNat + 2 ^ 64 * a.hi.toNat)) :
    low t0 t1 t2 = low s0 s1 s2 + a := W.ext (by rw [val_add, low_val, low_val, h, Nat.mod_add_mod]; rfl)
theorem someU_eq (c : ℕ → Bool) (g : ℕ → W) (n : UInt64) (m : ℕ) : ∀ i s0 s1 s2 : UInt64, i.toNat + m = n.toNat → s2.toNat + m < 2 ^ 63 →
    someU (c ·.toNat) (g ·.toNat) n i s0 s1 s2 = sumFrom (fun i => if c i then g i else 0) m i.toNat (low s0 s1 s2) := by
  induction m with
  | zero => intro i s0 s1 s2 h _; rw [someU, dif_neg fun l => by have := succ_n l; omega]; rfl
  | succ m ih =>
    intro i s0 s1 s2 h h'
    have l : i < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have := succ_n l
    obtain ⟨t0, t1, t2, e, h1, h2⟩ := plus_ok s0 s1 s2 (g i.toNat).lo (g i.toNat).hi (someU (c ·.toNat) (g ·.toNat) n (i + 1)) (by omega)
    rw [someU, dif_pos l, sumFrom]
    split
    · rw [e, ih _ _ _ _ (by omega) (by omega), low_plus h1, this.1]
    · rw [ih _ _ _ _ (by omega) (by omega), this.1, add_zero]
theorem sumU_eq (g : ℕ → W) (n : UInt64) (m : ℕ) : ∀ i s0 s1 s2 : UInt64, i.toNat + m = n.toNat → s2.toNat + m < 2 ^ 63 →
    sumU (g ·.toNat) n i s0 s1 s2 = sumFrom g m i.toNat (low s0 s1 s2) := by
  induction m with
  | zero => intro i s0 s1 s2 h _; rw [sumU, dif_neg fun l => by have := succ_n l; omega]; rfl
  | succ m ih =>
    intro i s0 s1 s2 h h'
    have l : i < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have := succ_n l
    obtain ⟨t0, t1, t2, e, h1, h2⟩ := plus_ok s0 s1 s2 (g i.toNat).lo (g i.toNat).hi (sumU (g ·.toNat) n (i + 1)) (by omega)
    rw [sumU, dif_pos l, sumFrom, e, ih _ _ _ _ (by omega) (by omega), low_plus h1, this.1]
theorem dotU_eq (g k : ℕ → W) (n : UInt64) (m : ℕ) : ∀ i t0 t1 t2 t3 t4 : UInt64, i.toNat + m = n.toNat → t4.toNat + m < 2 ^ 27 →
    dotU (g ·.toNat) (k ·.toNat) n i t0 t1 t2 t3 t4 = sumFrom (fun i => g i * k i) m i.toNat (red t0 t1 t2 t3 t4) := by
  induction m with
  | zero => intro i _ _ _ _ _ h _; rw [dotU, dif_neg fun l => by have := succ_n l; omega]; rfl
  | succ m ih =>
    intro i t0 t1 t2 t3 t4 h h'
    have l : i < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have := succ_n l
    obtain ⟨u0, u1, u2, u3, e, h0⟩ := wide_ok (g i.toNat) (k i.toNat) t0 t1 fun u0 u1 u2 u3 => plus t2 t3 t4 u2 u3 (dotU (g ·.toNat) (k ·.toNat) n (i + 1) u0 u1)
    obtain ⟨v2, v3, v4, e', h1, h2⟩ := plus_ok t2 t3 t4 u2 u3 (dotU (g ·.toNat) (k ·.toNat) n (i + 1) u0 u1) (by omega)
    rw [dotU, dif_pos l, sumFrom, e, e', ih _ _ _ _ _ _ (by omega) (by omega), this.1]
    congr 1
    refine W.ext ?_
    rw [val_add, val_mul, red_val _ _ _ _ _ (by omega), red_val _ _ _ _ _ (by omega), ← Nat.add_mod]
    simp only [num, UInt64.toNat_zero] at h0 ⊢
    congr 1; omega

/-! ## Packed arrays -/

theorem uget_eq (b : ByteArray) (u h) : (b.uget u h).toNat = byte b u.toNat := by
  obtain ⟨d⟩ := b; exact congrArg UInt8.toNat (getElem!_pos d u.toNat h).symm
theorem ustep {u v : USize} {m : ℕ} (h : u.toNat + m ≤ v.toNat) (k : USize) {K : ℕ} (hk : k.toNat = K) (hm : K < m) : (u + k).toNat = u.toNat + K := by
  have := v.toNat_lt_size
  rw [USize.toNat_add, hk, Nat.mod_eq_of_lt (by simp only [USize.size] at this; omega)]
/-- As in QuickProof/RunHash.lean. -/
theorem or_shift (a : UInt64) (x : UInt8) (k : UInt64) (K : ℕ) {A : ℕ} (ha : a.toNat = A ∧ A < 2 ^ K) (hk : k.toNat = K) (hK : K ≤ 56) :
    (a ||| (x.toUInt64 <<< k)).toNat = A + 2 ^ K * x.toNat ∧ A + 2 ^ K * x.toNat < 2 ^ (K + 8) := by
  have hx := x.toNat_lt
  have h1 : 2 ^ K * x.toNat < 2 ^ 64 := (Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by omega) hK) hx (by omega)).trans_eq (by decide)
  refine ⟨?_, by rw [pow_add]; nlinarith [ha.2]⟩
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hk, ha.1, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (show K < 64 by omega),
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h1, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha.2, Nat.add_comm]
theorem rd_n (b : ByteArray) (u h) (h' : u.toNat + 8 ≤ b.usize.toNat) : (rd b u h).toNat = bytes b 8 u.toNat := by
  refine (or_shift _ _ _ 56 (or_shift _ _ _ 48 (or_shift _ _ _ 40 (or_shift _ _ _ 32 (or_shift _ _ _ 24 (or_shift _ _ _ 16 (or_shift _ _ _ 8
    ⟨UInt8.toNat_toUInt64 _, UInt8.toNat_lt _⟩ rfl (by omega)) rfl (by omega)) rfl (by omega)) rfl (by omega)) rfl (by omega)) rfl (by omega)) rfl (by omega)).1.trans ?_
  simp only [uget_eq, bytes, ustep h' 1 (K := 1) (by simp) (by omega), ustep h' 2 (K := 2) (by simp) (by omega), ustep h' 3 (K := 3) (by simp) (by omega),
    ustep h' 4 (K := 4) (by simp) (by omega), ustep h' 5 (K := 5) (by simp) (by omega), ustep h' 6 (K := 6) (by simp) (by omega), ustep h' 7 (K := 7) (by simp) (by omega), add_assoc, Nat.reduceAdd]
  omega
theorem bytes_lt (b : ByteArray) : ∀ n o, bytes b n o < 256 ^ n
  | 0, _ => by simp [bytes]
  | n + 1, o => by have := bytes_lt b n (o + 1); have := (b.get! o).toNat_lt; rw [bytes, byte, pow_succ]; omega
theorem bytes_add (b : ByteArray) (m) : ∀ n o, bytes b (m + n) o = bytes b n o + 256 ^ n * bytes b m (o + n)
  | 0, _ => by simp [bytes]
  | n + 1, o => by rw [← add_assoc, bytes, bytes, bytes_add b m n, add_assoc o, add_comm 1]; ring
theorem bytes_digits (b : ByteArray) : ∀ n o w, (∀ i < n, byte b (o + i) = w / 256 ^ i % 256) → bytes b n o = w % 256 ^ n
  | 0, _, _, _ => by simp [bytes, Nat.mod_one]
  | n + 1, o, w, h => by
    rw [bytes, bytes_digits b n _ (w / 256) fun i hi => by rw [add_assoc, h _ (by omega), Nat.div_div_eq_div_mul, add_comm 1, pow_succ'], pow_succ', Nat.mod_mul]
    simpa using h 0 (by omega)
theorem slow (b : ByteArray) (j o : UInt64) : (rdSlow b j o).toNat = bytes b 8 (16 * j.toNat + o.toNat) := by
    have := bytes_lt b 8 (16 * j.toNat + o.toNat); simp only [rdSlow, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem lo_n (b : ByteArray) (j : UInt64) : (lo b j).toNat = bytes b 8 (16 * j.toNat) := by
    unfold lo; split
    · rename_i h; have := fits h; rw [rd_n _ _ _ (by omega), this.1]
    · exact slow b j 0
theorem hi_n (b : ByteArray) (j : UInt64) : (hi b j).toNat = bytes b 8 (16 * j.toNat + 8) := by
    unfold hi; split
    · rename_i h; have := fits h; have e := ustep (this.1 ▸ this.2) 8 (K := 8) (by simp) (by omega); rw [rd_n _ _ _ (by omega), e, this.1]
    · exact slow b j 8
/-- **An element of a packed array is the number of its 16 bytes.** -/
theorem get_val (b : ByteArray) (j : UInt64) : (get b j).val = bytes b 16 (16 * j.toNat) % P := by
  refine (fin_ok _ _ 0 (by have := (lo b j).toNat_lt; have := (hi b j).toNat_lt; rw [UInt64.toNat_zero]; omega)).trans ?_
  rw [lo_n, hi_n, bytes_add b 8 8, UInt64.toNat_zero, mul_zero, add_zero, show 256 ^ 8 = 2 ^ 64 by norm_num]
theorem byte_uset (b : ByteArray) (u x h o) : byte (b.uset u x h) o = if o = u.toNat then x.toNat else byte b o := by
  cases b; simp only [ByteArray.uset, byte, ByteArray.get!, Array.uset, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_set, eq_comm (a := o)]
  split <;> rfl
theorem byte_wr4 {b : ByteArray} {u v : USize} {w h} {s : ℕ} (e : u.toNat = s) (h' : s + 4 ≤ v.toNat) (o) :
    byte (wr4 b u w h) o = if s ≤ o ∧ o < s + 4 then w.toNat / 256 ^ (o - s) % 256 else byte b o := by
  subst e
  simp only [wr4, byte_uset, ustep h' 1 (K := 1) (by simp) (by omega), ustep h' 2 (K := 2) (by simp) (by omega), ustep h' 3 (K := 3) (by simp) (by omega)]
  split_ifs <;> first | omega | simp [*, Nat.shiftRight_eq_div_pow]
theorem size_put (b j x y) : (write b j x y).size = b.size := by unfold write; split <;> simp only [size_wr4]
theorem size_set (b j a) : (set b j a).size = b.size := size_put ..
theorem bytes_congr {b b' : ByteArray} : ∀ n o, (∀ i, o ≤ i → i < o + n → byte b i = byte b' i) → bytes b n o = bytes b' n o
  | 0, _, _ => rfl
  | n + 1, o, h => by rw [bytes, bytes, h o le_rfl (by omega), bytes_congr n _ fun i _ _ => h i (by omega) (by omega)]
theorem byte_put (b : ByteArray) (j x y : UInt64) (hb : b.size < 2 ^ 32) (h : 16 * j.toNat + 16 ≤ b.size) (o) : byte (write b j x y) o = if 16 * j.toNat + 12 ≤ o ∧ o < 16 * j.toNat + 12 + 4 then y.toNat / 2 ^ 32 / 256 ^ (o - (16 * j.toNat + 12)) % 256 else
      if 16 * j.toNat + 8 ≤ o ∧ o < 16 * j.toNat + 8 + 4 then y.toNat / 256 ^ (o - (16 * j.toNat + 8)) % 256 else
      if 16 * j.toNat + 4 ≤ o ∧ o < 16 * j.toNat + 4 + 4 then x.toNat / 2 ^ 32 / 256 ^ (o - (16 * j.toNat + 4)) % 256 else
      if 16 * j.toNat ≤ o ∧ o < 16 * j.toNat + 4 then x.toNat / 256 ^ (o - 16 * j.toNat) % 256 else byte b o := by
  have e : b.usize.toNat = b.size := USize.toNat_ofNat_of_lt_32 hb
  have l : j < b.usize.toUInt64 >>> 4 := UInt64.lt_iff_toNat_lt.2 (by
    rw [UInt64.toNat_shiftRight, USize.toNat_toUInt64, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow]; omega)
  obtain ⟨f1, f2⟩ := fits l
  have s (k : USize) (K) (hk : k.toNat = K) (hm : K < 16) := (ustep (f1 ▸ f2) k hk hm).trans (congrArg (· + K) f1)
  rw [write, dif_pos l, byte_wr4 (v := b.usize) (s 12 12 (by simp) (by omega)) (by omega), byte_wr4 (v := b.usize) (s 8 8 (by simp) (by omega)) (by omega),
      byte_wr4 (v := b.usize) (s 4 4 (by simp) (by omega)) (by omega), byte_wr4 (v := b.usize) f1 (by omega), hi32_n, hi32_n]
theorem get_set (b : ByteArray) (j : UInt64) (a : W) (hb : b.size < 2 ^ 32) (h : 16 * j.toNat + 16 ≤ b.size) (i : UInt64) : get (set b j a) i = if i = j then a else get b i := by
  have key (o) : byte (set b j a) o = _ := byte_put b j a.lo a.hi hb h o
  refine W.ext ?_
  rw [get_val]
  split
  · rename_i h; subst h
    have := a.lo.toNat_lt; have := a.hi.toNat_lt
    rw [← Nat.mod_eq_of_lt a.val_lt, W.val, bytes_add _ 12 4, bytes_add _ 8 4, bytes_add _ 4 4,
      bytes_digits _ 4 (_ + 4 + 4 + 4) (a.hi.toNat / 2 ^ 32) fun q _ => by rw [key, if_pos (by omega), Nat.add_sub_cancel_left],
      bytes_digits _ 4 (_ + 4 + 4) a.hi.toNat fun q _ => by rw [key, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left],
      bytes_digits _ 4 (_ + 4) (a.lo.toNat / 2 ^ 32) fun q _ => by rw [key, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left],
      bytes_digits _ 4 _ a.lo.toNat fun q _ => by rw [key, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]]
    generalize a.lo.toNat = x, a.hi.toNat = y at *
    rw [show x + 2 ^ 64 * y = x % 256 ^ 4 + 256 ^ 4 * (x / 2 ^ 32 % 256 ^ 4 + 256 ^ 4 * (y % 256 ^ 4 + 256 ^ 4 * (y / 2 ^ 32 % 256 ^ 4))) by omega]
  · rename_i h
    have : i.toNat ≠ j.toNat := mt UInt64.toNat_inj.1 h
    rw [get_val, bytes_congr (b' := b) 16 _ fun o _ _ => by rw [key, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]]
theorem size_zeros (n) : (zeros n).size = n := by
  induction n using zeros.induct <;> rw [zeros] <;> simp_all <;> omega
theorem makeU_get (f : UInt64 → W) (n : UInt64) (x : UInt64) (m : ℕ) : ∀ (i : UInt64) (b : ByteArray), i.toNat + m = n.toNat → b.size = 16 * n.toNat → b.size < 2 ^ 32 →
    get (makeU f n i b) x = if i.toNat ≤ x.toNat ∧ x.toNat < n.toNat then f x else get b x := by
  induction m with
  | zero => intro i b h _ _; rw [makeU, dif_neg fun l => by have := succ_n l; omega, if_neg (by omega)]
  | succ m ih =>
    intro i b h h1 h2
    have l : i < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have := succ_n l
    rw [makeU, dif_pos l, ih _ _ (by omega) (by rwa [size_set]) (by rwa [size_set]), get_set _ _ _ h2 (by omega)]
    by_cases e : x = i
    · simp [e, this]
    · have : x.toNat ≠ i.toNat := mt UInt64.toNat_inj.1 e
      rw [if_neg e]; congr 1; simp only [eq_iff_iff]; omega

theorem lookU_eq (b g) (n : UInt64) (m : ℕ) : ∀ i s0 s1 s2 : UInt64, i.toNat + m = n.toNat → s2.toNat + m < 2 ^ 63 →
    lookU b g n i s0 s1 s2 = sumFrom (fun i => get b (g i.toUInt64)) m i.toNat (low s0 s1 s2) := by
  induction m with
  | zero => intro i s0 s1 s2 h _; rw [lookU, dif_neg fun l => by have := succ_n l; omega]; rfl
  | succ m ih =>
    intro i s0 s1 s2 h h'
    have l : i < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have := succ_n l
    obtain ⟨t0, t1, t2, e, h1, h2⟩ := plus_ok s0 s1 s2 (lo b (g i)) (hi b (g i)) (lookU b g n (i + 1)) (by omega)
    rw [lookU, dif_pos l, sumFrom, e, ih _ _ _ _ (by omega) (by omega), this.1, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    refine congrArg _ (W.ext ?_)
    rw [val_add, low_val, low_val, h1, get_val, bytes_add b 8 8, ← lo_n, ← hi_n, ← Nat.add_mod]; rfl
theorem low0 : low 0 0 0 = 0 := W.ext (by rw [low_val]; rfl)
theorem red0 : red 0 0 0 0 0 = 0 := W.ext (by rw [red_val _ _ _ _ _ (by decide)]; rfl)
instance : Loops.Ok W where
  sum g n lo := by
    simp only [Loops.sum]; split
    · rw [sumU_eq g _ n _ _ _ _ (by rw [to64, to64] <;> omega) (by simp; omega), to64 (by omega), low0]
    · rfl
  dot g h n := by
    simp only [Loops.dot]; split
    · rw [dotU_eq g h _ n _ _ _ _ _ _ (by rw [to64 (by omega)]; simp) (by simpa), red0]; rfl
    · rfl
  some c g n := by
    have : sumFrom (fun i => if c i then g i else 0) n 0 0 = addIf c g n 0 := by simp [@sumFrom_zero W _ Loops.plain _, @addIf_eq W _ Loops.plain _]
    simp only [Loops.some, ← this]; split
    · rw [someU_eq c g _ n _ _ _ _ (by rw [to64 (by omega)]; simp) (by simp; omega), low0]; rfl
    · rfl
  sum64 g n h := by simpa [low0, Loops.sum64] using sumU_eq (g ·.toUInt64) n n.toNat 0 0 0 0 (by simp) (by simp; omega)
  dot64 g k n h := by simpa [red0, Loops.dot64] using dotU_eq (g ·.toUInt64) (k ·.toUInt64) n n.toNat 0 0 0 0 0 0 (by simp) (by simpa)
  look b g n h := (lookU_eq b g n n.toNat 0 0 0 0 (by simp) (by simp; omega)).trans (by rw [low0]; rfl)
  keep c a := by
    cases c
    · simp only [Loops.keep, either, pick0 (show (false.toUInt64 &&& 1).toNat = 0 from rfl)]; rfl
    · simp only [Loops.keep, either, pick1 (show (true.toUInt64 &&& 1).toNat = 1 from rfl)]; rfl
  sign t a := by
    have := odd_n t
    simp only [Loops.sign, either]; split
    · simp only [pick1 (show (t &&& 1).toNat = 1 by omega)]
    · simp only [pick0 (show (t &&& 1).toNat = 0 by omega)]
  get n f i h h' := (makeU_get _ _ i n 0 _ (by rw [to64 (by omega)]; simp) (by rw [size_zeros, to64 (by omega)]) (by rw [size_zeros]; omega)).trans
    (if_pos (by rw [to64 (by omega)]; simpa))

/-! ## The evaluator -/

theorem map_sumT {F K : Type} [CommRing F] [CommRing K] (φ : F →+* K) (σ : Leaves F) (ρ : Coins F) (e : Env) (ts : List Term) :
    φ (sumT σ e ts ρ) = sumT (fun i l => φ (σ i l)) e ts fun k j => φ (ρ k j) := by
  have h1 (f : Env → F) (vs : List Var) : ∀ e, φ (sumOver vs f e) = sumOver vs (fun e => φ (f e)) e := by
    induction vs <;> simp [sumOver, *]
  simp only [sumT, map_list_sum, List.map_map, comp_def, Term.val, map_mul, map_intCast, h1]
  congr! with t
  refine congrArg (_ * sumOver t.bound · e) (funext fun e => ?_)
  simp only [prodF, map_list_prod, List.map_map, comp_def]
  congr! with f
  cases f.1 <;> simp [Head.val, apply_ite φ]
/-- The program: terms on words. -/
def evalW (s : Store W) (params : List Var) (ts : List (Term × List Go)) : Array W := s.eval params ts
/-- **The evaluator on words gives sumT in ZMod p**, whatever the hints. -/
theorem evalW_eq {e : Env} (he : Ok e) {params} (h0 : ∀ v ∉ params, e v = 0) (s : Store W) (ts) :
    (evalW s params ts)[flat (tops params) (params.map e)]?.map toZ = some (sumT (fun i l => toZ (s.σ i l)) e (ts.map (·.1)) fun k j => toZ (s.ρ k j)) :=
  (congrArg (Option.map toZ) (s.eval_env he h0 ts)).trans (congrArg some (map_sumT words.toRingHom ..))
def σW (s : View W) : Leaves (ZMod p128) := fun i l => toZ (s.σ i l)
def ρW (s : View W) : Coins (ZMod p128) := fun k j => toZ (s.ρ k j)
/-- Digits of pages of 256 lines, and what they spell. -/
def paged : Rep W → Bool | .vec (n :: 255 :: rest) _ => 4096 ≤ n ∧ rest.length ≤ 1 | _ => false
def laid : Rep W → Array W | .form f => f.t.get.get | .tab _ d => d | _ => #[]
/-- A large leaf on these is made when it is first read. -/
def defineW (s : View W) (params : List Var) (ts : List Term) : Rep W :=
  if 2 ^ 20 ≤ volume (tops params) ∧ (ids ts).any fun i => paged (s.rep i) then
    .vec (tops params) (Vec.lazy (.mk fun _ => Task.spawn (prio := .max) fun _ => let d := laid (s.define params ts); Vec.of (d.getD · 0)))
  else s.define params ts
theorem paged_val (s : View W) (params ts l) : (defineW s params ts).val l = (s.define params ts).val l := by
  unfold defineW; split; swap; · rfl
  show (if inB l (tops params) then (laid (s.define params ts)).getD (flat (tops params) l) 0 else 0) = _
  unfold View.define; by_cases k : params.Nodup ∧ 4096 < volume (tops params); exacts [by rw [dif_pos k]; rfl, by rw [dif_neg k]; rfl]
theorem defineW_val (s : View W) {params} (hn : params.Nodup) (ts l) : (defineW s params ts).val l = bodyVal s.σ s.ρ params [] ts l := (paged_val ..).trans (congrFun (s.define_val hn ts) l)
def holdsW (s : View W) (ts : List Term) : Bool := (s.table (ts.flatMap Term.free).dedup ts).all (· = 0)
theorem defineW_eq (s : View W) {params} (hn : params.Nodup) (ts l) : toZ ((defineW s params ts).val l) = bodyVal (σW s) (ρW s) params [] ts l := by
  refine (congrArg toZ (defineW_val s hn ts l)).trans ?_
  simp only [bodyVal, clip, cube_nil]
  split
  · exact map_sumT words.toRingHom ..
  · exact Nat.cast_zero
/-- The right side is Claim.check. -/
theorem holdsW_eq (s : View W) (ts) : holdsW s ts = let free := (ts.flatMap Term.free).dedup
    (box (tops free)).all fun l => sumT (σW s) (envAt free l) ts (ρW s) = 0 := by
  rw [holdsW, ← Array.all_toList, s.table_list (List.nodup_dedup _), List.all_map]
  exact congrArg _ (funext fun l => decide_eq_decide.2 ((map_eq_zero_iff words words.injective).symm.trans (Eq.congr_left (map_sumT words.toRingHom ..))))
end KL.Word
