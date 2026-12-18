-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Word.lean: the field of 2 ^ 128 - 9 2 ^ 32 + 1 on two words. Imports nothing. mulHi and pick are those of Quick/Word.lean. -/
namespace KL.Word
set_option exponentiation.threshold 400

/-- The high half of x y. -/
@[inline] def mulHi (x y : UInt64) : UInt64 :=
  let xl := x &&& 0xFFFFFFFF; let xh := x >>> 32; let yl := y &&& 0xFFFFFFFF; let yh := y >>> 32
  let t := xh * yl + ((xl * yl) >>> 32)
  let w := (t &&& 0xFFFFFFFF) + xl * yh
  xh * yh + (t >>> 32) + (w >>> 32)
theorem lo32_n (t : UInt64) : (t &&& 0xFFFFFFFF).toNat = t.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
theorem hi32_n (t : UInt64) : (t >>> 32).toNat = t.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 32
theorem mulHi_n (x y : UInt64) : (mulHi x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have m (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [mulHi, UInt64.toNat_add, UInt64.toNat_mul, lo32_n, hi32_n]
  have ex : x.toNat = x.toNat % 2 ^ 32 + 2 ^ 32 * (x.toNat / 2 ^ 32) := by omega
  have ey : y.toNat = y.toNat % 2 ^ 32 + 2 ^ 32 * (y.toNat / 2 ^ 32) := by omega
  have bx : x.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have b_y : y.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have cx : x.toNat % 2 ^ 32 < 2 ^ 32 := by omega
  have cy : y.toNat % 2 ^ 32 < 2 ^ 32 := by omega
  generalize x.toNat % 2 ^ 32 = a, x.toNat / 2 ^ 32 = b, y.toNat % 2 ^ 32 = c, y.toNat / 2 ^ 32 = d at *
  have e : x.toNat * y.toNat = a * c + 2 ^ 32 * (b * c) + 2 ^ 32 * (a * d) + 2 ^ 64 * (b * d) := by rw [ex, ey]; grind
  have h1 := m a c cx cy
  have h2 := m b c bx cy
  have h3 := m a d cx b_y
  have h4 := m b d bx b_y
  rw [e]
  generalize a * c = p1, b * c = p2, a * d = p3, b * d = p4 at *
  omega
/-- a for t = 0 and b for t = 1, with no branch. -/
@[inline] def pick (t a b : UInt64) : UInt64 := a ^^^ ((a ^^^ b) &&& (0 - t))
theorem pick0 {t : UInt64} (h : t.toNat = 0) (a b : UInt64) : pick t a b = a := by
  obtain rfl : t = 0 := UInt64.toNat_inj.1 h
  simp [pick]
theorem pick1 {t : UInt64} (h : t.toNat = 1) (a b : UInt64) : pick t a b = b := by
  obtain rfl : t = 1 := UInt64.toNat_inj.1 h
  rw [pick, show (0 - 1 : UInt64) = -1 from rfl, UInt64.and_neg_one, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
@[inline] def less (a b : UInt64) : UInt64 := (decide (a < b)).toUInt64
theorem less_n (a b : UInt64) : (less a b).toNat = if a.toNat < b.toNat then 1 else 0 := by
  by_cases h : a < b
  · rw [if_pos (UInt64.lt_iff_toNat_lt.1 h), less, decide_eq_true h]; rfl
  · rw [if_neg (mt UInt64.lt_iff_toNat_lt.2 h), less, decide_eq_false h]; rfl
/-- The carry of a + b. -/
@[inline] def cy (a b : UInt64) : UInt64 := less (a + b) a
theorem cy_n (a b : UInt64) : (a + b).toNat + 2 ^ 64 * (cy a b).toNat = a.toNat + b.toNat ∧ (a + b).toNat < 2 ^ 64 ∧ (cy a b).toNat ≤ 1 := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [cy, less_n, UInt64.toNat_add]; split <;> omega
theorem bw_n (a b : UInt64) : (a - b).toNat + b.toNat = a.toNat + 2 ^ 64 * (less a b).toNat ∧ (a - b).toNat < 2 ^ 64 ∧ (less a b).toNat ≤ 1 := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [less_n, UInt64.toNat_sub]; split <;> omega
/-- The words of x y + a + b. -/
@[inline] def macL (x y a b : UInt64) : UInt64 := x * y + a + b
@[inline] def macH (x y a b : UInt64) : UInt64 := mulHi x y + cy (x * y) a + cy (x * y + a) b
theorem mac_n (x y a b : UInt64) : (macL x y a b).toNat + 2 ^ 64 * (macH x y a b).toNat = x.toNat * y.toNat + a.toNat + b.toNat ∧ (macL x y a b).toNat < 2 ^ 64 := by
  have := a.toNat_lt; have := b.toNat_lt
  have m : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)
  have h1 := cy_n (x * y) a
  have h2 := cy_n (x * y + a) b
  rw [macL, macH, UInt64.toNat_add (_ + _) (cy _ _), UInt64.toNat_add (mulHi _ _), mulHi_n]
  rw [UInt64.toNat_mul] at h1
  generalize x.toNat * y.toNat = z at *
  omega

local notation "P" => 340282366920938463463374607393113505793
/-- 2 ^ 128 - p. -/
@[noinline, never_extract] def kC : UInt64 := 38654705663
theorem kC_n : kC.toNat = 38654705663 := rfl

structure W where
  (lo hi : UInt64)
  ok : lo.toNat + 2 ^ 64 * hi.toNat < P
def W.val (a : W) : Nat := a.lo.toNat + 2 ^ 64 * a.hi.toNat
theorem W.ext {a b : W} (h : a.val = b.val) : a = b := by
  obtain ⟨a0, a1, _⟩ := a
  obtain ⟨b0, b1, _⟩ := b
  have := a0.toNat_lt; have := b0.toNat_lt
  simp only [W.val] at h
  simp only [W.mk.injEq, ← UInt64.toNat_inj]; omega

theorem fin_ok (l h k : UInt64) (hn : l.toNat + 2 ^ 64 * h.toNat + 2 ^ 128 * k.toNat < 2 * P) :
    (pick (k + cy h (cy l 38654705663)) l (l + 38654705663)).toNat + 2 ^ 64 * (pick (k + cy h (cy l 38654705663)) h (h + cy l 38654705663)).toNat =
      (l.toNat + 2 ^ 64 * h.toNat + 2 ^ 128 * k.toNat) % P := by
  have := l.toNat_lt; have := h.toNat_lt
  have h1 := cy_n l 38654705663
  have h2 := cy_n h (cy l 38654705663)
  have h3 := cy_n k (cy h (cy l 38654705663))
  rw [show (38654705663 : UInt64).toNat = 38654705663 from rfl] at h1
  by_cases g : l.toNat + 2 ^ 64 * h.toNat + 2 ^ 128 * k.toNat < P
  · rw [pick0 (by omega), pick0 (by omega), Nat.mod_eq_of_lt g]; omega
  · rw [pick1 (by omega), pick1 (by omega)]; omega
/-- The element of a number under 2 p. -/
@[inline] def fin (l h k : UInt64) (hn : l.toNat + 2 ^ 64 * h.toNat + 2 ^ 128 * k.toNat < 2 * P) : W :=
  let c := cy l 38654705663; let t := k + cy h c
  ⟨pick t l (l + 38654705663), pick t h (h + c), by rw [fin_ok l h k hn]; omega⟩
theorem low_ok (l h k : UInt64) : (macL k kC l 0).toNat + 2 ^ 64 * (h + macH k kC l 0).toNat + 2 ^ 128 * (cy h (macH k kC l 0)).toNat =
    l.toNat + 2 ^ 64 * h.toNat + 38654705663 * k.toNat := by
  have h1 := mac_n k kC l 0
  have h2 := cy_n h (macH k kC l 0)
  rw [kC_n, UInt64.toNat_zero] at h1
  omega
/-- The element of any three words. -/
@[inline] def low (l h k : UInt64) : W :=
  let u := macH k kC l 0
  fin (macL k kC l 0) (h + u) (cy h u) (by rw [low_ok]; have := l.toNat_lt; have := h.toNat_lt; have := k.toNat_lt; omega)
theorem low_val (l h k : UInt64) : (low l h k).val = (l.toNat + 2 ^ 64 * h.toNat + 2 ^ 128 * k.toNat) % P := by
  refine (fin_ok _ _ _ (by rw [low_ok]; have := l.toNat_lt; have := h.toNat_lt; have := k.toNat_lt; omega)).trans ?_
  rw [low_ok, ← Nat.add_mul_mod_self_left _ P k.toNat]
  congr 1; omega
def num (t0 t1 t2 t3 t4 : UInt64) : Nat := t0.toNat + 2 ^ 64 * t1.toNat + 2 ^ 128 * t2.toNat + 2 ^ 192 * t3.toNat + 2 ^ 256 * t4.toNat
/-- The element of five words, the last under 2 ^ 27. -/
@[inline] def red (t0 t1 t2 t3 t4 : UInt64) : W :=
  let k := macH t2 kC t0 0
  low (macL t2 kC t0 0) (macL t3 kC t1 k) (macH t3 kC t1 k + t4 * 38654705663)
theorem red_val (t0 t1 t2 t3 t4 : UInt64) (h : t4.toNat < 2 ^ 27) : (red t0 t1 t2 t3 t4).val = num t0 t1 t2 t3 t4 % P := by
  have := t0.toNat_lt; have := t1.toNat_lt; have := t2.toNat_lt; have := t3.toNat_lt
  have h1 := mac_n t2 kC t0 0
  have h2 := mac_n t3 kC t1 (macH t2 kC t0 0)
  have h3 := cy_n (macH t3 kC t1 (macH t2 kC t0 0)) (t4 * 38654705663)
  rw [UInt64.toNat_mul, show (38654705663 : UInt64).toNat = 38654705663 from rfl, Nat.mod_eq_of_lt (by omega)] at h3
  rw [kC_n] at h1 h2
  rw [UInt64.toNat_zero] at h1
  rw [red, low_val, ← Nat.add_mul_mod_self_left _ P (t2.toNat + 2 ^ 64 * t3.toNat + 2 ^ 128 * t4.toNat), num]
  congr 1; omega
/-- k of the four words of a b + (c0 + 2 ^ 64 c1). -/
@[inline] def wide {β : Type} (a b : W) (c0 c1 : UInt64) (k : UInt64 → UInt64 → UInt64 → UInt64 → β) : β :=
  let h := macH a.lo b.lo c0 0; let m := macL a.lo b.hi h 0; let u := macH a.lo b.hi h 0; let v := macH a.hi b.lo m c1
  k (macL a.lo b.lo c0 0) (macL a.hi b.lo m c1) (macL a.hi b.hi u v) (macH a.hi b.hi u v)
theorem wide_ok {β : Type} (a b : W) (c0 c1 : UInt64) (k : UInt64 → UInt64 → UInt64 → UInt64 → β) :
    ∃ t0 t1 t2 t3, wide a b c0 c1 k = k t0 t1 t2 t3 ∧ num t0 t1 t2 t3 0 = a.val * b.val + (c0.toNat + 2 ^ 64 * c1.toNat) := by
  refine ⟨_, _, _, _, rfl, ?_⟩
  have h1 := (mac_n a.lo b.lo c0 0).1
  have h2 := (mac_n a.lo b.hi (macH a.lo b.lo c0 0) 0).1
  have h3 := (mac_n a.hi b.lo (macL a.lo b.hi (macH a.lo b.lo c0 0) 0) c1).1
  have h4 := (mac_n a.hi b.hi (macH a.lo b.hi (macH a.lo b.lo c0 0) 0) (macH a.hi b.lo (macL a.lo b.hi (macH a.lo b.lo c0 0) 0) c1)).1
  have e : a.val * b.val = a.lo.toNat * b.lo.toNat + 2 ^ 64 * (a.lo.toNat * b.hi.toNat) + 2 ^ 64 * (a.hi.toNat * b.lo.toNat) + 2 ^ 128 * (a.hi.toNat * b.hi.toNat) := by
    simp only [W.val]; grind
  simp only [num, e, UInt64.toNat_zero] at *
  omega
/-- k of the three words of (s0, s1, s2) + (a0, a1). -/
@[inline] def plus {β : Type} (s0 s1 s2 a0 a1 : UInt64) (k : UInt64 → UInt64 → UInt64 → β) : β :=
  let c := cy s0 a0; k (s0 + a0) (s1 + a1 + c) (s2 + (cy s1 a1 + cy (s1 + a1) c))
theorem plus_ok {β : Type} (s0 s1 s2 a0 a1 : UInt64) (k : UInt64 → UInt64 → UInt64 → β) (h : s2.toNat < 2 ^ 63) : ∃ t0 t1 t2, plus s0 s1 s2 a0 a1 k = k t0 t1 t2 ∧
    t0.toNat + 2 ^ 64 * t1.toNat + 2 ^ 128 * t2.toNat = s0.toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat + (a0.toNat + 2 ^ 64 * a1.toNat) ∧ t2.toNat ≤ s2.toNat + 1 := by
  refine ⟨_, _, _, rfl, ?_⟩
  have := s1.toNat_lt; have := a1.toNat_lt
  have h1 := cy_n s0 a0
  have h2 := cy_n s1 a1
  have h3 := cy_n (s1 + a1) (cy s0 a0)
  have h4 := cy_n (cy s1 a1) (cy (s1 + a1) (cy s0 a0))
  have h5 := cy_n s2 (cy s1 a1 + cy (s1 + a1) (cy s0 a0))
  omega

theorem add_ok (a b : W) : (a.lo + b.lo).toNat + 2 ^ 64 * (a.hi + b.hi + cy a.lo b.lo).toNat + 2 ^ 128 * (cy a.hi b.hi + cy (a.hi + b.hi) (cy a.lo b.lo)).toNat = a.val + b.val := by
  have h1 := cy_n a.lo b.lo
  have h2 := cy_n a.hi b.hi
  have h3 := cy_n (a.hi + b.hi) (cy a.lo b.lo)
  have h4 := cy_n (cy a.hi b.hi) (cy (a.hi + b.hi) (cy a.lo b.lo))
  simp only [W.val]; omega
theorem W.val_lt (a : W) : a.val < P := a.ok
@[inline] def W.add (a b : W) : W := let c := cy a.lo b.lo
  fin (a.lo + b.lo) (a.hi + b.hi + c) (cy a.hi b.hi + cy (a.hi + b.hi) c) (by rw [add_ok]; have := a.val_lt; have := b.val_lt; omega)
theorem sub_ok (a b : W) : let c := less a.lo b.lo; let d := pick (less a.hi b.hi + less (a.hi - b.hi) c) 0 38654705663
    (a.lo - b.lo - d).toNat + 2 ^ 64 * (a.hi - b.hi - c - less (a.lo - b.lo) d).toNat = (a.val + (P - b.val)) % P := by
  intro c d
  have := a.ok; have := b.ok; have := a.lo.toNat_lt; have := b.lo.toNat_lt
  have h1 : _ = _ + _ * c.toNat ∧ _ ∧ c.toNat ≤ 1 := bw_n a.lo b.lo
  have h2 := bw_n a.hi b.hi
  have h3 := bw_n (a.hi - b.hi) c
  have h4 := cy_n (less a.hi b.hi) (less (a.hi - b.hi) c)
  have h5 := bw_n (a.lo - b.lo) d
  have h6 := bw_n (a.hi - b.hi - c) (less (a.lo - b.lo) d)
  simp only [W.val]
  by_cases g : a.lo.toNat + 2 ^ 64 * a.hi.toNat < b.lo.toNat + 2 ^ 64 * b.hi.toNat
  · have : d.toNat = 38654705663 := congrArg UInt64.toNat (pick1 (by omega) _ _)
    omega
  · have : d.toNat = 0 := congrArg UInt64.toNat (pick0 (by omega) _ _)
    omega
@[inline] def W.sub (a b : W) : W := let c := less a.lo b.lo; let d := pick (less a.hi b.hi + less (a.hi - b.hi) c) 0 38654705663
  ⟨a.lo - b.lo - d, a.hi - b.hi - c - less (a.lo - b.lo) d, by rw [sub_ok]; omega⟩
/-- a b + c. -/
@[inline] def fma (a b c : W) : W := wide a b c.lo c.hi (red · · · · 0)
@[inline] def W.mul (a b : W) : W := wide a b 0 0 (red · · · · 0)
def ofNat (n : Nat) : W := let m := n % P; low m.toUInt64 (m >>> 64).toUInt64 0
@[always_inline] instance : Add W := ⟨W.add⟩
@[always_inline] instance : Sub W := ⟨W.sub⟩
@[always_inline] instance : Mul W := ⟨W.mul⟩
/-- One object, so that a read past the end makes none. -/
@[noinline] def zero : W := ⟨0, 0, by decide⟩
instance : Zero W := ⟨zero⟩
instance : One W := ⟨⟨1, 0, by decide⟩⟩
instance : IntCast W := ⟨fun z => ofNat (z % P).toNat⟩
instance : DecidableEq W := fun a b => decidable_of_iff (a.lo = b.lo ∧ a.hi = b.hi) (by cases a; cases b; simp)
theorem val_add (a b : W) : (a + b).val = (a.val + b.val) % P := (fin_ok _ _ _ (by rw [add_ok]; have := a.val_lt; have := b.val_lt; omega)).trans (by rw [add_ok])
theorem val_sub (a b : W) : (a - b).val = (a.val + (P - b.val)) % P := sub_ok a b
theorem val_mul (a b : W) : (a * b).val = a.val * b.val % P := by
  obtain ⟨_, _, _, _, e, h⟩ := wide_ok a b 0 0 (red · · · · 0)
  exact (congrArg W.val e).trans (by rw [red_val _ _ _ _ _ (by decide), h]; rfl)
theorem fma_eq (a b c : W) : fma a b c = a * b + c := by
  obtain ⟨_, _, _, _, e, h⟩ := wide_ok a b c.lo c.hi (red · · · · 0)
  exact W.ext ((congrArg W.val e).trans (by rw [red_val _ _ _ _ _ (by decide), h, val_add, val_mul, Nat.mod_add_mod]; rfl))
theorem val_ofNat (n : Nat) : (ofNat n).val = n % P := by
  simp only [ofNat, low_val, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, UInt64.toNat_zero]
  have := Nat.mod_lt n (show 0 < P by decide)
  generalize n % P = m at *
  rw [Nat.mod_eq_of_lt (a := m / _) (by omega), Nat.mod_eq_of_lt (a := _ + _) (by omega)]; omega

/-! ## Packed arrays: 16 bytes an element. rd is rdU of Quick/RunHash.lean. -/

theorem uadd {n : Nat} {u : USize} {m : Nat} (k : USize) (h : u.toNat + m ≤ n) (hk : k.toNat < m) : (u + k).toNat < n := by
  have := Nat.mod_le (u.toNat + k.toNat) (2 ^ System.Platform.numBits)
  rw [USize.toNat_add]; omega
@[inline] def rd (b : @& ByteArray) (u : USize) (h : u.toNat + 8 ≤ b.size) : UInt64 :=
  (b.uget u (by omega)).toUInt64 ||| ((b.uget (u + 1) (uadd 1 h (by simp))).toUInt64 <<< 8) ||| ((b.uget (u + 2) (uadd 2 h (by simp))).toUInt64 <<< 16)
    ||| ((b.uget (u + 3) (uadd 3 h (by simp))).toUInt64 <<< 24) ||| ((b.uget (u + 4) (uadd 4 h (by simp))).toUInt64 <<< 32)
    ||| ((b.uget (u + 5) (uadd 5 h (by simp))).toUInt64 <<< 40) ||| ((b.uget (u + 6) (uadd 6 h (by simp))).toUInt64 <<< 48)
    ||| ((b.uget (u + 7) (uadd 7 h (by simp))).toUInt64 <<< 56)
def byte (b : ByteArray) (o : Nat) : Nat := (b.get! o).toNat
/-- The number of n bytes from o on. -/
def bytes (b : ByteArray) : (n o : Nat) → Nat
  | 0, _ => 0
  | n + 1, o => byte b o + 256 * bytes b n (o + 1)
theorem usize_le (b : ByteArray) : b.usize.toNat ≤ b.size := by
  simp only [ByteArray.usize, Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.mod_le _ _
theorem size_uset (b : ByteArray) (u x h) : (b.uset u x h).size = b.size := by cases b; simp [ByteArray.uset, ByteArray.size]
@[inline] def wr4 (b : ByteArray) (u : USize) (w : UInt64) (h : u.toNat + 4 ≤ b.size) : ByteArray :=
  (((b.uset u w.toUInt8 (by omega)).uset (u + 1) (w >>> 8).toUInt8 (by rw [size_uset]; exact uadd 1 h (by simp))).uset (u + 2) (w >>> 16).toUInt8
    (by simp only [size_uset]; exact uadd 2 h (by simp))).uset (u + 3) (w >>> 24).toUInt8 (by simp only [size_uset]; exact uadd 3 h (by simp))
theorem size_wr4 (b u w h) : (wr4 b u w h).size = b.size := by simp only [wr4, size_uset]
theorem uadd' {n : Nat} {u : USize} (k : USize) (h : u.toNat + 16 ≤ n) (hk : k.toNat ≤ 12) : (u + k).toNat + 4 ≤ n := by
  have := Nat.mod_le (u.toNat + k.toNat) (2 ^ System.Platform.numBits)
  rw [USize.toNat_add]; omega
def zeros (n : Nat) : ByteArray := if n = 0 then .empty else let z := zeros (n / 2); if n % 2 = 1 then (z ++ z).push 0 else z ++ z
decreasing_by omega
theorem fits {b : ByteArray} {j : UInt64} (h : j < b.usize.toUInt64 >>> 4) : (j <<< 4).toUSize.toNat = 16 * j.toNat ∧ 16 * j.toNat + 16 ≤ b.usize.toNat := by
  have h' := UInt64.lt_iff_toNat_lt.1 h
  have := b.usize.toNat_lt_size
  have := b.usize.toNat_lt
  rw [UInt64.toNat_shiftRight, USize.toNat_toUInt64, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow] at h'
  rw [UInt64.toNat_toUSize, UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := _ * _) (by omega), Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)]
  omega
theorem uadd8 {n : Nat} {u : USize} (h : u.toNat + 16 ≤ n) : (u + 8).toNat + 8 ≤ n := by
  have := Nat.mod_le (u.toNat + (8 : USize).toNat) (2 ^ System.Platform.numBits)
  rw [USize.toNat_add]; simp at *; omega
@[noinline] def rdSlow (b : @& ByteArray) (j o : UInt64) : UInt64 := (bytes b 8 (16 * j.toNat + o.toNat)).toUInt64
@[inline] def lo (b : @& ByteArray) (j : UInt64) : UInt64 := if h : j < b.usize.toUInt64 >>> 4 then rd b (j <<< 4).toUSize (by have := fits h; have := usize_le b; omega) else rdSlow b j 0
@[inline] def hi (b : @& ByteArray) (j : UInt64) : UInt64 := if h : j < b.usize.toUInt64 >>> 4 then rd b ((j <<< 4).toUSize + 8) (uadd8 (by have := fits h; have := usize_le b; omega)) else rdSlow b j 8
/-- Element i of any bytes. -/
@[inline] def get (b : @& ByteArray) (i : UInt64) : W :=
  fin (lo b i) (hi b i) 0 (by have := (lo b i).toNat_lt; have := (hi b i).toNat_lt; rw [UInt64.toNat_zero]; omega)
/-- Writes element j in place. -/
@[inline] def write (b : ByteArray) (j lo hi : UInt64) : ByteArray :=
  if h : j < b.usize.toUInt64 >>> 4 then
    let u := (j <<< 4).toUSize
    have g : u.toNat + 16 ≤ b.size := by have := usize_le b; have := fits h; simp only [u]; omega
    wr4 (wr4 (wr4 (wr4 b u lo (by omega)) (u + 4) (lo >>> 32) (by rw [size_wr4]; exact uadd' 4 g (by simp))) (u + 8) hi
      (by simp only [size_wr4]; exact uadd' 8 g (by simp))) (u + 12) (hi >>> 32) (by simp only [size_wr4]; exact uadd' 12 g (by simp))
  else b
@[inline] def set (b : ByteArray) (j : UInt64) (a : W) : ByteArray := write b j a.lo a.hi
theorem down {i n : UInt64} (h : i < n) : n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  have := UInt64.lt_iff_toNat_lt.1 h; have := n.toNat_lt; rw [UInt64.toNat_add]; simp; omega
@[specialize] def makeU (f : UInt64 → W) (n i : UInt64) (b : ByteArray) : ByteArray :=
  if h : i < n then makeU f n (i + 1) (set b i (f i)) else b
termination_by n.toNat - i.toNat
decreasing_by exact down h
@[inline] def make (n : Nat) (f : Nat → W) : ByteArray := makeU (f ·.toNat) n.toUInt64 0 (zeros (16 * n))

/-! ## Sums reduced once -/

@[specialize] def sumU (g : UInt64 → W) (n i s0 s1 s2 : UInt64) : W :=
  if h : i < n then let a := g i; plus s0 s1 s2 a.lo a.hi (sumU g n (i + 1)) else low s0 s1 s2
termination_by n.toNat - i.toNat
decreasing_by exact down h
@[specialize] def dotU (g k : UInt64 → W) (n i t0 t1 t2 t3 t4 : UInt64) : W :=
  if h : i < n then wide (g i) (k i) t0 t1 fun u0 u1 u2 u3 => plus t2 t3 t4 u2 u3 (dotU g k n (i + 1) u0 u1) else red t0 t1 t2 t3 t4
termination_by n.toNat - i.toNat
decreasing_by exact down h
@[specialize] def someU (c : UInt64 → Bool) (g : UInt64 → W) (n i s0 s1 s2 : UInt64) : W :=
  if h : i < n then if c i then let a := g i; plus s0 s1 s2 a.lo a.hi (someU c g n (i + 1)) else someU c g n (i + 1) s0 s1 s2 else low s0 s1 s2
termination_by n.toNat - i.toNat
decreasing_by all_goals exact down h
@[specialize] def lookU (b : @& ByteArray) (g : UInt64 → UInt64) (n i s0 s1 s2 : UInt64) : W :=
  if h : i < n then let j := g i; plus s0 s1 s2 (lo b j) (hi b j) (lookU b g n (i + 1)) else low s0 s1 s2
termination_by n.toNat - i.toNat
decreasing_by exact down h
theorem odd_n (t : UInt64) : (t &&& 1).toNat = t.toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
/-- a for even t, else b. -/
@[inline] def either (t : UInt64) (a b : W) : W := ⟨pick (t &&& 1) a.lo b.lo, pick (t &&& 1) a.hi b.hi, by
  have := odd_n t
  by_cases h : t.toNat % 2 = 1
  · rw [pick1 (by omega), pick1 (by omega)]; exact b.ok
  · rw [pick0 (by omega), pick0 (by omega)]; exact a.ok⟩
end KL.Word
