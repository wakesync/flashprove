-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordDigit.lean: digits of the numbers or bytes of a file, as one-hot leaves that are never laid out. -/
import KL.WordSort
namespace KL.Word
open KL.Run KL.Sorting Finset

/-- By comparing the bytes where they lie. -/
instance : DecidableEq ByteArray := ByteArray.decEq
def digitOf (a : ByteArray) (low width i : ℕ) : ℕ := nat a i / 2 ^ low % 2 ^ width
def hotAt (d : ℕ → ℕ) (n m : ℕ) (w : Array W) (i : ℕ) : W := if i < n ∧ d i < m then w.getD (d i) 0 else 0
@[noinline] def slowD (d : ℕ → ℕ) (n m : ℕ) (w : @& Array W) (x dx : ℕ) (e : @& Array W) (z dz k : ℕ) : W := slowly (fun i => hotAt d n m w (x + dx * i) * e.getD (z + dz * i) 0) k
@[inline] def hotMat (d : ℕ → ℕ) (n m : ℕ) (ready : Array W → Array W) (dot : (w t : Array W) → (x dx : ℕ) → Array W → (z dz k : ℕ) → W)
    (ok : ∀ w x dx e z dz k, dot w (ready w) x dx e z dz k = sumFrom (fun i => hotAt d n m w (x + dx * i) * e.getD (z + dz * i) 0) k 0 0) : Mat W where
  f i v := if i < n ∧ v < m ∧ v = d i then 1 else 0
  size left := if left then n else m
  times left w := if left then .of fun v => Loops.some (fun i => v < m ∧ v = d i) (w.getD · 0) n else let t := ready w
    { Vec.of (hotAt d n m w) with
      dot := dot w t, dot_ok := ok w
      dots x dx ex e z dz ez k u acc := pushAll (fun j => dot w t (x + dx * j) ex e (z + dz * j) ez k) u 0 acc
      dots_ok x dx ex e z dz ez k u acc := by simp only [t, ok]; rfl }
  ok left w i := by
    rw [sumFrom_zero]
    cases left
    · by_cases g : i < n <;> simp [Vec.of, hotAt, g, ite_and]
      rw [sum_eq_single (d i) (fun _ _ e => by simp [e]) (by simp +contextual [not_lt_of_ge])]; simp
    · exact (some_eq ..).trans (sum_congr rfl fun t ht => by simp [show t < n from mem_range.1 ht])
  bits := true
  bits_ok _ k j := by split <;> simp
variable (a : ByteArray) (low width n m : ℕ) (w : Array W)
def digitDot (a : @& ByteArray) (low width n m : ℕ) (w : @& Array W) (x dx : ℕ) (e : @& Array W) (z dz k : ℕ) : W :=
  if low < 32 ∧ width < 32 ∧ n < 4294967296 ∧ w.size ≤ m then let s := low.toUInt64; let t := (2 ^ width - 1).toUInt64; let u := n.toUInt64
    dotWith (fun x _ => if x < u then Run.rd w ((half a x >>> s) &&& t) 0 else 0) (fun _ => slowD (digitOf a low width) n m w x dx e z dz k) w.size x dx 0 0 0 e z dz k
  else slowD (digitOf a low width) n m w x dx e z dz k
theorem digitDot_eq (x dx e z dz k) : digitDot a low width n m w x dx e z dz k = sumFrom (fun i => hotAt (digitOf a low width) n m w (x + dx * i) * e.getD (z + dz * i) 0) k 0 0 := by
  unfold digitDot; split; swap; rfl
  rename_i h
  refine (dotWith_eq (t := 0) (g := fun x _ => hotAt (digitOf a low width) n m w x) (fun s _ x _ hx _ => ?_) x dx 0 0 e z dz k).trans (sumFrom_zero ..).symm
  have : 2 ^ width < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) h.2.1
  have d : ((half a x >>> low.toUInt64) &&& (2 ^ width - 1).toUInt64).toNat = digitOf a low width x.toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, half_n _ (by omega), to64 (by omega), to64 (by omega), Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; rfl
  simp only [hotAt, rd_eq s, d, UInt64.lt_iff_toNat_lt, to64 (show n < 2 ^ 62 by omega), ite_and]
  refine if_congr .rfl ?_ rfl
  split; rfl
  rw [Array.getD, dif_neg (by omega)]
def digitMat : Mat W := hotMat (digitOf a low width) n m id (fun w _ => digitDot a low width n m w) (digitDot_eq a low width n m)
/-- One-hot in the last index. -/
def digits (shape : List ℕ) : Rep W := match shape with
  | [n, m] => .mat (digitMat a low width (n + 1) (m + 1))
  | _ => .fn fun l => if inB l shape then if l.getLastD 0 = digitOf a low width (flat shape.dropLast l) then 1 else 0 else 0
theorem digits_val (shape l) : (digits a low width shape).val l = if In l shape then if l.getLastD 0 = digitOf a low width (flat shape.dropLast l) then 1 else 0 else 0 := by
  unfold digits; split; swap; · simp only [Rep.val, inB_iff]
  simp only [Rep.val, digitMat, hotMat]
  split
  · obtain ⟨k, j, rfl⟩ := List.length_eq_two.1 ‹_›
    simp [flat, volume, ite_and]
  · rw [if_neg fun g => ‹¬ _› g.length_eq]
variable (packed : Bool) (q : ℕ)
@[inline] def sixth (x : UInt64) : UInt64 := let r := x &&& 127; let o := 96 * (x >>> (7 : UInt64)) + r
  if r < 96 then rdB a o &&& 63 else rdB a (o - 96) >>> (6 : UInt64) + 4 * (rdB a (o - 64) >>> (6 : UInt64)) + 16 * (rdB a (o - 32) >>> (6 : UInt64))
def byteDot (a : @& ByteArray) (n m : ℕ) (packed : Bool) (q : ℕ) (w t : @& Array W) (x dx : ℕ) (e : @& Array W) (z dz k : ℕ) : W := let other (_ : Unit) := slowD (digitAt packed (byte a) · % q) n m w x dx e z dz k; let u := n.toUInt64
  if packed then dotWith (fun x _ => if x < u then Run.rd t (sixth a x) 0 else 0) other a.size x dx n 0 0 e z dz k else dotWith (fun x _ => if x < u then Run.rd t (rdB a x) 0 else 0) other a.size x dx n 0 0 e z dz k
def byteMat : Mat W := hotMat (digitAt packed (byte a) · % q) n m (fun w => pushAll (fun v => if v % q < m then w.getD (v % q) 0 else 0) 256 0 #[]) (byteDot a n m packed q) fun w x dx e z dz k => by
  have b (o) : byte a o < 256 := UInt8.toNat_lt _
  unfold byteDot; split <;> rename_i p <;> refine (dotWith_eq (g := fun x _ => hotAt (digitAt packed (byte a) · % q) n m w x) (fun s t x _ hx _ => ?_) x dx 0 0 e z dz k).trans (sumFrom_zero ..).symm <;>
    rw [rd_eq (by rw [← Array.length_toList, pushAll_eq]; simp), hotAt, ite_and] <;> refine if_congr (by rw [UInt64.lt_iff_toNat_lt, to64 (by omega)]) ?_ rfl
  · have r : (x &&& 127).toNat = x.toNat % 128 := Nat.and_two_pow_sub_one_eq_mod _ 7
    have o : (96 * (x >>> (7 : UInt64)) + (x &&& 127)).toNat = 96 * (x.toNat / 128) + x.toNat % 128 := by rw [UInt64.toNat_add, r]; simp [Nat.shiftRight_eq_div_pow]; omega
    have : (sixth a x).toNat = digitAt packed (byte a) x.toNat := by
      simp only [sixth, digitAt, p, if_true, UInt64.lt_iff_toNat_lt, r, show (96 : UInt64).toNat = 96 from rfl]; split
      · rw [UInt64.toNat_and, rdB_eq s, o]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
      have c (j : UInt64) (h : j.toNat ≤ 96) : (rdB a (96 * (x >>> (7 : UInt64)) + (x &&& 127) - j) >>> (6 : UInt64)).toNat = byte a (96 * (x.toNat / 128) + x.toNat % 128 - j.toNat) / 64 := by
        rw [UInt64.toNat_shiftRight, rdB_eq s, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), o]; exact Nat.shiftRight_eq_div_pow ..
      simp only [UInt64.toNat_add (_ + _), UInt64.toNat_add (_ >>> _), UInt64.toNat_mul 4, UInt64.toNat_mul 16, c 96 (by decide), c 64 (by decide), c 32 (by decide), UInt64.reduceToNat]
      generalize 96 * _ + _ = y; have := b (y - 96); have := b (y - 64); have := b (y - 32); omega
    rw [this, pushAll_get]
    simp only [digitAt, p, if_true]; generalize 96 * _ + _ = y; have := b (y - 96); have := b (y - 64); have := b (y - 32); split <;> omega
  · rw [rdB_eq s, ← byte, pushAll_get _ (b _)]; simp only [digitAt, p]; rfl
attribute [local irreducible] sumFrom
@[noinline] def slowT (a : @& ByteArray) (n : ℕ) (w : @& Array W) (i : ℕ) : W := sumFrom (fun s => (byteMat a n 64 true 64).f (32 * i + s / 64) (s % 64) * w.getD s 0) (32 * 64) 0 0
/-- The weights of 32 packed digits, added up. -/
@[inline] def tileAt (a : @& ByteArray) (n : ℕ) (w : @& Array W) (t : @& ByteArray) (u x : UInt64) : W := let o := 96 * (x >>> (2 : UInt64)); let r := x &&& 3
  if x < u then if r < 3 then let o := o + 32 * r; Loops.look (F := W) t (fun i => 64 * i + (rdB a (o + i) &&& 63)) 32
    else Loops.look (F := W) t (fun i => 64 * i + (rdB a (o + i) >>> (6 : UInt64) + 4 * (rdB a (o + i + 32) >>> (6 : UInt64)) + 16 * (rdB a (o + i + 64) >>> (6 : UInt64)))) 32 else slowT a n w x.toNat
theorem tileAt_eq {a n} (s : a.size < 2 ^ 32) (hn : n < 2 ^ 32) (x) : tileAt a n w (make 2048 (w.getD · 0)) (n / 32).toUInt64 x = slowT a n w x.toNat := by
  have b (o) : byte a o < 256 := UInt8.toNat_lt _
  unfold tileAt; dsimp only; split; swap; rfl
  rename_i h
  rw [UInt64.lt_iff_toNat_lt, to64 (by omega)] at h
  have r : (x &&& 3).toNat = x.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod _ 2
  have key (g : UInt64 → UInt64) (e : ∀ i < 32, (g (Nat.toUInt64 i)).toNat = digitAt true (byte a) (32 * x.toNat + i)) : Loops.look (F := W) (make 2048 (w.getD · 0)) (fun i => 64 * i + g i) 32 = slowT a n w x.toNat := by
    rw [Loops.Ok.look _ _ _ (by decide), slowT, sumFrom_zero, sumFrom_zero, sum_grid]
    refine sum_congr rfl fun i hi => ?_
    have hi : i < 32 := mem_range.1 hi
    have d : digitAt true (byte a) (32 * x.toNat + i) < 64 := by simp only [digitAt, if_true]; generalize 96 * _ + _ = y; have := b (y - 96); have := b (y - 64); have := b (y - 32); split <;> omega
    have j : (64 * i.toUInt64 + g i.toUInt64).toNat = i * 64 + digitAt true (byte a) (32 * x.toNat + i) := by rw [UInt64.toNat_add, e i hi, UInt64.toNat_mul, to64 (by omega)]; simp; omega
    refine (Loops.Ok.get (F := W) 2048 (w.getD · 0) _ (by omega) (by omega)).trans ?_
    rw [j, sum_eq_single_of_mem _ (mem_range.2 d) fun v hv ne => ?_]
    all_goals simp only [byteMat, hotMat]
    · rw [show (i * 64 + _) / 64 = i by omega, if_pos (by omega), one_mul]
    · have := mem_range.1 hv; rw [show (i * 64 + v) / 64 = i by omega, if_neg (by omega), zero_mul]
  split <;> rename_i c <;> rw [UInt64.lt_iff_toNat_lt, r, show (3 : UInt64).toNat = 3 from rfl] at c <;> refine key _ fun i hi => ?_ <;> simp only [digitAt, if_true]
  · rw [if_pos (by omega), UInt64.toNat_and, rdB_eq s]
    refine (Nat.and_two_pow_sub_one_eq_mod _ 6).trans (congrArg (byte a · % 64) ?_)
    simp only [UInt64.toNat_add, UInt64.toNat_mul, r]; simp [Nat.shiftRight_eq_div_pow]; omega
  · have c (j : UInt64) (y) (h : j.toNat = y) : (rdB a j >>> (6 : UInt64)).toNat = byte a y / 64 := by rw [UInt64.toNat_shiftRight, rdB_eq s, h]; exact Nat.shiftRight_eq_div_pow ..
    generalize hy : 96 * ((32 * x.toNat + i) / 128) + _ = y
    rw [if_neg (by omega), UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, c _ (y - 96), c _ (y - 64), c _ (y - 32)]
    · have := b (y - 96); have := b (y - 64); have := b (y - 32); simp; omega
    all_goals simp [Nat.shiftRight_eq_div_pow]; omega
@[noinline] def slowU (a : @& ByteArray) (n : ℕ) (w : @& Array W) (x dx : ℕ) (e : @& Array W) (z dz k : ℕ) : W := slowly (fun i => slowT a n w (x + dx * i) * e.getD (z + dz * i) 0) k
def tileDot (a : @& ByteArray) (n : ℕ) (w : @& Array W) (t : @& ByteArray) (x dx : ℕ) (e : @& Array W) (z dz k : ℕ) : W := let u := (n / 32).toUInt64
  dotWith (fun x _ => tileAt a n w t u x) (fun _ => slowU a n w x dx e z dz k) a.size x dx n 0 0 e z dz k
theorem tileDot_eq (x dx e z dz k) : tileDot a n w (make 2048 (w.getD · 0)) x dx e z dz k = sumFrom (fun i => slowT a n w (x + dx * i) * e.getD (z + dz * i) 0) k 0 0 := by
  rw [sumFrom_zero, tileDot]; exact dotWith_eq (g := fun x _ => slowT a n w x) (fun s hn x _ _ _ => tileAt_eq w s hn x) x dx 0 0 e z dz k
def dotting (f : ℕ → W) (dot : ℕ → ℕ → Array W → ℕ → ℕ → ℕ → W) (ok : ∀ x dx e z dz k, dot x dx e z dz k = sumFrom (fun i => f (x + dx * i) * Array.getD e (z + dz * i) 0) k 0 0) : Vec W := { Vec.of f with dot, dot_ok := ok }
def tileVec : Vec W := dotting (slowT a n w) (tileDot a n w (make 2048 (w.getD · 0))) (tileDot_eq a n w)
theorem tileVec_get (i) : let M := byteMat a n 64 true 64; (tileVec a n w).get i = sumFrom (fun s => M.f (32 * i + s / M.size false) (s % M.size false) * w.getD s 0) (32 * M.size false) 0 0 := slowT.eq_1 ..
@[noinline] def slowW (a : @& ByteArray) (n : ℕ) (w : @& Array W) (i : ℕ) : W := sumFrom (fun s => (byteMat a n 256 false 256).f (16 * i + s / 256) (s % 256) * w.getD s 0) (16 * 256) 0 0
/-- The same for 16 whole bytes. -/
def wholeVec : Vec W := let t := make 4096 (w.getD · 0); .of fun x =>
  if a.size < 4294967296 ∧ x < 4294967296 ∧ x < n / 16 then let o := 16 * x.toUInt64; Loops.look (F := W) t (fun i => 256 * i + rdB a (o + i)) 16 else slowW a n w x
theorem wholeVec_get (x) : let M := byteMat a n 256 false 256; (wholeVec a n w).get x = sumFrom (fun s => M.f (16 * x + s / M.size false) (s % M.size false) * w.getD s 0) (16 * M.size false) 0 0 := by
  refine .trans ?_ (slowW.eq_1 ..)
  simp only [wholeVec, Vec.of]; split; swap; rfl
  rename_i h
  rw [Loops.Ok.look _ _ _ (by decide), slowW, sumFrom_zero, sumFrom_zero, sum_grid]
  refine sum_congr rfl fun i hi => ?_
  have hi : i < 16 := mem_range.1 hi
  have d : byte a (16 * x + i) < 256 := UInt8.toNat_lt _
  have j : (256 * i.toUInt64 + rdB a (16 * x.toUInt64 + i.toUInt64)).toNat = i * 256 + byte a (16 * x + i) := by
    rw [UInt64.toNat_add, rdB_eq h.1, show (16 * x.toUInt64 + i.toUInt64).toNat = 16 * x + i by simp; omega, ← byte, UInt64.toNat_mul, to64 (by omega)]; simp; omega
  refine (Loops.Ok.get (F := W) 4096 (w.getD · 0) _ (by omega) (by omega)).trans ?_
  rw [j, sum_eq_single_of_mem _ (mem_range.2 d) fun v hv ne => ?_]
  all_goals simp only [byteMat, hotMat, digitAt, Bool.false_eq_true, if_false]
  · rw [show (i * 256 + _) / 256 = i by omega, if_pos (by omega), one_mul]
  · have := mem_range.1 hv; rw [show (i * 256 + v) / 256 = i by omega, if_neg (by omega), zero_mul]
def byteTiles : Mat W := if m = 64 ∧ q = 64 ∧ packed then { byteMat a n 64 true 64 with tile := 32, tiled := tileVec a n, tiled_ok := tileVec_get a n }
  else if m = 256 ∧ q = 256 ∧ packed = false then { byteMat a n 256 false 256 with tile := 16, tiled := wholeVec a n, tiled_ok := wholeVec_get a n } else byteMat a n m packed q
theorem byteTiles_f : (byteTiles a n m packed q).f = (byteMat a n m packed q).f := by unfold byteTiles; split_ifs with h h <;> first | (obtain ⟨rfl, rfl, rfl⟩ := h; rfl) | rfl
end KL.Word
