-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordMade.lean: the domain and bit matrices in runs of 32 columns, on words. -/
import KL.WordNoise
import KL.Rule
namespace KL.Word
open KL.Run HashCore HashCore.F128 Finset KL.Ends

/-! ## The domain -/

/-- Point i of every code of a power of two over i positions; from 2 ^ 32 on, cosets. -/
def point (i : ℕ) : ZMod p128 := 3 ^ (i / 2 ^ 32) * root 3 32 ^ bitrev 32 (i % 2 ^ 32)
theorem point_distinct : Set.InjOn point (Set.Iio (2 ^ 35)) := fun a ha b hb h => by
  have one := (isPrimitiveRoot_root two_pow_dvd_p128 three_pow_half (by decide +kernel) (le_refl 32)).pow_eq_one
  have k := Primes.powMod_cast p128 40 3 (2 ^ 32) (by decide +kernel)
  have apart : ∀ a < 8, ∀ b < 8, Primes.powMod p128 40 3 (2 ^ 32) ^ a % p128 = Primes.powMod p128 40 3 (2 ^ 32) ^ b % p128 → a = b := by decide +kernel
  have high := congrArg (· ^ 2 ^ 32) h
  simp only [point, mul_pow, pow_right_comm _ _ (2 ^ 32), one, one_pow, mul_one] at high
  rw [← Nat.cast_ofNat (R := ZMod p128), ← k, ← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff'] at high
  have same := apart _ (Nat.div_lt_of_lt_mul ha) _ (Nat.div_lt_of_lt_mul hb) high
  rw [point, point, same] at h
  have := congrArg Fin.val (pts_p128 (l := 32) le_rfl (pow_ne_zero _ (by decide +kernel)) (a₁ := ⟨_, Nat.mod_lt a (Nat.two_pow_pos _)⟩) (a₂ := ⟨_, Nat.mod_lt b (Nat.two_pow_pos _)⟩) h)
  rw [← Nat.div_add_mod a (2 ^ 32), same, show a % _ = _ from this, Nat.div_add_mod]
@[noinline] def rootW : W := power (ofNat 3) (2 ^ 96 - 9)
def domain : Rep W := .fn fun l => if inB l [2 ^ 35 - 1] then power (ofNat 3) (l.headD 0 / 2 ^ 32) * power rootW (bitrev 32 (l.headD 0 % 2 ^ 32)) else 0
theorem bitrev_add (a t) : ∀ b, bitrev (a + b) t = bitrev a (t % 2 ^ a) * 2 ^ b + bitrev b (t / 2 ^ a)
  | 0 => by
    simp only [bitrev, add_zero, pow_zero, mul_one, List.range_zero, List.foldl_nil]
    refine List.foldl_ext _ _ _ fun _ i m => congrArg _ ?_
    rw [← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.1 m), Bool.true_and]
  | b + 1 => by
    have := bitrev_add a t b
    simp only [bitrev, ← add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at this ⊢
    rw [this, Nat.div_div_eq_div_mul, ← pow_add]; ring
@[noinline] def turns : Array W := pushAll (fun j => power rootW (bitrev 8 (j % 256) * 2 ^ (8 * (j / 256)))) 1024 0 #[]
/-- The same by bytes of the place. -/
def domainFast : Rep W := .fn fun l => match l with
  | [i] => if i >>> 32 = 0 then turns.getD (768 + i % 256) 0 * turns.getD (512 + i / 256 % 256) 0 * (turns.getD (256 + i / 65536 % 256) 0 * turns.getD (i / 16777216) 0) else domain.val l
  | _ => domain.val l
@[csimp] theorem domain_fast : @domain = @domainFast := congrArg Rep.fn <| funext fun l => Eq.symm <| by
  split; swap; rfl
  split; swap; rfl
  rename_i i h
  rw [Nat.shiftRight_eq_div_pow] at h
  rw [turns, pushAll_get _ (by omega), pushAll_get _ (by omega), pushAll_get _ (by omega), pushAll_get _ (by omega), if_pos (by simp; omega), List.headD_cons, h, Nat.mod_eq_of_lt (a := i) (b := 2 ^ 32) (by omega),
    bitrev_add 8 i 24, bitrev_add 8 _ 16, bitrev_add 8 _ 8]
  simp only [power_eq, pow_zero, one_mul, ← pow_add, add_assoc]
  rw [show i / 16777216 / 256 = 0 by omega, mul_zero, pow_zero, mul_one]
  refine congrArg _ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg _ (by omega))))) <;> exact congrArg₂ (bitrev 8 · * 2 ^ ·) (by omega) (by omega)
theorem domain_val [Big p128] (G : Ground p128) (h : G.pt = point) (l) : toZ (domain.val l) = domLeaf G l := by
  simp only [domain, Rep.val, domLeaf, clip, inB_iff, h, point, rootW, power_eq]
  split
  · exact (map_mul words ..).trans <| congrArg₂ (· * ·) ((map_pow words ..).trans (congrArg (· ^ _) (toZ_ofNat 3))) <| (map_pow words ..).trans (congrArg (· ^ _) ((map_pow words ..).trans (congrArg₂ (· ^ ·) (toZ_ofNat 3) (by decide +kernel))))
  · exact Nat.cast_zero

/-! ## Lanes -/

@[inline] def cross (s m a b : UInt64) : UInt64 × UInt64 := let t := ((a >>> s) ^^^ b) &&& m; (a ^^^ (t <<< s), b ^^^ t)
@[inline] def twist (a : UInt64) : UInt64 := let t := ((a >>> 31) ^^^ a) &&& 0xAAAAAAAA; a ^^^ t ^^^ (t <<< 31)
/-- In each 32 bytes, eight rows of 32 bits become 32 columns of eight. -/
def turnU (d : @& ByteArray) (n i : UInt64) (b : ByteArray) : ByteArray :=
  if h : i < n then
    let x := cross 4 0x0F0F0F0F0F0F0F0F (lo d (2 * i)) (lo d (2 * i + 1)); let y := cross 4 0x0F0F0F0F0F0F0F0F (hi d (2 * i)) (hi d (2 * i + 1))
    let u := cross 2 0x3333333333333333 x.1 y.1; let v := cross 2 0x3333333333333333 x.2 y.2
    turnU d n (i + 1) (write (write b (2 * i) (twist u.1) (twist u.2)) (2 * i + 1) (twist v.1) (twist v.2))
  else b
termination_by n.toNat - i.toNat
decreasing_by exact down h
def turn (d : ByteArray) (n : ℕ) : ByteArray := let m := 16 * (n / 32 + 1); turnU d m.toUInt64 0 (zeros (32 * m))
@[inline] def gain {β : Type} (d t : @& ByteArray) (o k : UInt64) (next : UInt64 → UInt64 → UInt64 → β) (s0 s1 s2 : UInt64) : β :=
  let j := 256 * k + rdB d (o + 32 * k); plus s0 s1 s2 (lo t j) (hi t j) next
theorem gain_eq {d t o k} {next : UInt64 → UInt64 → UInt64 → W} {a : W} {m : ℕ} (h : ∀ s0 s1 s2, s2.toNat ≤ m + 1 → next s0 s1 s2 = low s0 s1 s2 + a) (hm : m < 99) (s0 s1 s2) (hs : s2.toNat ≤ m) :
    gain d t o k next s0 s1 s2 = low s0 s1 s2 + (get t (256 * k + rdB d (o + 32 * k)) + a) := by
  obtain ⟨t0, t1, t2, e, h1, h2⟩ := plus_ok s0 s1 s2 (lo t (256 * k + rdB d (o + 32 * k))) (hi t (256 * k + rdB d (o + 32 * k))) next (by omega)
  rw [gain, e, h _ _ _ (by omega), ← add_assoc]
  refine congrArg (· + a) (W.ext ?_)
  rw [val_add, low_val, low_val, h1, get_val, bytes_add t 8 8, ← lo_n, ← hi_n, ← Nat.add_mod]; rfl
@[inline] def sixteen (d t : @& ByteArray) (o : UInt64) : W := (gain d t o 0 <| gain d t o 1 <| gain d t o 2 <| gain d t o 3 <| gain d t o 4 <| gain d t o 5 <| gain d t o 6 <| gain d t o 7 <| gain d t o 8 <| gain d t o 9 <| gain d t o 10 <| gain d t o 11 <| gain d t o 12 <| gain d t o 13 <| gain d t o 14 <| gain d t o 15 low) 0 0 0
theorem sixteen_eq (d t o) : sixteen d t o = ∑ k ∈ range 16, get t (256 * k.toUInt64 + rdB d (o + 32 * k.toUInt64)) := by
  refine (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (gain_eq (fun _ _ _ (_ : _ ≤ 16) => (add_zero _).symm) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega) 0 0 0 le_rfl).trans ?_
  simp only [low0, sum_range_succ, sum_range_zero, zero_add, add_zero, add_assoc]; rfl
/-- The sum of the weights of column j's bits, from their subset sums. -/
@[inline] def column (d : @& ByteArray) (t : @& ByteArray) (n j : UInt64) : W :=
  let o := (j >>> (5 : UInt64)) * 512 + ((j >>> (1 : UInt64)) &&& 3) * 8 + (j &&& 1) * 4 + ((j >>> (3 : UInt64)) &&& 3)
  Loops.keep (j < n) (sixteen d t o)
def columnAt (d t : ByteArray) (n j : ℕ) : W := if j < n then column d t n.toUInt64 j.toUInt64 else 0
@[noinline] def slowC (d t : @& ByteArray) (n x dx : ℕ) (e : @& Array W) (z dz k : ℕ) : W := slowly (fun i => columnAt d t n (x + dx * i) * e.getD (z + dz * i) 0) k
@[inline] def columnDot (d t : @& ByteArray) (n x dx : ℕ) (e : @& Array W) (z dz k : ℕ) : W := let m := n.toUInt64
  dotWith (fun x _ => column d t m x) (fun _ => slowC d t n x dx e z dz k) 0 x dx 0 0 0 e z dz k
theorem columnDot_eq (d t) {n} (hn : n < 2 ^ 28 - 32) (x dx e z dz k) : columnDot d t n x dx e z dz k = sumFrom (fun i => columnAt d t n (x + dx * i) * e.getD (z + dz * i) 0) k 0 0 :=
  (dotWith_eq (f := fun x _ => column d t n.toUInt64 x) (s := 0) (t := 0) (g := fun x _ => columnAt d t n x) (fun _ _ x _ _ _ => by
    simp only [columnAt, column, Loops.Ok.keep, UInt64.lt_iff_toNat_lt, to64 (show n < 2 ^ 62 by omega), Nat.toUInt64_eq, UInt64.ofNat_toNat, decide_eq_true_eq]
    split <;> simp [*]) x dx 0 0 e z dz k).trans (sumFrom_zero ..).symm
def columns (d t : ByteArray) (n : ℕ) (hn : n < 2 ^ 28 - 32) : Vec W :=
  { Vec.of (columnAt d t n) with
    dot := columnDot d t n
    dot_ok := columnDot_eq d t hn
    dots x dx ex e z dz ez k u acc := pushAll (fun j => columnDot d t n (x + dx * j) ex e (z + dz * j) ez k) u 0 acc
    dots_ok x dx ex e z dz ez k u acc := by simp only [columnDot_eq d t hn]; rfl }
def packed (w : Array W) : ByteArray := let t := nibbles w 16; make 4096 (subset t)
@[inline] def laneAt (d : ByteArray) (n k j : ℕ) : Bool := k < 128 ∧ j < n ∧ bitAt d (lane k j)
theorem bytes_bit (b : ByteArray) : ∀ n o p, p < 8 * n → (bytes b n o).testBit p = bitAt b (8 * o + p)
  | n + 1, o, p, h => by
    have := (b.get! o).toNat_lt
    rw [bytes, byte, add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ this]
    split
    · rw [bitAt, show (8 * o + p) / 8 = o by omega, show (8 * o + p) % 8 = p by omega]
    · rw [bytes_bit b n _ _ (by omega)]; congr 1; omega
theorem write_bit (b : ByteArray) (j x y : UInt64) (hb : b.size < 2 ^ 32) (h : 16 * j.toNat + 16 ≤ b.size) (p) : bitAt (write b j x y) p =
    if p / 128 = j.toNat then (if p / 64 % 2 = 0 then x else y).toNat.testBit (p % 64) else bitAt b p := by
  have : p % 8 < 8 := by omega
  rw [bitAt, ← byte, byte_put _ _ _ _ hb h, show 256 = 2 ^ 8 from rfl]
  split_ifs <;> first | omega | rfl | (simp only [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, this, decide_true, Bool.true_and]; congr 1; omega)
theorem cross_bit {s m : UInt64} {k : ℕ} (hs : s.toNat % 64 = k) (hk : k = 2 ∨ k = 4) (hm : ∀ p < 64, m.toNat.testBit p = decide (p / k % 2 = 0)) (a b) {p} (h : p < 64) :
    (cross s m a b).1.toNat.testBit p = (if p / k % 2 = 0 then a.toNat.testBit p else b.toNat.testBit (p - k)) ∧
    (cross s m a b).2.toNat.testBit p = (if p / k % 2 = 0 then a.toNat.testBit (k + p) else b.toNat.testBit p) := by
  simp only [cross, UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, hs, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hm p h, hm (p - k) (by omega), h]
  by_cases g : p / k % 2 = 0
  · have : ¬ (k ≤ p ∧ (p - k) / k % 2 = 0) := by rcases hk with rfl | rfl <;> omega
    by_cases l : k ≤ p <;> simp only [l] at this ⊢ <;> simp_all [show ∀ a b, (a ^^ (b ^^ a)) = b by decide]
  · have : k ≤ p ∧ (p - k) / k % 2 = 0 := by rcases hk with rfl | rfl <;> omega
    simp [g, this]
theorem twist_bit (a : UInt64) {p} (h : p < 64) : (twist a).toNat.testBit p = a.toNat.testBit (32 * (p % 2) + p % 32 / 2 * 2 + p / 32) := by
  have hm : ∀ p < 64, (0xAAAAAAAA : UInt64).toNat.testBit p = decide (p < 32 ∧ p % 2 = 1) := by decide
  simp only [twist, UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, show (31 : UInt64).toNat % 64 = 31 from rfl, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hm p h, hm (p - 31) (by omega), h]
  interval_cases p <;> simp [show ∀ a b, (a ^^ (b ^^ a)) = b by decide]
/-- Where a bit of 32 turned bytes comes from. -/
def source (p : ℕ) : ℕ := 32 * (p % 8) + (p / 8 % 4 * 8 + p / 64 * 2 + p / 32 % 2)
theorem chunk_bit {a b c d : UInt64} {Q : ℕ → Bool} (ha : ∀ p < 64, a.toNat.testBit p = Q p) (hb : ∀ p < 64, b.toNat.testBit p = Q (64 + p))
    (hc : ∀ p < 64, c.toNat.testBit p = Q (128 + p)) (hd : ∀ p < 64, d.toNat.testBit p = Q (192 + p)) {p} (h : p < 64) :
    let x := cross 4 0x0F0F0F0F0F0F0F0F a c; let y := cross 4 0x0F0F0F0F0F0F0F0F b d; let u := cross 2 0x3333333333333333 x.1 y.1; let v := cross 2 0x3333333333333333 x.2 y.2
    (twist u.1).toNat.testBit p = Q (source p) ∧ (twist u.2).toNat.testBit p = Q (source (64 + p)) ∧
      (twist v.1).toNat.testBit p = Q (source (128 + p)) ∧ (twist v.2).toNat.testBit p = Q (source (192 + p)) := by
  have c4 := @cross_bit 4 0x0F0F0F0F0F0F0F0F 4 rfl (by simp) (by decide)
  have c2 := @cross_bit 2 0x3333333333333333 2 rfl (by simp) (by decide)
  interval_cases p <;> simp [twist_bit, c2, c4, ha, hb, hc, hd, source, -Nat.testBit_zero]
theorem turnU_bit (d) (n : UInt64) (p) (m : ℕ) : ∀ (i : UInt64) (b : ByteArray), i.toNat + m = n.toNat → b.size = 32 * n.toNat → b.size < 2 ^ 32 →
    (turnU d n i b).size = b.size ∧ bitAt (turnU d n i b) p = if i.toNat ≤ p / 256 ∧ p / 256 < n.toNat then bitAt d (256 * (p / 256) + source (p % 256)) else bitAt b p := by
  induction m with
  | zero => intro i b h _ _; rw [turnU, dif_neg fun l => by have := succ_n l; omega, if_neg (by omega)]; simp
  | succ m ih =>
    intro i b h h1 h2
    have l : i < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have := succ_n l
    have e0 : (2 * i).toNat = 2 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e1 : (2 * i + 1).toNat = 2 * i.toNat + 1 := by rw [UInt64.toNat_add, e0]; simp; omega
    obtain ⟨k0, k1, k2, k3⟩ := chunk_bit (a := lo d (2 * i)) (b := hi d (2 * i)) (c := lo d (2 * i + 1)) (d := hi d (2 * i + 1)) (Q := fun q => bitAt d (256 * i.toNat + q))
      (fun p h => by rw [lo_n, bytes_bit _ _ _ _ h]; congr 1; omega) (fun p h => by rw [hi_n, bytes_bit _ _ _ _ h]; congr 1; omega)
      (fun p h => by rw [lo_n, bytes_bit _ _ _ _ h]; congr 1; omega) (fun p h => by rw [hi_n, bytes_bit _ _ _ _ h]; congr 1; omega) (Nat.mod_lt p (by omega))
    rw [turnU, dif_pos l]
    refine (ih _ _ (by omega) (by rwa [size_put, size_put]) (by rwa [size_put, size_put])).imp (by simp [size_put]) fun e => e.trans ?_
    rw [write_bit _ _ _ _ (by rwa [size_put]) (by rw [size_put]; omega), write_bit _ _ _ _ h2 (by omega), e0, e1]
    split_ifs <;> first | omega | rfl | (simp only [k0, k1, k2, k3]; congr 3 <;> omega)
theorem columnAt_eq (d : ByteArray) (w : Array W) {n : ℕ} (hn : n < 2 ^ 28 - 32) (j) :
    columnAt (turn d n) (packed w) n j = ∑ k ∈ range 128, (if laneAt d n k j then 1 else 0) * w.getD k 0 := by
  unfold columnAt; split; swap; · simp [laneAt, *]
  have key (p) := turnU_bit d (16 * (n / 32 + 1)).toUInt64 p (16 * (n / 32 + 1)) 0 (zeros (32 * (16 * (n / 32 + 1)))) (by rw [to64 (by omega)]; simp)
    (by rw [size_zeros, to64 (by omega)]) (by rw [size_zeros]; omega)
  have size : (subsets w 16).size < 2 ^ 32 := by rw [← Array.length_toList, subsets, pushAll_eq]; simp
  simp only [column, Loops.Ok.keep]
  rw [if_pos (by simpa [UInt64.lt_iff_toNat_lt] using by omega), sixteen_eq, show 128 = 16 * 8 from rfl, sum_grid]
  refine sum_congr rfl fun k hk => ?_
  have hk : k < 16 := mem_range.1 hk
  have fits (x) : (256 * k.toUInt64 + rdB (turn d n) x).toNat < 4096 := by
    have := ((turn d n).get! x.toNat).toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_mul, rdB_eq (d := turn d n) ((key 0).1.trans_lt (by rw [size_zeros]; omega)), to64 (by omega)]; simp at this ⊢; omega
  rw [show get (packed w) _ = _ from Loops.Ok.get (F := W) 4096 _ _ (by omega) (fits _), ← pushAll_get (subset _) (n := 256 * 16) (fits _), ← subsets, ← rd_eq size, turn, rd_byte ((key 0).1.trans_lt (by rw [size_zeros]; omega)) size _ _ (by rw [to64] <;> omega), to64 (show k < 2 ^ 62 by omega), byteAt_eq _ _ _ hk, mul_comm k]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.1 hr
  generalize ho : UInt64.toNat (_ + _) = o
  have : o = j / 32 * 512 + j / 2 % 4 * 8 + j % 2 * 4 + j / 8 % 4 + 32 * k := by
    have a (x : ℕ) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
    simp [← ho, UInt64.toNat_add, UInt64.toNat_mul, Nat.shiftRight_eq_div_pow, a, Nat.mod_eq_of_lt (show j < 18446744073709551616 by omega)]; omega
  rw [(key _).2, to64 (by omega), if_pos (c := _ ∧ _) (by simp; omega), show 256 * _ + source _ = lane (8 * k + r) j by
    have : j % 32 / 2 % 4 = j / 2 % 4 := by omega
    have : j % 32 / 8 = j / 8 % 4 := by omega
    have : j % 32 < 32 := by omega
    rw [show (8 * o + r) % 256 = 8 * (j % 32 / 2 % 4 * 8 + j % 32 % 2 * 4 + j % 32 / 8) + r by omega, show (8 * o + r) / 256 = 16 * (j / 32) + k by omega, lane,
      (by decide : ∀ c < 32, ∀ r < 8, source (8 * (c / 2 % 4 * 8 + c % 2 * 4 + c / 8) + r) = 32 * r + c) _ this _ hr]; omega]
  simp [laneAt, *, show 8 * k + r < 128 by omega]
def laneMat (d : ByteArray) (n : ℕ) : Mat W where
  f k j := if laneAt d n k j then 1 else 0
  size left := if left then 128 else n
  times left w := if h : left ∧ n < 2 ^ 28 - 32 then columns (turn d n) (packed w) n h.2
    else .of fun i => Loops.some (fun t => if left then laneAt d n t i else laneAt d n i t) (w.getD · 0) (if left then 128 else n)
  ok left w i := by
    rw [sumFrom_zero]
    split
    · rename_i h; obtain ⟨rfl, h⟩ := h; exact columnAt_eq d w h i
    · refine (some_eq ..).trans ?_; cases left <;> rfl
  bits := true
  bits_ok _ k j := by split <;> simp
/-- Made.lanes n, from the label's bytes. -/
def lanes (n : ℕ) (d : ByteArray) : Rep W := .mat (laneMat d (n - 1 + 1))
theorem lanes_val [Big p128] {n d} {x : ℕ → ℕ} (h : ∀ i < 4096 * ((n - 1) / 32 + 1), bitAt d i = (x (i / 256)).testBit (i % 256)) (gen l) :
    toZ ((lanes n d).val l) = (Made.lanes n).val gen x l := by
  have z0 : toZ 0 = 0 := Nat.cast_zero
  have z1 : toZ 1 = 1 := Nat.cast_one
  simp only [lanes, Rep.val, laneMat, Made.val, clip, Made.shape, laneAt, apply_ite toZ, z0, z1]
  by_cases g : In l [127, n - 1]
  · obtain _ | ⟨hk, _ | ⟨hj, _ | _⟩⟩ := g
    rename_i k j
    have : j / 32 ≤ (n - 1) / 32 := Nat.div_le_div_right hj
    simp [hk, hj, Nat.lt_succ_iff, h (lane k j) (by unfold lane; omega)]
  · rw [if_neg g]
    split; swap; rfl
    obtain ⟨k, j, rfl⟩ := List.length_eq_two.1 ‹_›
    exact if_neg fun c => g (by simp at c ⊢; omega)
end KL.Word
