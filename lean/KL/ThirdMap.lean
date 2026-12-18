-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdMap.lean: maps from G to E that are linear over the bits, as a table for each byte. -/
import KL.ThirdWord
import KL.BinFold
namespace KL.Third
open HashCore Finset Late Run

/-- The sum of img n over the bits n. -/
noncomputable def lin (img : ℕ → Ef) : Gf →+ Ef where
  toFun a := ∑ n ∈ range 127, if a.bit n then img n else 0
  map_zero' := sum_eq_zero fun n _ => if_neg (by rw [show (0 : Gf).bit n = false from Nat.zero_testBit n]; simp)
  map_add' a b := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [Gf.bit_add]; cases a.bit n <;> cases b.bit n <;> simp [CharTwo.add_self_eq_zero]
theorem lin_apply (img a) : lin img a = ∑ n ∈ range 127, if a.bit n then img n else 0 := rfl
theorem lin_of (f : Gf →+ Ef) {img} (h : ∀ n < 127, img n = f (Gf.T ^ n)) : lin img = f := AddMonoidHom.ext fun a => by
  conv_rhs => rw [Gf.eq_bits a, map_sum]
  rw [lin_apply]
  exact sum_congr rfl fun n hn => by rw [h n (mem_range.1 hn)]; split <;> simp
/-- The subset sums of img o, .., img (o + n - 1). -/
def grow (img : @& Array Ef) (o : ℕ) : ℕ → Array Ef
  | 0 => #[0]
  | n + 1 => let t := grow img o n; let x := val img (o + n); t ++ t.map (add · x)
theorem grow_val (img o) : ∀ n, (grow img o n).size = 2 ^ n ∧ ∀ b < 2 ^ n, val (grow img o n) b = ∑ i ∈ range n, if b.testBit i then val img (o + i) else 0
  | 0 => ⟨rfl, fun b h => by obtain rfl : b = 0 := by omega
                             rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := grow_val img o n
    refine ⟨by simp [grow, h1, pow_succ, mul_two], fun b hb => ?_⟩
    rw [sum_range_succ, grow]
    by_cases q : b < 2 ^ n
    · rw [← h2 b q, Nat.testBit_lt_two_pow q]; simp [Late.val, h1, q, Array.getElem?_append]
    · obtain ⟨c, rfl⟩ : ∃ c, b = 2 ^ n + c := ⟨b - 2 ^ n, by omega⟩
      have hc : c < 2 ^ n := by rw [pow_succ] at hb; omega
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hc, sum_congr rfl fun i m => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 m)], ← h2 c hc]
      simp [Late.val, h1, hc, Array.getElem?_append]
def Map := {t : Array Ef // t.size = 4096}
def tabs (img : Array Ef) : Map := let t := Array.ofFn (n := 16) fun k => grow img (8 * k) 8; ⟨.ofFn (n := 4096) fun j => val (t.getD (j / 256) #[]) (j % 256), by simp⟩
@[inline] def Map.byte (t : Map) (a i o : UInt64) : Ef := rd t.1 (o + ((a >>> i) &&& 255)) 0
@[inline] def Map.eight (t : Map) (a o : UInt64) : Ef := add (add (add (t.byte a 0 o) (t.byte a 8 (o + 256))) (add (t.byte a 16 (o + 512)) (t.byte a 24 (o + 768))))
  (add (add (t.byte a 32 (o + 1024)) (t.byte a 40 (o + 1280))) (add (t.byte a 48 (o + 1536)) (t.byte a 56 (o + 1792))))
@[noinline] def Map.at (t : @& Map) (a : @& Y) : Ef := add (t.eight a.lo 0) (t.eight a.hi 2048)
theorem byte_tabs (img) (a i o : UInt64) (n k : ℕ) (hi : i.toNat % 64 = n) (ho : o.toNat = 256 * k) (hk : k < 16) :
    (tabs img).byte a i o = ∑ j ∈ range 8, if a.toNat.testBit (n + j) then val img (8 * k + j) else 0 := by
  have b : ((a >>> i) &&& 255).toNat = a.toNat / 2 ^ n % 2 ^ 8 := by rw [UInt64.toNat_and, shr a i n hi]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have lt : a.toNat / 2 ^ n % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  have e : (o + ((a >>> i) &&& 255)).toNat = 256 * k + a.toNat / 2 ^ n % 2 ^ 8 := by rw [UInt64.toNat_add, b, ho]; omega
  rw [Map.byte, rd_eq (by rw [(tabs img).2]; decide), e]
  refine Eq.trans ?_ ((((grow_val img (8 * k) 8).2 _ lt)).trans (sum_congr rfl fun j m => by rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (mem_range.1 m), Bool.true_and, add_comm j]))
  generalize a.toNat / 2 ^ n % 2 ^ 8 = x at lt
  simp [tabs, show 256 * k + x < 4096 by omega, show (256 * k + x) / 256 = k by omega, show x % 256 = x by omega, hk]
theorem eight_tabs (img) (a o : UInt64) (k : ℕ) (ho : o.toNat = 256 * k) (hk : k ≤ 8) : (tabs img).eight a o = ∑ j ∈ range 64, if a.toNat.testBit j then val img (8 * k + j) else 0 := by
  have p (d : UInt64) (j) (h : d.toNat = 256 * j) (hj : j < 8) : (o + d).toNat = 256 * (k + j) := by rw [UInt64.toNat_add]; omega
  rw [Map.eight, byte_tabs _ _ 56 _ 56 _ rfl (p _ 7 rfl (by omega)) (by omega), byte_tabs _ _ 48 _ 48 _ rfl (p _ 6 rfl (by omega)) (by omega), byte_tabs _ _ 40 _ 40 _ rfl (p _ 5 rfl (by omega)) (by omega),
    byte_tabs _ _ 32 _ 32 _ rfl (p _ 4 rfl (by omega)) (by omega), byte_tabs _ _ 24 _ 24 _ rfl (p _ 3 rfl (by omega)) (by omega), byte_tabs _ _ 16 _ 16 _ rfl (p _ 2 rfl (by omega)) (by omega),
    byte_tabs _ _ 8 _ 8 _ rfl (p _ 1 rfl (by omega)) (by omega), byte_tabs _ _ 0 _ 0 _ rfl ho (by omega), show 64 = 8 * 8 from rfl, sum_range_mul]
  simp only [add_eq, sum_range_succ (n := 7), sum_range_succ (n := 6), sum_range_succ (n := 5), sum_range_succ (n := 4), sum_range_succ (n := 3), sum_range_succ (n := 2), sum_range_succ (n := 1), sum_range_one]
  simp only [mul_add, add_assoc, mul_zero, zero_add, mul_one]
theorem at_tabs (img) (a : Y) : (tabs img).at a = lin (val img) a.g := by
  rw [Map.at, eight_tabs _ _ _ 0 rfl (by omega), eight_tabs _ _ _ 8 rfl le_rfl, lin_apply, show 127 = 64 + 63 from rfl, sum_range_add, sum_range_succ (fun j => if a.hi.toNat.testBit j then val img (8 * 8 + j) else 0) 63, Nat.testBit_lt_two_pow a.ok, add_eq]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i m => ?_) ((add_zero _).trans (sum_congr rfl fun i m => ?_))
  · rw [← show _ = a.g.bit i by simpa using a.word_bit (h := 0) (by omega) (mem_range.1 m), mul_zero, zero_add]; rfl
  · rw [← show _ = a.g.bit (64 + i) by simpa using a.word_bit (h := 1) le_rfl ((mem_range.1 m).trans (by omega))]; rfl
@[noinline] def monos : Array Y := .ofFn (n := 127) fun n => power Y.T n
/-- The map g to the sum over k < n of w k t (g c k). -/
def stage (t : Map) (n : ℕ) (w : ℕ → Ef) (c : Array Y) : Map := tabs (monos.map fun x => total (fun k => mul (w k) (t.at (x * c.getD k 0))) 0 n)
theorem at_stage {t : Map} {f : Gf →+ Ef} (h : ∀ a, t.at a = f a.g) (n w c) : ∃ F : Gf →+ Ef, (∀ a, (stage t n w c).at a = F a.g) ∧ ∀ a, F a = ∑ k ∈ range n, w k * f (a * (c.getD k 0).g) := by
  let F : Gf →+ Ef := ⟨⟨fun a => ∑ k ∈ range n, w k * f (a * (c.getD k 0).g), by simp⟩, fun a b => by simp [add_mul, mul_add, sum_add_distrib]⟩
  refine ⟨F, fun a => ?_, fun _ => rfl⟩
  rw [stage, at_tabs, lin_of F fun i hi => ?_]
  simp [Late.val, monos, hi, h, g_power, F]
end KL.Third
