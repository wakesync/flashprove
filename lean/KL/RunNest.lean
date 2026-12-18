-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunNest.lean: the loops compute plain nested sums. -/
import KL.RunCore
import KL.Sums
set_option linter.unusedSectionVars false
namespace KL.Run
open Finset
variable {F : Type} [CommRing F] [Loops F] [Loops.Ok F]

theorem sumFrom_eq (g : ℕ → F) : ∀ n lo acc, sumFrom g n lo acc = acc + ∑ i ∈ range n, g (lo + i)
  | 0, _, _ => by simp [sumFrom]
  | n + 1, lo, acc => by
    rw [sumFrom, sumFrom_eq g n, sum_range_succ']
    simp only [add_assoc, add_comm 1, add_zero]; ring
theorem sumFrom_zero (g : ℕ → F) (n) : sumFrom g n 0 0 = ∑ i ∈ range n, g i := by simp [sumFrom_eq]
theorem addIf_eq (c : ℕ → Bool) (g : ℕ → F) : ∀ n acc, addIf c g n acc = acc + ∑ i ∈ range n, (if c i then 1 else 0) * g i
  | 0, _ => by simp [addIf]
  | n + 1, acc => by rw [addIf, addIf_eq c g n, sum_range_succ]; split <;> ring
theorem horner_eq (b : F) (g : ℕ → F) : ∀ n acc, horner b g n acc = acc * b ^ n + ∑ i ∈ range n, b ^ i * g i
  | 0, _ => by simp [horner]
  | n + 1, acc => by rw [horner, horner_eq b g n, sum_range_succ]; ring
theorem power_eq (b : F) (n : ℕ) : power b n = b ^ n := by
  induction b, n using power.induct with
  | case1 b => rw [power]; simp
  | case2 b => rw [power]; simp
  | case3 b n h0 h1 h ih => rw [power, if_neg h0, if_neg h1]; simp only [h, if_true, ih]; rw [← sq, ← pow_mul, ← pow_succ']; congr 1; omega
  | case4 b n h0 h1 h ih => rw [power, if_neg h0, if_neg h1]; simp only [h, if_false, ih]; rw [← sq, ← pow_mul]; congr 1; omega
theorem sum_eq (g : ℕ → F) (n) : Loops.sum g n 0 = ∑ i ∈ range n, g i := by rw [Loops.Ok.sum, sumFrom_zero]
theorem dot_eq (g h : ℕ → F) (n) : Loops.dot g h n = ∑ i ∈ range n, g i * h i := by rw [Loops.Ok.dot, sumFrom_zero]
theorem some_eq (c) (g : ℕ → F) (n) : Loops.some c g n = ∑ i ∈ range n, (if c i then 1 else 0) * g i := by rw [Loops.Ok.some, addIf_eq, zero_add]
theorem pushAll_eq {α : Type} (f : ℕ → α) : ∀ n i acc, (pushAll f n i acc).toList = acc.toList ++ (List.range n).map fun j => f (i + j)
  | 0, _, _ => by simp [pushAll]
  | n + 1, i, acc => by simp [pushAll, pushAll_eq f n, List.range_succ_eq_map, Function.comp_def, add_assoc, add_comm 1]
theorem pushAll_get (f : ℕ → F) {n i : ℕ} (h : i < n) : (pushAll f n 0 #[]).getD i 0 = f i := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, pushAll_eq]; simp [h]
theorem within {j : UInt64} {n : ℕ} (hn : n < 2 ^ 32) : j < n.toUSize.toUInt64 ↔ j.toNat < n := by
  rw [UInt64.lt_iff_toNat_lt, USize.toNat_toUInt64, show n.toUSize.toNat = n from USize.toNat_ofNat_of_lt_32 hn]
theorem rd_eq {α : Type} {d : Array α} (h : d.size < 2 ^ 32) (j z) : rd d j z = d.getD j.toNat z := by
  unfold rd Array.getD
  split <;> rename_i g
  · rw [dif_pos (inside g).2]; simp [(inside g).1]
  · rw [dif_neg (mt (within h).2 g)]
theorem rdB_eq {d : ByteArray} (h : d.size < 2 ^ 32) (j) : (rdB d j).toNat = (d.get! j.toNat).toNat := by
  unfold rdB
  obtain ⟨d⟩ := d
  split <;> rename_i g
  · rw [UInt8.toNat_toUInt64, ByteArray.get!, getElem!_pos d _ (inside g).2]; simp [ByteArray.uget, (inside g).1]
  · rw [ByteArray.get!, getElem!_neg d _ (mt (within h).2 g)]; rfl
theorem short_n {s x dx i : ℕ} (h : short s x dx) (hi : i < 2 ^ 27) :
    s < 2 ^ 32 ∧ (x.toUInt64 + dx.toUInt64 * i.toUInt64).toNat = x + dx * i ∧ x + dx * i < 2 ^ 56 := by
  simp only [short, Bool.and_eq_true, decide_eq_true_eq] at h
  have : dx * i < 2 ^ 28 * 2 ^ 27 := Nat.mul_lt_mul'' h.2 hi
  refine ⟨by omega, ?_, by omega⟩
  simp only [UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64_eq, UInt64.toNat_ofNat', ← Nat.mul_mod, ← Nat.add_mod]
  omega
theorem to64 {n : ℕ} (h : n < 2 ^ 62) : n.toUInt64.toNat = n := by simp; omega
theorem dotWith_eq {f : UInt64 → UInt64 → F} {g : ℕ → ℕ → F} {s t : ℕ} (h : s < 2 ^ 32 → t < 2 ^ 32 → ∀ x y, x.toNat < 2 ^ 56 → y.toNat < 2 ^ 56 → f x y = g x.toNat y.toNat)
    (x dx y dy) (e : Array F) (z dz n) : dotWith f (fun _ => slowly (fun i => g (x + dx * i) (y + dy * i) * e.getD (z + dz * i) 0) n) s x dx t y dy e z dz n = ∑ i ∈ range n, g (x + dx * i) (y + dy * i) * e.getD (z + dz * i) 0 := by
  unfold dotWith
  split
  swap; exact sumFrom_zero ..
  rename_i c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := c
  rw [Loops.Ok.dot64 _ _ _ (by rwa [to64 (by omega)]), sumFrom_zero, to64 (by omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi := (mem_range.1 hi).trans h4
  have h1 := short_n h1 hi; have h2 := short_n h2 hi; have h3 := short_n h3 hi
  rw [h h1.1 h2.1 _ _ (by omega) (by omega), rd_eq h3.1, h1.2.1, h2.2.1, h3.2.1]
theorem dotA_eq (d : Array F) (x dx e z dz n) : dotA d x dx e z dz n = ∑ i ∈ range n, d.getD (x + dx * i) 0 * e.getD (z + dz * i) 0 :=
  dotWith_eq (g := fun x _ => d.getD x 0) (fun h _ _ _ _ _ => rd_eq h ..) x dx 0 0 e z dz n
theorem rd_byte {d : ByteArray} {t : Array F} (h : d.size < 2 ^ 32) (h' : t.size < 2 ^ 32) (x y : UInt64) (hy : y.toNat < 2 ^ 56) :
    rd t (256 * y + rdB d x) 0 = byteAt d t x.toNat y.toNat := by
  have := (d.get! x.toNat).toNat_lt
  rw [rd_eq h', byteAt, UInt64.toNat_add, UInt64.toNat_mul, rdB_eq h, show (256 : UInt64).toNat = 256 from rfl]
  congr 1; omega
theorem dotB_eq (d) (t : Array F) (x dx y dy e z dz n) : dotB d t x dx y dy e z dz n = ∑ i ∈ range n, byteAt d t (x + dx * i) (y + dy * i) * e.getD (z + dz * i) 0 :=
  dotWith_eq (g := byteAt d t) (fun h h' x y _ => rd_byte h h' x y) x dx y dy e z dz n
theorem dotV_eq (d : Array F) (p w x dx y dy e z dz n) : dotV d p w x dx y dy e z dz n = ∑ i ∈ range n, viaAt d p w (x + dx * i) (y + dy * i) * e.getD (z + dz * i) 0 := by
  unfold dotV; exact dotWith_eq (s := d.size + w) (t := p.size) (g := viaAt d p w) (fun h h' x y _ _ => by
    simp only [rd_eq h', farAt, viaAt, to64 (show w < 2 ^ 62 by omega)]
    split; swap; rfl
    have : w * p.getD y.toNat 0 < 2 ^ 32 * 2 ^ 30 := Nat.mul_lt_mul'' (by omega) ‹_›
    rw [rd_eq (by omega), UInt64.toNat_add, UInt64.toNat_mul, to64 (by omega), to64 (by omega), Nat.mod_eq_of_lt (a := w * _) (by omega), Nat.mod_eq_of_lt (by omega)]) x dx y dy e z dz n
theorem sumK_eq (d x dx) (e : Array F) (z dz n) : sumK d x dx e z dz n = ∑ i ∈ range n, (if bitAt d (x + dx * i) then 1 else 0) * e.getD (z + dz * i) 0 := by
  unfold sumK
  split
  swap; exact some_eq ..
  rename_i c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨h1, h2⟩, h4⟩ := c
  rw [Loops.Ok.sum64 _ _ (by rwa [to64 (by omega)]), sumFrom_zero, to64 (by omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi := (mem_range.1 hi).trans h4
  have h1 := short_n h1 hi; have h2 := short_n h2 hi
  simp only [Loops.Ok.keep, rd_eq h2.1, h2.2.1, ite_mul, one_mul, zero_mul, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, rdB_eq h1.1, h1.2.1, bitAt]
  refine if_congr ?_ rfl rfl
  rw [show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (a := _ % 2 ^ 3) (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow (_ + _)]
  simp
theorem get_byte {d : ByteArray} (t : Loops.Tab F) (h : d.size < 2 ^ 32) (x y : UInt64) : Loops.get t (256 * y + rdB d x) = byteT d t x.toNat y.toNat := by
  rw [byteT, ← rdB_eq h]; simp
theorem dotC_eq (d) (t : Loops.Tab F) (x dx y dy e z dz n) : dotC d t x dx y dy e z dz n = ∑ i ∈ range n, byteT d t (x + dx * i) (y + dy * i) * e.getD (z + dz * i) 0 :=
  dotWith_eq (g := byteT d t) (fun h _ x y _ _ => get_byte t h x y) x dx y dy e z dz n
theorem sumB_eq (d) (t : Loops.Tab F) (x dx y dy n) : sumB d t x dx y dy n = ∑ i ∈ range n, byteT d t (x + dx * i) (y + dy * i) := by
  unfold sumB
  split
  swap; exact sumFrom_zero ..
  rename_i c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨h1, h2⟩, h4⟩ := c
  rw [Loops.Ok.look _ _ _ (by rwa [to64 (by omega)]), sumFrom_zero, to64 (by omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi := (mem_range.1 hi).trans h4
  have h1 := short_n h1 hi; have h2 := short_n h2 hi
  rw [get_byte _ h1.1, h1.2.1, h2.2.1]
theorem geo_eq (b : F) : ∀ n i acc, geo b n (b ^ i) acc = pushAll (b ^ ·) n i acc
  | 0, _, _ => rfl
  | n + 1, i, _ => by rw [geo, ← pow_succ, geo_eq b n, pushAll]
theorem geo_from (b w : F) : ∀ n i acc, geo b n (w * b ^ i) acc = pushAll (w * b ^ ·) n i acc
  | 0, _, _ => rfl
  | n + 1, i, _ => by rw [geo, mul_assoc, ← pow_succ, geo_from b w n]; rfl
theorem geo_get (b : F) {n i : ℕ} (h : i < n) : (geo b n 1 #[]).getD i 0 = b ^ i := by rw [← pow_zero b, geo_eq, pushAll_get _ h]
theorem sum_grid (f : ℕ → F) (m) : ∀ q, ∑ i ∈ range (q * m), f i = ∑ j ∈ range q, ∑ i ∈ range m, f (j * m + i)
  | 0 => by simp
  | q + 1 => by rw [Nat.succ_mul, sum_range_add, sum_grid f m q, sum_range_succ]
theorem sum_blocks (f : ℕ → F) (n) : ∀ q, ∑ j ∈ range q, ∑ i ∈ range (min 256 (n - 256 * j)), f (256 * j + i) = ∑ i ∈ range (min n (256 * q)), f i
  | 0 => by simp
  | q + 1 => by
    rw [sum_range_succ, sum_blocks f n q]
    by_cases h : n ≤ 256 * q
    · rw [Nat.sub_eq_zero_of_le h, min_eq_left h, min_eq_left (a := n) (by omega)]; simp
    · rw [min_eq_right (a := n) (by omega), ← sum_range_add]; congr 2; omega
theorem powers_eq (b : F) (e z dz n) : powers b e z dz n = ∑ i ∈ range n, b ^ i * e.getD (z + dz * i) 0 := by
  unfold powers
  split
  · simp [horner_eq]
  · have := sum_blocks (fun i => b ^ i * e.getD (z + dz * i) 0) n (n / 256 + 1)
    rw [min_eq_left (a := n) (by omega)] at this
    simp only [dotA_eq, zero_add, one_mul, dot_eq, ← this, mul_sum, power_eq]
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    rw [geo_get _ ((mem_range.1 hi).trans_le (min_le_left ..)), geo_get _ (mem_range.1 hj), mul_add, add_assoc]; ring
theorem byteAt_eq (d : ByteArray) (w : Array F) (x : ℕ) {n y : ℕ} (h : y < n) :
    byteAt d (subsets w n) x y = ∑ i ∈ range 8, (if bitAt d (8 * x + i) then 1 else 0) * w.getD (8 * y + i) 0 := by
  have := (d.get! x).toNat_lt
  have k (h : ℕ) (g : h < 2) (v) (l : v < 16) := pushAll_get (fun j => Loops.some (j % 16).testBit (fun q => w.getD (4 * (j / 16) + q) 0) 4) (show 32 * y + 16 * h + v < 32 * n by omega)
  have b (i) (hi : i < 8) : bitAt d (8 * x + i) = (d.get! x).toNat.testBit i := by rw [bitAt, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl
  rw [byteAt]; generalize (d.get! x).toNat = v at *
  rw [subsets, pushAll_get _ (by omega), subset, nibbles, show (256 * y + v) / 256 = y by omega, show (256 * y + v) % 16 = v % 16 by omega, show (256 * y + v) / 16 % 16 = v / 16 by omega]
  refine (congrArg₂ _ (k 0 (by omega) _ (by omega)) (k 1 (by omega) _ (by omega))).trans ?_
  rw [some_eq, some_eq, show 8 = 4 + 4 from rfl, sum_range_add]
  refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_) <;> have hi := mem_range.1 hi <;> rw [b _ (by omega)]
  · rw [show (32 * y + 16 * 0 + v % 16) % 16 = v % 2 ^ 4 by omega, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]; congr 2; omega
  · rw [show (32 * y + 16 * 1 + v / 16) % 16 = v / 2 ^ 4 by omega, Nat.testBit_div_two_pow, add_comm i]; congr 2; omega
theorem byteT_eq (d : ByteArray) (w : Array F) (x : ℕ) {n y : ℕ} (h : y < n + 1) (g : n < 65536) :
    byteT d (Loops.make (256 * (n + 1)) (subset (nibbles w (n + 1)))) x y = ∑ i ∈ range 8, (if bitAt d (8 * x + i) then 1 else 0) * w.getD (8 * y + i) 0 := by
  have := (d.get! x).toNat_lt
  rw [← byteAt_eq d w x h, byteT, byteAt, subsets, pushAll_get _ (by omega), Loops.Ok.get _ _ _ (by omega) (by rw [to64] <;> omega), to64 (by omega)]
theorem ceil_le {a y d i : ℕ} (h : 0 < d) : (a - y + d - 1) / d ≤ i ↔ a ≤ y + d * i := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul, mul_comm i d]; omega
def bitsVal : List F → ℕ → F
  | [], _ => 1
  | c :: cs, j => (if j / 2 ^ cs.length % 2 = 1 then c else 1 - c) * bitsVal cs j
theorem eqTable_size : ∀ cs : List F, (eqTable cs).size = 2 ^ cs.length
  | [] => rfl
  | c :: cs => by simp [eqTable, eqTable_size cs, pow_succ, mul_two]
theorem eqTable_get : ∀ (cs : List F) (j : ℕ), (eqTable cs).getD (j % 2 ^ cs.length) 0 = bitsVal cs j
  | [], j => by simp [eqTable, bitsVal, Nat.mod_one]
  | c :: cs, j => by
    have hl : j % 2 ^ cs.length < (eqTable cs).size := by rw [eqTable_size]; exact Nat.mod_lt _ (by positivity)
    have ih := eqTable_get cs j
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hl, Option.getD_some] at ih
    rw [List.length_cons, Nat.mod_pow_succ, bitsVal, ← ih, Array.getD_eq_getD_getElem?]
    simp only [eqTable]
    rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ cs.length) with h | h
    · rw [h, Array.getElem?_append_left (by simpa using hl)]; simp [hl]; ring
    · rw [h, Array.getElem?_append_right (by simp [eqTable_size])]; simp [← eqTable_size]
      simp only [eqTable_size]; simp [hl, mul_comm]

def nest : List ℕ → List (Cur F) → F
  | [], cs => (cs.map (·.get 0)).prod
  | n :: ns, cs => ∑ i ∈ range (n + 1), nest ns (cs.map (Cur.at i))
theorem prodAt_eq : ∀ (cs : List (Cur F)) i, prodAt cs i = (cs.map (·.get i)).prod
  | [], _ => rfl
  | [c], _ => by simp [prodAt]
  | c :: d :: cs, i => by rw [prodAt, prodAt_eq (d :: cs)]; simp; simp
theorem at_get (c : Cur F) (i) : (c.at i).get 0 = c.get i := by simp [Cur.get, Cur.at]
theorem nest_still : ∀ (ns : List ℕ) (c : Cur F) (cs), (∀ s ∈ c.st, s = (0, 0)) → nest ns (c :: cs) = c.get 0 * nest ns cs
  | [], _, _, _ => by simp [nest]
  | n :: ns, c, cs, h => by
    have h0 : c.st.headD (0, 0) = (0, 0) := by cases hs : c.st <;> simp_all
    simp only [nest, mul_sum, List.map_cons]
    refine sum_congr rfl fun i _ => ?_
    rw [nest_still ns _ _ fun s hs => h s (List.mem_of_mem_tail hs), at_get]
    simp only [Cur.get, Cur.dx, Cur.dy, h0, zero_mul]
theorem nest_last (cs : List (Cur F)) (i) : prodAt cs i = nest [] (cs.map (Cur.at i)) := by simp [prodAt_eq, nest, Function.comp_def, at_get]
end KL.Run
