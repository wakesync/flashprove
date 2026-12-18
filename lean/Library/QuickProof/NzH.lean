-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part.
QuickProof/NzH.lean: the laws of Quick/NzH. Its constants are those of blake2b-ref.c of the BLAKE2 reference source code package, Copyright 2012, Samuel Neves, used under CC0 1.0 Universal.
-/
import Quick.NzH
import QuickProof.SpNz
import QuickProof.ChMatHash
namespace Quick.Nz
open HashCore Quick.Nets Quick.Run Finset
open _root_.Run.Blake2b

/-! ### The digest -/

theorem six8_eq (m0 m1 m2 m3 m4 : UInt64) : six8 m0 m1 m2 m3 m4 = compW (firstState 0 64).h m0 m1 m2 m3 m4 64 0 0 0 0 0 0 0 0 0 0 41 true := by
  have a : (firstState 0 64).h = ⟨0x6a09e667f2bdc948, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩ := by decide
  have b : IV = ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩ := by decide
  have c : (0x1f83d9abfb41bd6b : UInt64) ^^^ mark true = 0xe07c265404be4294 := by decide
  have d : (0x510e527fade682d1 : UInt64) ^^^ 41 = 0x510e527fade682f8 := by decide
  simp only [six8, compW, compT, a, b, c, d, UInt64.xor_zero]

theorem wide_words (l : Bytes) (m0 m1 m2 m3 m4 : UInt64) (hn : l.length = 41)
    (hN : ofLE l = m0.toNat + 2 ^ 64 * (m1.toNat + 2 ^ 64 * (m2.toNat + 2 ^ 64 * (m3.toNat + 2 ^ 64 * (m4.toNat + 2 ^ 64 * ((64 : UInt64).toNat + 2 ^ 64 * 0)))))) :
    blake2bWide l = six8 m0 m1 m2 m3 m4 := by
  have e2 : ofLE ((L l.toByteArray).drop 0) = ofLE l := by rw [L_toByteArray, List.drop_zero]
  have e3 : setLastblock (incrementCounter (firstState 0 64) (41 : ℕ).toUInt64) = ⟨(firstState 0 64).h, 41, 0, mark true, 0⟩ := by decide
  simp only [blake2bWide, message, List.size_toByteArray, hn, show (41 - 1) / 128 = 0 from rfl, updateBlocks, finalBlock, Nat.mul_zero, Nat.sub_zero, e3,
    compress_wd _ _ _ _ _ _ e2, six8_eq]
  simp only [hN, wd_succ, wd_zero, wd_nil]

theorem toU_n (x : ℕ) : x.toUInt64.toNat = x % 2 ^ 64 := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']

/-- The fifth word: the place and the block's number, 32 bits each. -/
theorem fifth_n (pos b : ℕ) : (lo pos.toUInt64 + (b.toUInt64 <<< 32)).toNat = pos % 2 ^ 32 + 2 ^ 32 * (b % 2 ^ 32) := by
  rw [UInt64.toNat_add, lo, lo32_n, UInt64.toNat_shiftLeft, toU_n, toU_n, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
  omega

/-- The digest of block b. -/
def Key.dg (K : Key) (pos b : ℕ) : ChainingValue := six8 K.m0 K.m1 K.m2 K.m3 (lo pos.toUInt64 + (b.toUInt64 <<< 32))

theorem wide_key (S pos b : ℕ) : blake2bWide (le 32 S ++ le 4 pos ++ le 4 b ++ [64]) = (keyOf S).dg pos b := by
  refine wide_words _ _ _ _ _ _ (by simp only [List.length_append, le_length, List.length_singleton]) ?_
  simp only [Run.ofLE_append, Run.ofLE_le, List.length_append, le_length, fifth_n, keyOf, toU_n, Nat.shiftRight_eq_div_pow]
  rw [show ofLE [64] = 64 from rfl, show (64 : UInt64).toNat = 64 from rfl]
  omega

theorem pick_lt (d : ChainingValue) (j : UInt64) : (pick d j).toNat < 2 ^ 32 := by
  unfold pick
  generalize (if j < 8 then _ else _ : UInt64) = x
  dsimp only
  split
  · exact lo_lt _
  · rw [hi32_n]; have := x.toNat_lt; omega

theorem pick_n (d : ChainingValue) (j : ℕ) (hj : j < 16) : (pick d j.toUInt64).toNat = wide32 (wideNat d) j := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := d
  have e : wideNat ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ = h0.toNat + 2 ^ 64 * (h1.toNat + 2 ^ 64 * (h2.toNat + 2 ^ 64 * (h3.toNat + 2 ^ 64 * (h4.toNat + 2 ^ 64 *
      (h5.toNat + 2 ^ 64 * (h6.toNat + 2 ^ 64 * (h7.toNat + 2 ^ 64 * 0))))))) := by
    have p : ∀ k, 2 ^ (k + 64) = 2 ^ 64 * 2 ^ k := fun k => by rw [Nat.pow_add, Nat.mul_comm]
    have q : ∀ a b c d e f g h K : ℕ, a + b * K + c * (K * K) + d * (K * (K * K)) + e * (K * (K * (K * K))) + f * (K * (K * (K * (K * K)))) +
        g * (K * (K * (K * (K * (K * K))))) + h * (K * (K * (K * (K * (K * (K * K)))))) =
        a + K * (b + K * (c + K * (d + K * (e + K * (f + K * (g + K * (h + K * 0))))))) := by intros; ring
    rw [← q, ← p 64, ← p (64 + 64), ← p (64 + 64 + 64), ← p (64 + 64 + 64 + 64), ← p (64 + 64 + 64 + 64 + 64), ← p (64 + 64 + 64 + 64 + 64 + 64)]
    repeat rw [← Nat.shiftLeft_eq]
    rfl
  have w : ∀ N j : ℕ, wide32 N (2 * j) = (lo (wd N j)).toNat ∧ wide32 N (2 * j + 1) = (wd N j >>> 32).toNat := fun N j => by
    rw [lo, lo32_n, hi32_n, wd_toNat, wide32, wide32, show 32 * (2 * j + 1) = 64 * j + 32 by omega, show 32 * (2 * j) = 64 * j by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul]
    generalize N / 2 ^ (64 * j) = q
    omega
  rw [e]
  interval_cases j
  · rw [(w _ 0).1]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 0).2]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 1).1]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 1).2]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 2).1]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 2).2]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 3).1]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 3).2]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 4).1]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 4).2]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 5).1]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 5).2]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 6).1]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 6).2]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 7).1]; simp only [wd_succ, wd_zero]; rfl
  · rw [(w _ 7).2]; simp only [wd_succ, wd_zero]; rfl

theorem at_dg (K : Key) (pos v : ℕ) : K.at pos v = pick (K.dg pos (v / 16)) (v % 16).toUInt64 := by
  have a : (v.toUInt64 >>> 4) <<< 32 = (v / 16).toUInt64 <<< 32 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, toU_n, toU_n, show (32 : UInt64).toNat % 64 = 32 from rfl,
      show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have b : v.toUInt64 &&& 15 = (v % 16).toUInt64 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and, toU_n, toU_n, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [Key.at, hwU, a, b, Key.dg]

theorem at_lt32 (K : Key) (pos v : ℕ) : (K.at pos v).toNat < 2 ^ 32 := by rw [at_dg]; exact pick_lt _ _

/-- The number of a word, at every key, place and word. -/
theorem at_n (S pos v : ℕ) : ((keyOf S).at pos v).toNat = wide32 (blake2b64 (le 32 S ++ le 4 pos ++ le 4 (v / 16) ++ [64])) (v % 16) := by
  rw [at_dg, pick_n _ _ (Nat.mod_lt _ (by decide)), blake2b64, wide_key]

/-! ### The sums -/

variable {tn : Array ℕ} {t : Tb}

/-- The places of 16 numbers. -/
def wsOf (W : ℕ → UInt64) : Ws := ⟨idx (W 0), idx (W 1), idx (W 2), idx (W 3), idx (W 4), idx (W 5), idx (W 6), idx (W 7), idx (W 8), idx (W 9), idx (W 10), idx (W 11), idx (W 12), idx (W 13), idx (W 14), idx (W 15), 0⟩

theorem mac_ws (ht : tbOf tn = some t) (s : Ac) (W : ℕ → UInt64) (hW : ∀ j, (W j).toNat < 2 ^ 32) (e : Array F) (i l r : ℕ) (hl : l < 5) (hr : r < 4) :
    (mac s t (wsOf W) (blkOf e i)).tot l r = s.tot l r + .ofNat (∑ j ∈ range 16, lane r (fun j => ent tn (W j) * lim e[i + j]! l) j) := by
  simp only [sum_range_succ, range_zero, sum_empty, lane, Nat.reduceMod]
  interval_cases r <;> simp only [Nat.reduceEqDiff, if_true, if_false, Nat.zero_add, Nat.add_zero, UInt64.ofNat_add, reduceIte] <;>
    interval_cases l <;> simp only [mac, wsOf, blkOf, Ac.tot, at_idx ht _ (hW _), m32_limb, Nat.add_zero]

theorem ix8_ws (o : Ix) (d : ChainingValue) : (ix8 o d.h0 d.h1 d.h2 d.h3 d.h4 d.h5 d.h6 d.h7).ws = wsOf fun j => pick d j.toUInt64 := by
  have a : ∀ x : UInt64, (idx32 x.toUInt32).toUInt64 = idx (lo x) := fun x => by
    rw [← idx32_eq _ (lo_lt x)]
    congr 2
    rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, lo, lo32_n, Nat.mod_mod]
  have b : ∀ x : UInt64, lo (x >>> 32) = x >>> 32 := fun x => lo_of (by rw [hi32_n]; have := x.toNat_lt; omega)
  simp only [ix8, Ix.ws, wsOf, a, b]
  rfl

/-- Four digests side by side. -/
def D32.of (a b c d : ChainingValue) : D32 := ⟨a.h0, a.h1, a.h2, a.h3, a.h4, a.h5, a.h6, a.h7, b.h0, b.h1, b.h2, b.h3, b.h4, b.h5, b.h6, b.h7, c.h0, c.h1, c.h2, c.h3, c.h4, c.h5, c.h6, c.h7, d.h0, d.h1, d.h2, d.h3, d.h4, d.h5, d.h6, d.h7⟩

theorem four8_eq (m0 m1 m2 m3 a n : UInt64) {f : UInt64 → ChainingValue} (e : ∀ x : UInt64, six8 m0 m1 m2 m3 (a + (x <<< 32)) = f x) :
    four8 m0 m1 m2 m3 a n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = D32.of (f n) (f (n + 1)) (f (n + 2)) (f (n + 3)) := by
  iterate 4
    rw [four8, dif_pos (by decide)]
    simp only [e]
  rw [four8, dif_neg (by decide)]
  simp [only, D32.of]

/-- Lane r's terms of limb l over n words from block b and place 16 i on. -/
def terms (tn : Array ℕ) (K : Key) (e : Array F) (pos l r b i n : ℕ) : ℕ := ∑ j ∈ range n, lane r (fun j => ent tn (K.at pos (16 * b + j)) * lim e[16 * i + j]! l) j

theorem terms_step (K : Key) (e : Array F) (pos l r b i n : ℕ) :
    terms tn K e pos l r b i (16 + n) = terms tn K e pos l r b i 16 + terms tn K e pos l r (b + 1) (i + 1) n := by
  unfold terms
  rw [sum_range_add]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  unfold lane
  dsimp only
  rw [show 16 * b + (16 + j) = 16 * (b + 1) + j by omega, show 16 * i + (16 + j) = 16 * (i + 1) + j by omega, show (16 + j) % 4 = j % 4 by omega]

theorem macN_t (ht : tbOf tn = some t) (K : Key) (e : Array F) (pos l r : ℕ) (hl : l < 5) (hr : r < 4) (b i : ℕ) (s : Sm) (o : Ix) (d : ChainingValue) (hd : d = K.dg pos b) :
    (macN s t (ix8 o d.h0 d.h1 d.h2 d.h3 d.h4 d.h5 d.h6 d.h7) (blOf (blkOf e (16 * i)))).ac.tot l r = s.ac.tot l r + .ofNat (terms tn K e pos l r b i 16) := by
  rw [macN, mac2_ac, ix8_ws, mac_ws ht _ _ (fun _ => pick_lt _ _) _ _ _ _ hl hr, terms]
  refine congrArg (_ + ·) (congrArg _ (sum_congr rfl fun j hj => ?_))
  have := mem_range.1 hj
  unfold lane
  dsimp only
  rw [at_dg, hd, show (16 * b + j) / 16 = b by omega, show (16 * b + j) % 16 = j by omega]

theorem goH_t (ht : tbOf tn = some t) (K : Key) (e : Array F) (pos l r : ℕ) (hl : l < 5) (hr : r < 4) (k : ℕ) : ∀ (i b : ℕ) (o : Ix) (s : Sm),
    (goH t K.m0 K.m1 K.m2 K.m3 (lo pos.toUInt64) ((List.range' i (4 * k)).map fun i => blOf (blkOf e (16 * i))) b.toUInt64 o s).s.ac.tot l r =
      s.ac.tot l r + .ofNat (terms tn K e pos l r b i (64 * k)) := by
  induction k with
  | zero => intro i b o s; simp [goH, terms]
  | succ k ih =>
    intro i b o s
    have u : ∀ c : ℕ, b.toUInt64 + c.toUInt64 = (b + c).toUInt64 := fun c => by simp
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
    simp only [List.range'_succ, List.map_cons, goH]
    obtain ⟨f, hf⟩ : ∃ f : UInt64 → ChainingValue, ∀ x : UInt64, six8 K.m0 K.m1 K.m2 K.m3 (lo pos.toUInt64 + (x <<< 32)) = f x := ⟨_, fun _ => rfl⟩
    have k0 : f b.toUInt64 = K.dg pos b := by rw [Key.dg, hf]
    have k1 : f (b.toUInt64 + 1) = K.dg pos (b + 1) := by rw [Key.dg, hf, ← u]; rfl
    have k2 : f (b.toUInt64 + 2) = K.dg pos (b + 2) := by rw [Key.dg, hf, ← u]; rfl
    have k3 : f (b.toUInt64 + 3) = K.dg pos (b + 3) := by rw [Key.dg, hf, ← u]; rfl
    rw [four8_eq _ _ _ _ _ _ hf, show b.toUInt64 + 4 = (b + 4).toUInt64 from u 4, ih]
    simp only [D32.of]
    rw [macN_t ht K e pos l r hl hr (b + 3) _ _ _ _ k3, macN_t ht K e pos l r hl hr (b + 2) _ _ _ _ k2,
      macN_t ht K e pos l r hl hr (b + 1) _ _ _ _ k1, macN_t ht K e pos l r hl hr b _ _ _ _ k0,
      show 64 * (k + 1) = 16 + (16 + (16 + (16 + 64 * k))) by omega, terms_step, terms_step, terms_step, terms_step]
    simp only [UInt64.ofNat_add, UInt64.add_assoc, Nat.add_assoc, Nat.reduceAdd]

theorem goH_val (ht : tbOf tn = some t) (K : Key) (e : Array F) (pos k : ℕ) (hk : k ≤ 8) (b : ℕ) (o : Ix) (z : UInt64) :
    (goH t K.m0 K.m1 K.m2 K.m3 (lo pos.toUInt64) ((List.range' 0 (4 * k)).map fun i => blOf (blkOf e (16 * i))) b.toUInt64 o (sm0 z)).s.val =
      ∑ j ∈ range (64 * k), e[j]! * (ent tn (K.at pos (16 * b + j)) : ℕ) := by
  have g : ∀ l < 5, ∀ r < 4, ((goH t K.m0 K.m1 K.m2 K.m3 (lo pos.toUInt64) ((List.range' 0 (4 * k)).map fun i => blOf (blkOf e (16 * i))) b.toUInt64 o (sm0 z)).s.ac.tot l r).toNat =
      ∑ j ∈ range (64 * k), lane r (fun j => ent tn (K.at pos (16 * b + j)) * lim e[j]! l) j := fun l hl r hr => by
    rw [goH_t ht K e pos l r hl hr, show (sm0 z).ac.tot l r = 0 by interval_cases l <;> interval_cases r <;> rfl, UInt64.zero_add, UInt64.toNat_ofNat', terms]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [show 64 * k = 4 * (16 * k) by omega]
    refine Nat.mod_eq_of_lt (lt_of_le_of_lt (lane_le r ((2 ^ 25 - 1) * 2 ^ 32) _ (fun j =>
      Nat.mul_le_mul (Nat.le_sub_one_of_lt ((tb_some ht).2 _)) (Nat.mod_lt _ (by decide)).le) _) ?_)
    omega
  generalize (goH ..).s = s' at g
  rw [show s'.val = s'.ac.val by simp only [Sm.val, Ac.val, Sm.ac]]
  generalize s'.ac = s at g
  have h : ∀ l < 5, (s.tot l 0).toNat + (s.tot l 1).toNat + (s.tot l 2).toNat + (s.tot l 3).toNat =
      ∑ j ∈ range (64 * k), ent tn (K.at pos (16 * b + j)) * lim e[j]! l := fun l hl => by
    rw [g l hl 0 (by decide), g l hl 1 (by decide), g l hl 2 (by decide), g l hl 3 (by decide), lane_sum]
  have v : s.val = ((∑ l ∈ range 5, 2 ^ (32 * l) * ((s.tot l 0).toNat + (s.tot l 1).toNat + (s.tot l 2).toNat + (s.tot l 3).toNat) : ℕ) : F) := by
    rw [Ac.val, Acc.fin_eq, P0, P1, P2, P3, P4, P5, two_val _ 4, two_val _ 3, two_val _ 2, two_val _ 1, two_val _ 0, Acc.val_zero, zero_add]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.zero_add, Nat.cast_add, Ac.tot]
  rw [v, sum_congr rfl fun l hl => by rw [h l (mem_range.1 hl), mul_sum], sum_comm, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← F.cast_val e[j]!, ← lims, ← Nat.cast_mul, sum_mul]
  exact congrArg _ (sum_congr rfl fun l _ => by ring)

theorem at_hw (S pos v : ℕ) : ((keyOf S).at pos v).toNat = Md.hw S pos v := at_n S pos v

theorem slot_at (S pos v : ℕ) : (slotU ((keyOf S).at pos v)).toNat = Md.noiseSlot (Md.hw S pos v) := by rw [slotU_n _ (at_lt32 ..), at_hw]

end Quick.Nz
