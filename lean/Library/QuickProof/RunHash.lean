-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
QuickProof/RunHash.lean: the laws of Quick/RunHash.
-/
import Quick.RunHash
namespace Quick.Run
open HashCore
open _root_.Run.Blake2b (ChainingValue MessageBlock State compress load64Plain firstState incrementCounter setLastblock
  byteOrZero message updateBlocks finalBlock)
set_option exponentiation.threshold 600
set_option maxRecDepth 20000

theorem L_length (a : ByteArray) : (L a).length = a.size := by
  cases a; simp [L, ByteArray.size]
theorem get!_eq (a : ByteArray) (i : Nat) : a.get! i = (L a).getD i 0 := by
  obtain ⟨⟨l⟩⟩ := a
  simp [ByteArray.get!, L, List.getElem!_eq_getElem?_getD]
  rfl
theorem drop_cons_getD (l : Bytes) (i : Nat) (h : i < l.length) : l.drop i = l.getD i 0 :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [h]
theorem L_toByteArray (l : Bytes) : L l.toByteArray = l := List.toList_data_toByteArray
theorem toByteArray_L (a : ByteArray) : (L a).toByteArray = a := by
  apply ByteArray.ext; rw [List.data_toByteArray]
theorem L_inj {a b : ByteArray} (h : L a = L b) : a = b := by
  rw [← toByteArray_L a, h, toByteArray_L]
theorem le_length (k n : Nat) : (le k n).length = k := by simp [le]
theorem le_ofLE (l : Bytes) : le l.length (ofLE l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := a.toNat_lt
    rw [List.length_cons, le_succ', ofLE_cons, Nat.shiftRight_eq_div_pow,
      show (a.toNat + 256 * ofLE l) / 2 ^ 8 = ofLE l by omega, ih]
    congr 1
    apply UInt8.toNat_inj.1
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
theorem pow8_succ (k : Nat) : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
theorem ofLE_lt (l : Bytes) : ofLE l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have := a.toNat_lt
    rw [List.length_cons, pow8_succ, ofLE_cons]; omega
theorem ofLE_le (k n : Nat) : ofLE (le k n) = n % 2 ^ (8 * k) := by
  induction k generalizing n with
  | zero => simp [le, ofLE, Nat.mod_one]
  | succ k ih =>
    rw [le_succ', ofLE_cons, ih, pow8_succ, Nat.mod_mul, Nat.shiftRight_eq_div_pow]
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
theorem ofLE_append (l r : Bytes) : ofLE (l ++ r) = ofLE l + 2 ^ (8 * l.length) * ofLE r := by
  induction l with
  | nil => simp [ofLE]
  | cons a l ih =>
    rw [List.cons_append, ofLE_cons, ofLE_cons, ih, List.length_cons, pow8_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
theorem ofLE_take (l : Bytes) (k : Nat) : ofLE (l.take k) = ofLE l % 2 ^ (8 * k) := by
  induction k generalizing l with
  | zero => simp [ofLE, Nat.mod_one]
  | succ k ih =>
    cases l with
    | nil => simp [ofLE]
    | cons a l =>
      have := a.toNat_lt
      rw [List.take_succ_cons, ofLE_cons, ofLE_cons, ih, pow8_succ, Nat.mod_mul,
        show (a.toNat + 256 * ofLE l) / 256 = ofLE l by omega, show (a.toNat + 256 * ofLE l) % 256 = a.toNat by omega]
theorem ofLE_drop (l : Bytes) (k : Nat) : ofLE (l.drop k) = ofLE l / 2 ^ (8 * k) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [ofLE]
    | cons a l =>
      have := a.toNat_lt
      rw [List.drop_succ_cons, ofLE_cons, ih, pow8_succ, ← Nat.div_div_eq_div_mul,
        show (a.toNat + 256 * ofLE l) / 256 = ofLE l by omega]
theorem bytes_ofBytes (l : Bytes) (h : l.length = 32) : (Dig.ofBytes l).bytes = l := by
  have := ofLE_lt l
  rw [h] at this
  rw [Dig.bytes, Dig.ofBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, ← h, le_ofLE]

theorem small_lt {b : ByteArray} (h : small b = true) : b.size < 2 ^ System.Platform.numBits := by
  have := b.usize.toNat_lt_two_pow_numBits
  simp only [small, beq_iff_eq] at h
  omega
theorem uget_eq (b : ByteArray) (u : USize) (h : u.toNat < b.size) (i : Nat) (e : u.toNat = i) : b.uget u h = b.get! i := by
  subst e
  obtain ⟨d⟩ := b
  simp only [ByteArray.uget, ByteArray.get!]
  exact (getElem!_pos d u.toNat h).symm
theorem uadd_eq {b : ByteArray} (hs : small b = true) {u : USize} {n : Nat} (k : USize) (h : u.toNat + n ≤ b.size) (hk : k.toNat ≤ n) :
    (u + k).toNat = u.toNat + k.toNat := by
  have := small_lt hs
  rw [USize.toNat_add, Nat.mod_eq_of_lt (by omega)]
theorem byteOrZero_eq (b : ByteArray) (i : Nat) : byteOrZero b i = (b.get! i).toUInt64 := by
  obtain ⟨d⟩ := b
  rw [_root_.Run.Blake2b.byteOrZero_mk, get!_eq]
  simp [L]
theorem load_eq (b : ByteArray) (i : Nat) : load64Plain b i =
    (b.get! i).toUInt64 ||| ((b.get! (i + 1)).toUInt64 <<< 8) ||| ((b.get! (i + 2)).toUInt64 <<< 16)
    ||| ((b.get! (i + 3)).toUInt64 <<< 24) ||| ((b.get! (i + 4)).toUInt64 <<< 32) ||| ((b.get! (i + 5)).toUInt64 <<< 40)
    ||| ((b.get! (i + 6)).toUInt64 <<< 48) ||| ((b.get! (i + 7)).toUInt64 <<< 56) := by
  simp only [load64Plain, byteOrZero_eq, UInt64.shiftLeft_zero, Nat.add_zero]
theorem rdU_eq (b : ByteArray) (hs : small b = true) (u : USize) (h : u.toNat + 8 ≤ b.size) (o : Nat) (e : u.toNat = o) :
    rdU b u h = load64Plain b o := by
  subst e
  unfold rdU
  rw [load_eq, uget_eq b u _ _ rfl,
    uget_eq b (u + 1) _ (u.toNat + 1) (by rw [uadd_eq hs _ h (by simp)]; simp),
    uget_eq b (u + 2) _ (u.toNat + 2) (by rw [uadd_eq hs _ h (by simp)]; simp),
    uget_eq b (u + 3) _ (u.toNat + 3) (by rw [uadd_eq hs _ h (by simp)]; simp),
    uget_eq b (u + 4) _ (u.toNat + 4) (by rw [uadd_eq hs _ h (by simp)]; simp),
    uget_eq b (u + 5) _ (u.toNat + 5) (by rw [uadd_eq hs _ h (by simp)]; simp),
    uget_eq b (u + 6) _ (u.toNat + 6) (by rw [uadd_eq hs _ h (by simp)]; simp),
    uget_eq b (u + 7) _ (u.toNat + 7) (by rw [uadd_eq hs _ h (by simp)]; simp)]
theorem toUSize_eq {b : ByteArray} (hs : small b = true) {o : Nat} (h : o ≤ b.size) : o.toUSize.toNat = o := by
  have := small_lt hs
  simp only [Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)
theorem rd8_eq (b : ByteArray) (o : Nat) : rd8 b o = load64Plain b o := by
  unfold rd8
  split
  · rename_i h
    exact rdU_eq b h.2 _ _ o (toUSize_eq h.2 (by omega))
  · rfl
theorem or_shift (a : UInt64) (x : UInt8) (k : UInt64) (K A : Nat) (hk : k.toNat = K) (hK : K ≤ 56) (ha : a.toNat = A) (h : A < 2 ^ K) :
    (a ||| (x.toUInt64 <<< k)).toNat = A + 2 ^ K * x.toNat := by
  have hx := x.toNat_lt
  have h1 : 2 ^ K * x.toNat < 2 ^ 64 :=
    calc 2 ^ K * x.toNat < 2 ^ 56 * 2 ^ 8 := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by omega) hK) hx (by omega)
      _ = 2 ^ 64 := by decide
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hk, ha, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (show K < 64 by omega),
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h1, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]
theorem ofLE_drop_step (l : Bytes) (i : Nat) : ofLE (l.drop i) = (l.getD i 0).toNat + 256 * ofLE (l.drop (i + 1)) := by
  by_cases h : i < l.length
  · rw [drop_cons_getD l i h, ofLE_cons]
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h), ofLE]
theorem rd_toNat (a : ByteArray) (o : Nat) : (load64Plain a o).toNat = ofLE ((L a).drop o) % 2 ^ 64 := by
  rw [ofLE_drop_step _ o, ofLE_drop_step _ (o + 1), ofLE_drop_step _ (o + 2), ofLE_drop_step _ (o + 3), ofLE_drop_step _ (o + 4),
    ofLE_drop_step _ (o + 5), ofLE_drop_step _ (o + 6), ofLE_drop_step _ (o + 7)]
  simp only [load_eq, get!_eq]
  generalize (L a).getD o 0 = x0, (L a).getD (o + 1) 0 = x1, (L a).getD (o + 2) 0 = x2, (L a).getD (o + 3) 0 = x3,
    (L a).getD (o + 4) 0 = x4, (L a).getD (o + 5) 0 = x5, (L a).getD (o + 6) 0 = x6, (L a).getD (o + 7) 0 = x7
  have h0 := x0.toNat_lt; have h1 := x1.toNat_lt; have h2 := x2.toNat_lt; have h3 := x3.toNat_lt
  have h4 := x4.toNat_lt; have h5 := x5.toNat_lt; have h6 := x6.toNat_lt; have h7 := x7.toNat_lt
  have e1 := or_shift x0.toUInt64 x1 8 8 _ rfl (by omega) x0.toNat_toUInt64 (by omega)
  have e2 := or_shift _ x2 16 16 _ rfl (by omega) e1 (by omega)
  have e3 := or_shift _ x3 24 24 _ rfl (by omega) e2 (by omega)
  have e4 := or_shift _ x4 32 32 _ rfl (by omega) e3 (by omega)
  have e5 := or_shift _ x5 40 40 _ rfl (by omega) e4 (by omega)
  have e6 := or_shift _ x6 48 48 _ rfl (by omega) e5 (by omega)
  have e7 := or_shift _ x7 56 56 _ rfl (by omega) e6 (by omega)
  rw [e7]; omega
theorem rd8_toNat (a : ByteArray) (o : Nat) : (rd8 a o).toNat = ofLE ((L a).drop o) % 2 ^ 64 := by
  rw [rd8_eq, rd_toNat]
theorem compT_eq (s : ChainingValue) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t0 t1 f0 : UInt64) :
    compT s m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t0 t1 f0 =
      (compress ⟨s, t0, t1, f0, 0⟩ ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩).h := by
  unfold compT compress
  with_reducible rfl
theorem compressT_eq (s : ChainingValue) (b : ByteArray) (off : Nat) (t0 t1 f0 : UInt64) :
    compressT s b off t0 t1 f0 = (compress ⟨s, t0, t1, f0, 0⟩ (Blake.blockPlain b off)).h := by
  unfold compressT
  split
  · rename_i h
    have hu := toUSize_eq h.2 (o := off) (by omega)
    have hu' : off.toUSize.toNat + 128 ≤ b.size := by omega
    have e : ∀ (k : USize) (K : Nat) (hh), k.toNat = K → K ≤ 128 → rdU b (off.toUSize + k) hh = load64Plain b (off + K) := fun k K hh e hK =>
      rdU_eq b h.2 _ _ _ (by rw [uadd_eq h.2 _ hu' (by omega), hu, e])
    show compT s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t0 t1 f0 = _
    rw [e 0 0 _ (by simp) (by omega), e 8 8 _ (by simp) (by omega), e 16 16 _ (by simp) (by omega), e 24 24 _ (by simp) (by omega),
      e 32 32 _ (by simp) (by omega), e 40 40 _ (by simp) (by omega), e 48 48 _ (by simp) (by omega), e 56 56 _ (by simp) (by omega),
      e 64 64 _ (by simp) (by omega), e 72 72 _ (by simp) (by omega), e 80 80 _ (by simp) (by omega), e 88 88 _ (by simp) (by omega),
      e 96 96 _ (by simp) (by omega), e 104 104 _ (by simp) (by omega), e 112 112 _ (by simp) (by omega), e 120 120 _ (by simp) (by omega)]
    simp only [compT_eq, Blake.blockPlain, Nat.reduceMul]
  · rfl
theorem digOf_toNat (a b c d : UInt64) :
    (digOf a b c d).toNat = a.toNat + (b.toNat <<< 64) + (c.toNat <<< 128) + (d.toNat <<< 192) := by
  unfold digOf
  exact BitVec.toNat_ofNatLT _ _
theorem shifts_eq (a b c d : Nat) : a + (b <<< 64) + (c <<< 128) + (d <<< 192) = a + 2 ^ 64 * b + 2 ^ 128 * c + 2 ^ 192 * d := by
  simp only [Nat.shiftLeft_eq]; omega
theorem toDig_toNat (w : Dig4) : (toDig w).toNat = w.w0.toNat + 2 ^ 64 * w.w1.toNat + 2 ^ 128 * w.w2.toNat + 2 ^ 192 * w.w3.toNat := by
  rw [toDig, digOf_toNat, shifts_eq]
theorem toDig_w4 (d : Dig) : toDig d.w4 = d := by
  apply BitVec.eq_of_toNat_eq
  have := d.isLt
  rw [toDig_toNat]
  simp only [Dig.w4, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega
theorem w4_toDig (w : Dig4) : (toDig w).w4 = w := by
  obtain ⟨a, b, c, d⟩ := w
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  simp only [Dig.w4, toDig_toNat, Dig4.mk.injEq, ← UInt64.toNat_inj, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

theorem L_room (n : Nat) : L (room n) = [] := rfl
theorem L_push (b : ByteArray) (x : UInt8) : L (b.push x) = L b ++ [x] := by
  cases b; simp [L, ByteArray.push]
theorem L_append (a b : ByteArray) : L (a ++ b) = L a ++ L b := ByteArray.toList_data_append
theorem L_pushS (b a : ByteArray) (o n : Nat) : L (pushS b a o n) = L b ++ ((L a).drop o).take n := by
  obtain ⟨⟨b⟩⟩ := b
  obtain ⟨⟨a⟩⟩ := a
  simp [L, pushS, ByteArray.copySlice, ByteArray.size, List.extract_eq_take_drop]
theorem L_zeros128 : L zeros128 = List.replicate 128 0 := L_toByteArray _
theorem L_pushZ (b : ByteArray) (n : Nat) (h : n ≤ 128) : L (pushZ b n) = L b ++ List.replicate n 0 := by
  have e : pushZ b n = pushS b zeros128 0 n := by unfold pushZ pushS; with_reducible rfl
  rw [e, L_pushS, L_zeros128, List.drop_zero, List.take_replicate, Nat.min_eq_left h]
theorem L_push8 (b : ByteArray) (w : UInt64) : L (push8 b w) = L b ++ le8 w [] := by
  simp only [push8, L_push, le8, List.append_assoc, List.cons_append, List.nil_append]
theorem bytes_w4 (d : Dig) : d.bytes = le8 d.w4.w0 [] ++ (le8 d.w4.w1 [] ++ (le8 d.w4.w2 [] ++ le8 d.w4.w3 [])) := by
  rw [Dig.bytes, le_add8 24, le_add8 16, le_add8 8, le_add8 0]
  simp only [← Nat.shiftRight_add]
  rfl
theorem L_push32 (b : ByteArray) (d : Dig4) : L (push32 b d) = L b ++ (toDig d).bytes := by
  rw [bytes_w4, w4_toDig]
  simp only [push32, L_push8, List.append_assoc]
theorem L_pushLE (b : ByteArray) (w n : Nat) : L (pushLE b w n) = L b ++ le w n := by
  induction w generalizing b n with
  | zero => simp [pushLE, le]
  | succ w ih => rw [pushLE, ih, L_push, le_succ', List.append_assoc]; rfl
theorem L_pushL (b : ByteArray) (l : Bytes) : L (pushL b l) = L b ++ l := by
  induction l generalizing b with
  | nil => simp [pushL]
  | cons x l ih => rw [pushL, ih, L_push, List.append_assoc]; rfl
theorem L_hIn (u : Nat) (x : ByteArray) : L (hIn u x) = hInput u (L x) := by
  unfold hIn hInput
  rw [L_length]
  split
  · rw [L_push]
  · rw [L_push, L_push, List.append_assoc]; rfl

theorem ofLE_zeros (n : Nat) : ofLE (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, ofLE_cons, ih]; rfl
theorem compress_eta (s : ChainingValue) (t0 t1 f0 f1 : UInt64) (m : MessageBlock) :
    compress ⟨s, t0, t1, f0, f1⟩ m = ⟨(compress ⟨s, t0, t1, f0, f1⟩ m).h, t0, t1, f0, f1⟩ := by
  unfold compress
  with_reducible rfl
theorem blocksQ_eq (b : ByteArray) (rest : Nat) : ∀ (n i : Nat) (s : ChainingValue) (t0 t1 : UInt64),
    blocksQ b rest.toUInt64 n (128 * i) s t0 t1 =
      (finalBlock (updateBlocks (fun j => Blake.blockPlain b (128 * j)) n i ⟨s, t0, t1, 0, 0⟩) (Blake.blockPlain b (128 * (i + n))) rest).h
  | 0, i, s, t0, t1 => by
    simp only [blocksQ, updateBlocks, finalBlock, compressT_eq, Nat.add_zero]
    rfl
  | n + 1, i, s, t0, t1 => by
    simp only [blocksQ, updateBlocks, compressT_eq, incrementCounter]
    rw [show 128 * i + 128 = 128 * (i + 1) by omega, blocksQ_eq b rest n (i + 1), ← compress_eta,
      show i + 1 + n = i + (n + 1) by omega]
theorem block_pushZ (l : ByteArray) (k off : Nat) (h : k ≤ 128) : Blake.blockPlain (pushZ l k) off = Blake.blockPlain l off := by
  have e : ∀ o, load64Plain (pushZ l k) o = load64Plain l o := fun o => by
    apply UInt64.toNat_inj.1
    rw [rd_toNat, rd_toNat, ofLE_drop, ofLE_drop, L_pushZ _ _ h, ofLE_append, ofLE_zeros, Nat.mul_zero, Nat.add_zero]
  simp only [Blake.blockPlain, e]
theorem first_eq : firstState 0 64 = ⟨iv, 0, 0, 0, 0⟩ := rfl
theorem blake2bBQ_eq : @blake2bBQ = @blake2bB := by
  funext input
  unfold blake2bBQ blake2bW blake2bB
  generalize spreadArray input = l
  have e := blocksQ_eq (pushZ l (128 - (l.size - 128 * ((l.size - 1) / 128)))) (l.size - 128 * ((l.size - 1) / 128)) ((l.size - 1) / 128) 0 iv 0 0
  simp only [block_pushZ _ _ _ (Nat.sub_le _ _), Nat.mul_zero, Nat.zero_add] at e
  simp only [e, toDig, out4, message, first_eq, ← Blake.blockPlain_eq]
theorem hashW_eq (hf : Nat) (b : ByteArray) : toDig (hashW hf b) = hashOf hf (L b) := by
  unfold hashW hashOf
  split
  · rw [toDig_w4, blake2b_eq_B, toByteArray_L]
  · rw [blake2b_eq_B, toByteArray_L, ← blake2bBQ_eq]; rfl
theorem rd8_add (a : ByteArray) (o k : Nat) : (rd8 a (o + k)).toNat = ofLE ((L a).drop o) / 2 ^ (8 * k) % 2 ^ 64 := by
  rw [rd8_toNat, ← List.drop_drop, ofLE_drop]
theorem rd32_eq (a : ByteArray) (o : Nat) : toDig (rd32 a o) = Dig.ofBytes (((L a).drop o).take 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [toDig_toNat, Dig.ofBytes, BitVec.toNat_ofNat, ofLE_take]
  simp only [rd32, rd8_add]
  rw [rd8_toNat]
  omega

/-- Word i of a number. -/
def wd (N i : Nat) : UInt64 := (N / 2 ^ (64 * i)).toUInt64
theorem wd_toNat (N i : Nat) : (wd N i).toNat = N / 2 ^ (64 * i) % 2 ^ 64 := by
  simp only [wd, Nat.toUInt64_eq, UInt64.toNat_ofNat']
theorem rd_wd (a : ByteArray) (o i k : Nat) (hk : k = 8 * i) : load64Plain a (o + k) = wd (ofLE ((L a).drop o)) i := by
  apply UInt64.toNat_inj.1
  rw [← rd8_eq, rd8_add, wd_toNat, hk, ← Nat.mul_assoc]
theorem compress_wd (s : ChainingValue) (b : ByteArray) (off : Nat) (t : UInt64) (last : Bool) (N : Nat) (h : ofLE ((L b).drop off) = N) :
    (compress ⟨s, t, 0, mark last, 0⟩ (Blake.blockPlain b off)).h =
    compW s (wd N 0) (wd N 1) (wd N 2) (wd N 3) (wd N 4) (wd N 5) (wd N 6) (wd N 7)
      (wd N 8) (wd N 9) (wd N 10) (wd N 11) (wd N 12) (wd N 13) (wd N 14) (wd N 15) t last := by
  simp only [Blake.blockPlain, rd_wd b off _ _ rfl, h, compW, compT_eq]
theorem blake2b_short (l : Bytes) (n N : Nat) (t : UInt64) (hn : l.length = n) (h : n ≤ 128) (hN : ofLE l = N) (ht : n.toUInt64 = t)
    (stays : spreadBytes l = l) :
    blake2b l =
    toDig (out4 (compW iv (wd N 0) (wd N 1) (wd N 2) (wd N 3) (wd N 4) (wd N 5) (wd N 6) (wd N 7)
      (wd N 8) (wd N 9) (wd N 10) (wd N 11) (wd N 12) (wd N 13) (wd N 14) (wd N 15) t true)) := by
  subst ht
  have e : (n - 1) / 128 = 0 := by omega
  have e2 : ofLE ((L l.toByteArray).drop 0) = N := by rw [L_toByteArray, List.drop_zero, hN]
  have e3 : setLastblock (incrementCounter ⟨iv, 0, 0, 0, 0⟩ n.toUInt64) = ⟨iv, n.toUInt64, 0, mark true, 0⟩ := by
    simp [setLastblock, incrementCounter, mark]
  simp only [blake2b, stays, message, List.size_toByteArray, hn, e, updateBlocks, finalBlock, first_eq, Nat.mul_zero, Nat.sub_zero, e3,
    compress_wd _ _ _ _ _ _ e2, toDig, out4, digOf_eq]
theorem wd_zero (m : UInt64) (N : Nat) : wd (m.toNat + 2 ^ 64 * N) 0 = m := by
  apply UInt64.toNat_inj.1
  have := m.toNat_lt
  rw [wd_toNat]; omega
theorem wd_succ (m : UInt64) (N i : Nat) : wd (m.toNat + 2 ^ 64 * N) (i + 1) = wd N i := by
  have := m.toNat_lt
  rw [wd, wd, Nat.mul_add, Nat.add_comm (64 * i), Nat.pow_add, ← Nat.div_div_eq_div_mul,
    show (m.toNat + 2 ^ 64 * N) / 2 ^ (64 * 1) = N by omega]
theorem wd_nil (i : Nat) : wd 0 i = 0 := by rw [wd, Nat.zero_div]; rfl
theorem blake2b_words (l : Bytes) (n : Nat) (m0 m1 m2 m3 m4 m5 m6 m7 t : UInt64) (hn : l.length = n) (h : n ≤ 128) (ht : n.toUInt64 = t)
    (stays : spreadBytes l = l)
    (hN : ofLE l = m0.toNat + 2 ^ 64 * (m1.toNat + 2 ^ 64 * (m2.toNat + 2 ^ 64 * (m3.toNat + 2 ^ 64 * (m4.toNat + 2 ^ 64 *
      (m5.toNat + 2 ^ 64 * (m6.toNat + 2 ^ 64 * (m7.toNat + 2 ^ 64 * 0)))))))) :
    toDig (out4 (compW iv m0 m1 m2 m3 m4 m5 m6 m7 0 0 0 0 0 0 0 0 t true)) = blake2b l := by
  rw [blake2b_short l n _ t hn h hN ht stays]
  simp only [wd_zero, wd_succ, wd_nil]
theorem bytes_length (d : Dig) : d.bytes.length = 32 := le_length _ _
theorem ofLE_bytes_append (w : Dig4) (r : Bytes) : ofLE ((toDig w).bytes ++ r) =
    w.w0.toNat + 2 ^ 64 * (w.w1.toNat + 2 ^ 64 * (w.w2.toNat + 2 ^ 64 * (w.w3.toNat + 2 ^ 64 * ofLE r))) := by
  rw [ofLE_append, bytes_length, Dig.bytes, ofLE_le, Nat.mod_eq_of_lt (toDig w).isLt, toDig_toNat]
  omega
theorem nodeW_eq (hf : Nat) (l r : Dig4) : toDig (nodeW hf l r) = hashOf hf (nodeInput (toDig l) (toDig r)) := by
  unfold nodeW
  split
  · rw [hashW_eq, L_push32, L_push32, L_room, List.nil_append, nodeInput]
  · rename_i h
    rw [hashOf, if_neg h]
    refine blake2b_words _ 64 _ _ _ _ _ _ _ _ _ (by simp only [nodeInput, List.length_append, bytes_length]) (by omega) rfl
      (spreadBytes_even (by simp only [nodeInput, List.length_append, bytes_length])) ?_
    rw [nodeInput, ofLE_bytes_append, ← List.append_nil (toDig r).bytes, ofLE_bytes_append]
    rfl
theorem short_eq (h : Dig4) (m4 m5 t : UInt64) (u k : Nat) (x : Bytes) (hx : x.length = k) (hk : k ≤ 16) (hp : k % 2 = 0)
    (ht : (33 + k).toUInt64 = t) (hN : ofLE x + 2 ^ (8 * k) * u.toUInt8.toNat = m4.toNat + 2 ^ 64 * m5.toNat)
    (use : u.toUInt8 ≠ 64 := by decide) :
    toDig (short h m4 m5 t) = blake2b (hInput u ((toDig h).bytes ++ x)) := by
  have e : hInput u ((toDig h).bytes ++ x) = (toDig h).bytes ++ (x ++ [u.toUInt8]) := by
    rw [hInput, if_pos (by rw [List.length_append, bytes_length]; omega), List.append_assoc]
  rw [e]
  refine blake2b_words _ (33 + k) _ _ _ _ _ _ _ _ _ ?_ (by omega) ht (spreadBytes_last (by simp only [← List.append_assoc, List.getLast?_concat]) use) ?_
  · simp only [List.length_append, bytes_length, List.length_singleton]; omega
  · rw [ofLE_bytes_append, ofLE_append, hx, show ofLE [u.toUInt8] = u.toUInt8.toNat from rfl, hN]
    rfl
theorem short8 (h : Dig4) (m4 m5 : UInt64) (u n : Nat) (h4 : n.toUInt64 = m4) (h5 : u.toUInt8.toNat = m5.toNat)
    (use : u.toUInt8 ≠ 64 := by decide) :
    toDig (short h m4 m5 41) = blake2b (hInput u ((toDig h).bytes ++ le 8 n)) := by
  refine short_eq h m4 m5 41 u 8 _ (le_length _ _) (by omega) rfl rfl ?_ use
  rw [ofLE_le, h5, ← h4, Nat.toUInt64_eq, UInt64.toNat_ofNat']

end Quick.Run
