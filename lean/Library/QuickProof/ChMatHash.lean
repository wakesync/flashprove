-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- QuickProof/ChMatHash.lean: laws of Quick/ChMatHash. Its constants are those of blake2b-ref.c of the BLAKE2 reference source code package, Copyright 2012, Samuel Neves, used under CC0 1.0 Universal. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import Quick.ChMatHash
import QuickProof.WdPut
namespace Quick.Run
open HashCore
open _root_.Run.Blake2b (IV ROUND)

theorem six_eq (m0 m1 m2 m3 m4 m5 len : UInt64) : six m0 m1 m2 m3 m4 m5 len = out4 (compW iv m0 m1 m2 m3 m4 m5 0 0 0 0 0 0 0 0 0 0 len true) := by
  have a : iv = ⟨0x6a09e667f2bdc948, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩ := by decide
  have b : IV = ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩ := by decide
  have c : (0x1f83d9abfb41bd6b : UInt64) ^^^ mark true = 0xe07c265404be4294 := by decide
  simp only [six, out4, compW, compT, a, b, c, UInt64.xor_zero]

/-- Four digests side by side. -/
def D16.of (a b c d : Dig4) : D16 := ⟨a.w0, a.w1, a.w2, a.w3, b.w0, b.w1, b.w2, b.w3, c.w0, c.w1, c.w2, c.w3, d.w0, d.w1, d.w2, d.w3⟩

theorem four_eq (m0 m1 m2 m3 a s k c len n : UInt64) {f : UInt64 → Dig4}
    (e : ∀ x, six m0 m1 m2 m3 (a + (x <<< s)) (((x >>> 32) &&& k) + c) len = f x) :
    four m0 m1 m2 m3 a s k c len n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = D16.of (f n) (f (n + 1)) (f (n + 2)) (f (n + 3)) := by
  iterate 4
    rw [four, dif_pos (by decide)]
    simp only [e]
  rw [four, dif_neg (by decide)]
  simp [only, D16.of]

theorem uset_L {p : Bytes} {b : ByteArray} {n : Nat} (e : Upto b p (n + 1)) (o : USize) (x : UInt8) (h) (ho : o.toNat = p.length) :
    Upto (b.uset o x h) (p ++ [x]) n := by
  have := e.2
  refine ⟨?_, by simp; omega⟩
  obtain ⟨d⟩ := b
  have e' : d.toList = p ++ List.replicate (n + 1) 0 := e.1
  simp [L, ByteArray.uset, Array.uset, e', ho, List.replicate_succ]

theorem stU_L {p : Bytes} {b : ByteArray} {n : Nat} (e : Upto b p (n + 8)) (i k : USize) (w : UInt64) {m : Nat} (h hk)
    (ho : i.toNat + k.toNat = p.length) : Upto (stU b i k w (n := m) h hk).1 (p ++ le8 w []) n := by
  have := e.2
  have ho : (i + k).toNat = p.length := (uadd_n i k _ rfl (by omega)).trans ho
  have e8 : p ++ le8 w [] = p ++ [w.toUInt8] ++ [(w >>> 8).toUInt8] ++ [(w >>> 16).toUInt8] ++ [(w >>> 24).toUInt8] ++ [(w >>> 32).toUInt8] ++ [(w >>> 40).toUInt8] ++ [(w >>> 48).toUInt8] ++ [(w >>> 56).toUInt8] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [e8]
  exact uset_L (uset_L (uset_L (uset_L (uset_L (uset_L (uset_L (uset_L e (i + k) w.toUInt8 _ ho)
    (i + k + 1) _ _ (by rw [uadd_n _ 1 1 (by simp) (by omega), ho]; simp))
    (i + k + 2) _ _ (by rw [uadd_n _ 2 2 (by simp) (by omega), ho]; simp))
    (i + k + 3) _ _ (by rw [uadd_n _ 3 3 (by simp) (by omega), ho]; simp))
    (i + k + 4) _ _ (by rw [uadd_n _ 4 4 (by simp) (by omega), ho]; simp))
    (i + k + 5) _ _ (by rw [uadd_n _ 5 5 (by simp) (by omega), ho]; simp))
    (i + k + 6) _ _ (by rw [uadd_n _ 6 6 (by simp) (by omega), ho]; simp))
    (i + k + 7) _ _ (by rw [uadd_n _ 7 7 (by simp) (by omega), ho]; simp)

theorem push128_eq (b : ByteArray) (p q r s : Dig4) : push128 b (D16.of p q r s) = push32 (push32 (push32 (push32 b p) q) r) s := by
  unfold push128
  split
  · have hl := L_length b
    have hu : (b.usize &&& 0xFFFFFFFF).toNat = (L b).length := by
      rw [USize.toNat_and, usize_n b (by omega), hl, show (0xFFFFFFFF : USize).toNat = 2 ^ 32 - 1 by simp, Nat.and_two_pow_sub_one_eq_mod]; omega
    have z : Upto (pushZ b 128) (L b) 128 := ⟨L_pushZ b 128 (by omega), by omega⟩
    have sz : (pushZ b 128).size = b.size + 128 := by rw [← L_length, z.1]; simp [hl]
    have l8 : ∀ w, (le8 w []).length = 8 := fun _ => rfl
    simp only []
    rw [dif_pos (by omega)]
    apply L_inj
    refine (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (stU_L (z) _ 0 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 8 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 16 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 24 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 32 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 40 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 48 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 56 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 64 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 72 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 80 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 88 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 96 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 104 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 112 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])
      ) _ 120 _ _ _ (by simp only [List.length_append, l8, hu, USize.reduceToNat, Nat.add_zero])).1.trans ?_
    simp only [push32, L_push8, List.append_nil, List.replicate_zero, D16.of]
  · rfl

theorem cells4_eq (hf : Nat) (k : DrawKind) (h : Dig4) (tag : Nat) {a s j c len : UInt64}
    (e : ∀ n : Nat, six h.w0 h.w1 h.w2 h.w3 (a + (n.toUInt64 <<< s)) (((n.toUInt64 >>> 32) &&& j) + c) len = cellW hf k h tag n) (r : Nat) :
    ∀ (q n : Nat) (b : ByteArray), cellsGo hf k h tag r (n + 4 * q) (cells4 h.w0 h.w1 h.w2 h.w3 a s j c len q n.toUInt64 b) =
      cellsGo hf k h tag (4 * q + r) n b
  | 0, _, _ => by simp [cells4]
  | q + 1, n, b => by
    have u (t : Nat) : n.toUInt64 + t.toUInt64 = (n + t).toUInt64 := by simp
    rw [cells4, four_eq (f := fun x => six h.w0 h.w1 h.w2 h.w3 (a + (x <<< s)) (((x >>> 32) &&& j) + c) len) (e := fun _ => rfl), push128_eq,
      show n.toUInt64 + 4 = _ from u 4, show n.toUInt64 + 1 = _ from u 1, show n.toUInt64 + 2 = _ from u 2, show n.toUInt64 + 3 = _ from u 3,
      show n + 4 * (q + 1) = n + 4 + 4 * q by omega, cells4_eq hf k h tag e r q, show 4 * (q + 1) + r = 4 * q + r + 1 + 1 + 1 + 1 by omega]
    simp only [e, cellsGo, Nat.add_assoc]

theorem cellsGoQ_eq : @cellsGoQ = @cellsGo := by
  funext hf k h tag m n b
  unfold cellsGoQ
  split
  · rfl
  rename_i c
  simp only []
  conv => rhs; rw [← Nat.div_add_mod m 4]
  split
  · rename_i d
    exact cells4_eq hf k h tag (fun n => by rw [six_eq, cellW, if_neg c, if_pos d, show (0xffffffffffffffff : UInt64) = -1 from rfl, UInt64.and_neg_one]; rfl) ..
  rename_i d
  split
  · rename_i d'
    exact cells4_eq hf k h tag (fun n => by rw [six_eq, cellW, if_neg c, if_neg d, if_pos d']; simp [short]) ..
  · rename_i d'
    exact cells4_eq hf k h tag (fun n => by rw [six_eq, cellW, if_neg c, if_neg d, if_neg d']; simp [short]) ..

end Quick.Run
