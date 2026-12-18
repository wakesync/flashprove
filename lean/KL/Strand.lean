-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Strand.lean: the public random string by labels. A piece is hashed when it is asked. -/
import KL.Hash
namespace KL.Hash
open KL.File FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L push32 pushLE hIn rd32 short toDig L_length L_push32 L_pushLE L_hIn L_toByteArray)

def piece (name : ByteArray) (count i : ℕ) : ℕ :=
  if i < count then if name.size = 32 then (toDig (short (rd32 name 0) i.toUInt64 11 41)).toNat else number (L (blake false (hIn 11 (pushLE name 8 i)))) else 0
theorem piece_eq (rule name count i) : piece name count i = if i < count then number ((Compiler.hash (tagged 11 (L name ++ littleEndian 8 i))).evaluate (hashBy rule)) else 0 := by
  unfold piece; refine if_congr .rfl ?_ rfl; split <;> rename_i c
  · rw [← L_length] at c
    rw [Quick.Run.short8 _ _ _ 11 i rfl rfl, Quick.Run.rd32_eq, List.drop_zero, List.take_of_length_le c.le, Quick.Run.bytes_ofBytes _ c, off]
    · exact ((Quick.Run.ofLE_le ..).trans (Nat.mod_eq_of_lt (BitVec.isLt _))).symm
    · simp [ends, tagged, c, List.take_of_length_le]
  · rw [blake_eq, L_hIn, L_pushLE, off (by simp), off]; rfl
    rintro ⟨-, a, b⟩
    obtain ⟨bits, -, e⟩ := List.mem_map.1 b
    have := congrArg List.getLast? ((List.take_of_length_le (by simp only [List.length_drop]; omega)).symm.trans e.symm)
    rw [List.getLast?_drop, if_neg (by omega), tagged] at this
    split at this <;> simp at this
def fillP (h : @& HashCore.Dig4) : (n lo : ℕ) → ByteArray → ByteArray
  | 0, _, acc => acc
  | n + 1, lo, acc => fillP h n (lo + 1) (push32 acc (short h lo.toUInt64 11 41))
def fillFour (h : @& HashCore.Dig4) (n lo : ℕ) (acc : ByteArray) : ByteArray := fillP h (n % 4) (lo + 4 * (n / 4)) (Quick.Run.cells4 h.w0 h.w1 h.w2 h.w3 0 0 0 11 41 (n / 4) lo.toUInt64 acc)
theorem fillFour_eq (h n lo acc) : fillFour h n lo acc = fillP h n lo acc := by
  conv_rhs => rw [← Nat.div_add_mod n 4]
  unfold fillFour; generalize n / 4 = q, n % 4 = r
  induction q generalizing lo acc with
  | zero => simp [Quick.Run.cells4]
  | succ q ih =>
    have u (t : ℕ) : lo.toUInt64 + t.toUInt64 = (lo + t).toUInt64 := by simp
    rw [Quick.Run.cells4, Quick.Run.four_eq (f := fun x => short h x 11 41) _ _ _ _ _ _ _ _ _ _ fun x => by rw [Quick.Run.six_eq]; simp [short], Quick.Run.push128_eq,
      show lo.toUInt64 + 4 = _ from u 4, show lo.toUInt64 + 1 = _ from u 1, show lo.toUInt64 + 2 = _ from u 2, show lo.toUInt64 + 3 = _ from u 3,
      show lo + 4 * (q + 1) = lo + 4 + 4 * q by omega, ih, show 4 * (q + 1) + r = 4 * q + r + 1 + 1 + 1 + 1 by omega]; rfl
def bulkP (h : HashCore.Dig4) : (depth lo n : ℕ) → ByteArray → ByteArray
  | d + 1, lo, n, acc => if n < 4096 then fillFour h n lo acc else
    let m := n / (d + 2); let t := Task.spawn (prio := .max) fun _ => fillFour h m (lo + (n - m)) (.emptyWithCapacity (32 * m)); bulkP h d lo (n - m) acc ++ t.get
  | 0, lo, n, acc => fillFour h n lo acc
theorem L_fillP (h) : ∀ n lo acc, L (fillP h n lo acc) = L acc ++ (List.range' lo n).flatMap fun i => (toDig (short h i.toUInt64 11 41)).bytes
  | 0, _, _ => (List.append_nil _).symm
  | n + 1, _, _ => by rw [fillP, L_fillP h n, L_push32, List.range'_succ, List.flatMap_cons, List.append_assoc]
theorem L_bulkP (h) : ∀ d lo n acc, L (bulkP h d lo n acc) = L (fillP h n lo acc)
  | 0, _, _, _ => by rw [bulkP, fillFour_eq]
  | d + 1, lo, n, acc => by
    rw [bulkP]; split; · rw [fillFour_eq]
    simp only [Task.spawn, Quick.Run.L_append, L_bulkP h d, L_fillP, fillFour_eq]
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.div_le_self n (d + 2)), ← List.range'_append_1, List.flatMap_append, ← List.append_assoc]
    rfl
def strand (name : ByteArray) (count : ℕ) : Drawn where
  num := piece name count
  bytes lo n := if name.size = 32 ∧ lo + n ≤ count then bulkP (rd32 name 0) 15 lo n (.emptyWithCapacity (32 * n)) else ({ num := piece name count } : Drawn).bytes lo n
  ok lo n := by
    split <;> rename_i c
    · rw [L_bulkP, L_fillP]
      refine List.flatMap_congr fun i hi => ?_
      rw [piece, if_pos (by have := List.mem_range'_1.1 hi; omega), if_pos c.1, HashCore.Dig.bytes, littleEndian_eq]
    · exact L_toByteArray _
/-- The strings of label l. -/
def strands (labels : List (Bytes × ℕ)) (l : ℕ) : Drawn := let q := labels.getD l ([], 0); strand q.1.toByteArray q.2
theorem strands_eq (rule) (labels : List (Bytes × ℕ)) : (fun l => (strands labels l).num) =
    rawOf (labels.map (·.2)) ((drawString (labels.flatMap fun q => (List.range q.2).map fun i => q.1 ++ littleEndian 8 i)).evaluate (hashBy rule)) := by
  funext l i
  simp only [strands, strand, piece_eq rule, L_toByteArray, drawString, evaluate_mapM, rawOf]
  generalize hashBy rule = h
  induction labels generalizing l with
  | nil => simp
  | cons q all ih => cases l with
    | zero => by_cases g : i < q.2 <;> simp [g, List.getElem?_append_left]
    | succ l =>
      have := ih l
      simp only [List.getD_cons_succ, List.map_cons, List.take_succ_cons, List.sum_cons, List.flatMap_cons, List.map_append, this]
      refine if_congr .rfl ?_ rfl
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp [add_assoc]
end KL.Hash
