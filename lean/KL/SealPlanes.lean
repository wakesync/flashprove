-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealPlanes.lean: the planes of a check matrix as leaves that loops can read. -/
import KL.Klv
import KL.KindPlanes
namespace KL.Run
open Finset KL.Word KL.Sorting HashCore.F128
def slotsOf (a : @& ByteArray) (n : ℕ) : Array ℕ := spread (fun r => nat a r / 2) 4 0 n
def blocksIn (a : @& Array UInt32) (room run n : ℕ) : Array ℕ := spread (fun r => let b := (a.getD r 0).toNat; room * (b / run) + b % run) 4 0 n
def signsOf (a : @& ByteArray) (n : ℕ) (t : @& Array W) : Array W := spread (fun r => t.getD (nat a r % 2) 0) 4 0 n
def lettersOf (a : @& ByteArray) (n : ℕ) (t : @& Array W) : Array W := spread (fun r => t.getD (a.get! r).toNat 0) 4 0 n
/-- Constants that the tasks share. -/
def signs : Array W := #[1, 0 - 1]
def smalls : Array W := pushAll (fun u : ℕ => (((u : ℤ) - 256 : ℤ) : W)) 512 0 #[]
def letters (half : ℕ) : Array W := pushAll (fun u : ℕ => if half ≤ 256 then smalls.getD (u + 256 - half) 0 else (((u : ℤ) - half : ℤ) : W)) 256 0 #[]
def joined {α : Type} (f : ℕ → Array α) : ℕ → Array α | 0 => #[] | 1 => f 0 | n + 1 => joined f n ++ f n
variable [Big p128] (kinds : Kinds) {x : ℕ → Strings}
/-- **The leaf** Made.matrix kind shape B of this label, if it is a plane. -/
def Kinds.planeRep (D : Draws x) (label kind : ℕ) (shape : List ℕ) (B : ℕ) : Rep W := match kinds.find kind, kinds.find (kind % 2 ^ 24), shape with
  | none, some k, [n, m] => let a := D.stack label k; let z := held a.1 (k.draw (x label)); let code := kind / 2 ^ 24; let j := code / 8 % 4; let F := k.shape.firsts j; let s := k.shape.sides
    if 2 ^ 127 * (n + 1) ≤ B then
      if code % 8 = 1 ∧ n + 1 = s * k.slots ∧ m = 0 then .tab shape (joined (fun s => signsOf ((z s).deal j).slot k.slots signs) s)
      else if code % 8 = 2 ∧ n + 1 = s * k.slots then .pick n m (joined (fun s => slotsOf ((z s).deal j).slot k.slots) s)
      else if code % 8 = 3 ∧ n + 1 = s * F ∧ m = 15 then .tab shape (joined (fun s => let D := (z s).deal j; lettersOf D.letter (F * 16) (letters D.half)) s)
      else if code % 8 = 4 ∧ n + 1 = s * F then .pick n m (joined (fun s => let D := (z s).deal j; blocksIn D.block (code / 32) (D.blocks / 2) F) s)
      else if code % 8 = 5 then .tab shape (pushAll (fun i => if inHalf (k.shape.deal j).1 (i / (m + 1)) (i % (m + 1)) then 1 else 0) ((n + 1) * (m + 1)) 0 #[])
      else kinds.rep D label kind shape B
    else kinds.rep D label kind shape B
  | _, _, _ => kinds.rep D label kind shape B
def Kinds.planeDraws (x : ℕ → Strings) (made : List (ℕ × ℕ × Made)) : Draws x :=
  kinds.draws x (made.map fun q => match q.2.2 with | .matrix kind s B => (q.1, q.2.1, .matrix (if (kinds.find kind).isSome then kind else kind % 2 ^ 24) s B) | _ => q)
omit [Big p128] in
theorem joined_get {α : Type} {f : ℕ → Array α} {m} (size : ∀ s, (f s).size = m) (d) : ∀ n, (joined f n).size = n * m ∧ ∀ i < n * m, (joined f n).getD i d = (f (i / m)).getD (i % m) d
  | 0 => ⟨by simp [joined], by simp⟩
  | 1 => ⟨by simp [joined, size], fun i h => by rw [one_mul] at h; rw [joined, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]⟩
  | n + 2 => by
    obtain ⟨a, b⟩ := joined_get size d (n + 1)
    rw [joined]; swap; · omega
    refine ⟨by rw [Array.size_append, a, size]; ring, fun i h => ?_⟩
    by_cases lt : i < (n + 1) * m
    · rw [← b i lt]; simp [Array.getElem?_append_left, a, lt]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 lt)
      have : r < m := by rw [add_mul (n + 1) 1] at h; omega
      rw [mul_comm, (split_at this).1, (split_at this).2]
      simp [Array.getElem?_append_right, a, mul_comm]
omit [Big p128] in
theorem joined_at {α : Type} {f : ℕ → Array α} {m n i d} (low : i < n * m) (size : ∀ s, (f s).size = m) : (joined f n).getD i d = (f (i / m)).getD (i % m) d := (joined_get size d n).2 i low
omit [Big p128] in
theorem letters_get {half u} (lt : u < 256) : (letters half).getD u 0 = ((u : ℤ) - half : ℤ) := by
  rw [letters, pushAll_get _ lt]; split; swap; · rfl
  rw [smalls, pushAll_get _ (by omega)]; congr 1; omega
theorem Kinds.planeRep_val (D : Draws x) {label y} (hy : x label = bytesOf y) (kind shape B l) :
    Word.toZ ((kinds.planeRep D label kind shape B).val l) = (Made.matrix kind shape B).val (kinds.gen p128) y l := by
  have z0 : Word.toZ 0 = 0 := Nat.cast_zero
  have z1 : Word.toZ 1 = 1 := by simpa using toZ_int 1
  unfold Kinds.planeRep
  split; swap; · exact kinds.rep_val D hy ..
  rename_i k n m e e'
  dsimp only
  split; swap; · exact kinds.rep_val D hy ..
  rename_i big
  have high := Big.high (p := p128)
  have few (f : List ℕ → ZMod p128) (l) : sizes f (n + 1) l ≤ B := ((sum_le_card_nsmul _ _ (2 ^ 127) fun _ _ => (ZMod.natAbs_valMinAbs_le _).trans (by omega)).trans_eq (by simp [mul_comm])).trans big
  have is : (Made.matrix kind [n, m] B).val (kinds.gen p128) y l = if In l [n, m] then (k.plane (k.draw (x label)) (kind / 2 ^ 24) (l.headD 0) (l.getD 1 0) : ZMod p128) else 0 := by
    simp only [Made.val, Made.shape, List.headD_cons, few, if_true, clip, Kinds.gen, e, Kinds.plane, e', Option.elim, ← hy]
  simp only [(D.stack label k).2]
  split_ifs with a b c d f
  rotate_right; · exact kinds.rep_val D hy ..
  all_goals
    rw [is]
    by_cases g : In l [n, m]; swap; · simp only [Rep.val, inB_iff, g, if_false, z0]
    obtain ⟨i, hi, t, ht, rfl⟩ := g.two
    have fl : flat [n, m] [i, t] = (m + 1) * i + t := by simp [flat, volume, mul_comm]
    have lt := Nat.lt_succ_of_le ht
    simp only [Rep.val, inB_iff, g, if_true, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, fl, MatKind.plane]
  · obtain ⟨a, s, rfl⟩ := a; obtain rfl : t = 0 := by omega
    have low : i < k.shape.sides * k.slots := by omega
    rw [a, zero_add, one_mul, add_zero, joined_at low]; swap; · exact fun _ => spread_size ..
    rw [signsOf, spread_get, if_pos (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (i.zero_le.trans_lt low)))]
    rw [Deal.sl]; rcases Nat.mod_two_eq_zero_or_one (nat _ (i % k.slots)) with v | v <;> rw [v]
    exacts [by simpa [signs] using z1, by simpa [signs] using toZ_int (-1)]
  · have low : i < k.shape.sides * k.slots := by omega
    rw [b.1, joined_at low]; swap; · exact fun _ => spread_size ..
    rw [slotsOf, spread_get, if_pos (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (i.zero_le.trans_lt low))), Deal.sl]
    split; exacts [by simpa using z1, by simpa using z0]
  · obtain ⟨c, s, rfl⟩ := c
    generalize k.shape.firsts _ = F at *
    have low : i < k.shape.sides * F := by omega
    have pos := Nat.mod_lt i (Nat.pos_of_mul_pos_left (i.zero_le.trans_lt low))
    have u : 16 * i + t = F * 16 * (i / F) + (16 * (i % F) + t) := by have := Nat.div_add_mod i F; nlinarith
    have w : 16 * (i % F) + t < F * 16 := by omega
    rw [c, joined_at (m := F * 16) (by rw [← mul_assoc]; omega)]; swap; · exact fun _ => spread_size ..
    rw [u, (split_at w).1, (split_at w).2, lettersOf, spread_get, if_pos w, letters_get (UInt8.toNat_lt _)]
    exact toZ_int _
  · have low : i < k.shape.sides * k.shape.firsts (kind / 2 ^ 24 / 8 % 4) := by omega
    rw [d.1, joined_at low]; swap; · exact fun _ => spread_size ..
    rw [blocksIn, spread_get, if_pos (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (i.zero_le.trans_lt low)))]
    dsimp only; split; exacts [by simpa using z1, by simpa using z0]
  · rw [f, pushAll_get _ (below (Nat.lt_succ_of_le hi) lt), (split_at lt).1, (split_at lt).2]
    split; exacts [by simpa using z1, by simpa using z0]
end KL.Run
