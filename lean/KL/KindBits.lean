-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KindBits.lean: words of a label's bytes, and the arrays of one dealing. -/
import KL.KindRun
import KL.WordGen
import KL.OverTop
namespace KL.Run
open Finset KL.Sorting KL.Dist HZ Cube Cube2 Quick.Run HashCore

/-- What the strings say from bit o on. -/
def readAt {X : Type} {N : ℕ} (a : Lay X N) (x : ℕ → ℕ) (o : ℕ) : X := a fun i => (x ((o + i) / 256)).testBit ((o + i) % 256)
section
variable {X Y : Type} {N N' : ℕ} (a : Lay X N) (b : Lay Y N') (x : ℕ → ℕ) (o : ℕ)
theorem read_pair : readAt (a.pair b) x o = (readAt a x o, readAt b x (o + N)) := by simp only [readAt, add_assoc]; rfl
theorem read_many (n) (j : Fin n) : readAt (.many n a) x o j = readAt a x (o + j * N) := by
  simp only [readAt, add_assoc, mul_comm (j : ℕ) N, add_comm (N * j)]; rfl
theorem read_zero : a.read x = readAt a x 0 := by simp only [readAt, zero_add]; rfl
end
theorem bytes_bit (x : ℕ → ℕ) : ∀ n lo j, j < 256 * n → (ofLE ((List.range' lo n).flatMap fun i => le 32 (x i))).testBit j = (x ((256 * lo + j) / 256)).testBit ((256 * lo + j) % 256)
  | n + 1, lo, j, h => by
    rw [List.range'_succ, List.flatMap_cons, ofLE_append, le_length, Quick.Run.ofLE_le, add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
    split
    · rw [Nat.testBit_mod_two_pow, decide_eq_true ‹_›, Bool.true_and]; congr 2 <;> omega
    · rw [bytes_bit x n _ _ (by omega), show 256 * (lo + 1) + (j - 8 * 32) = 256 * lo + j by omega]
theorem read_word (x lo n o) {w at' : ℕ} (hw : w ≤ 64) (h : 8 * o + w ≤ 256 * n) (e : at' = 256 * lo + 8 * o) : (readAt (.word w) x at').val = (rd8 (bytesOf x lo n) o).toNat % 2 ^ w := by
  refine Nat.eq_of_testBit_eq fun i => (Nat.testBit_ofBits ..).trans ?_
  rw [rd8_toNat, bytesOf, L_toByteArray, ofLE_drop, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  split
  · rw [decide_eq_true ‹_›, decide_eq_true (by omega), e, add_assoc, add_comm (8 * o)]; exact (bytes_bit x n lo _ (by omega)).symm
  · rw [decide_eq_false ‹_›]; rfl
theorem sort_val {n w : ℕ} (f : Fin n → Fin w) : (Tuple.sort fun i => (f i : ℕ)) = Tuple.sort f :=
  Tuple.eq_sort_iff.2 (by simpa only [Fin.val_inj] using! Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun i => (f i : ℕ)) = _))

variable {S : ℕ} {q : ℕ × ℕ}
theorem room (h : fair S q) : S / 2 ^ q.1 * (q.1 + 1) ≤ spots S q := by
  have := Nat.lt_div_mul_add (a := S / 2 ^ q.1 * (q.1 + 1) + q.2 - 1) h.2.2.2.1
  have := h.2.2.2.1
  unfold spots blocksOf; omega
def dl (h : fair S q) : Dl := ⟨S / 2 ^ q.1, q.1 - 1, blocksOf S q, q.2, by rw [Nat.sub_add_cancel (by have := h.1; omega)]; exact room h⟩
theorem dl_slots (h : fair S q) : S = (dl h).M * 2 ^ ((dl h).r + 1) := by
  simp only [dl]; rw [Nat.sub_add_cancel (by have := h.1; omega), Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2.2.1)]
theorem cubes_ok (b first) (hS : S ≤ 2 ^ 26) : Sorts (if first = true then 1 else Tuple.sort fun x : Fin S => key b x) b (if first = true then unsorted b S else sorted b S) := by
  split; exacts [unsorted_ok b hS, sorted_ok _ hS]
theorem deal_good (h : fair S q) (h0 : 0 < S) (hS : S ≤ 2 ^ 26) (x A first lo) : (deal x S A q first lo).1.Good S := by
  obtain ⟨-, b⟩ := cubes_ok (x lo (S / 4)) first hS
  obtain ⟨-, r⟩ : Sorts _ _ (sorted (x (lo + S / 4) (5 * (spots S q / 4))) (spots S q)) := sorted_ok _ h.2.2.2.2.2
  have e := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2.2.1)
  have := room h
  refine ⟨⟨h.1, h.2.1, e.symm, hS⟩, fun f => ?_, fun y hy => (congrArg (· / 2) (b ⟨y, hy⟩)).trans_lt (by omega)⟩
  · simp only [deal, spread_get]
    split
    · rw [r ⟨f, by omega⟩]
      exact (Nat.mod_le ..).trans_lt ((Nat.div_lt_iff_lt_mul h.2.2.2.1).2 (show _ < spots S q by omega))
    · exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_mul_pos_right (e ▸ h0)) (by omega)) this)

/-! ## Offsets -/

theorem flips_eq (place) {d : ℕ} : ∀ n o s : ℕ, o + n * d < 2 ^ 60 → flips place d.toUInt64 n o.toUInt64 s = s + ∑ i ∈ range n, nat place (o + i * d) % 2
  | 0, _, _, _ => rfl
  | n + 1, o, s, h => by
    rw [Nat.succ_mul] at h
    rw [flips, show o.toUInt64 + d.toUInt64 = (o + d).toUInt64 by simp, flips_eq place n _ _ (by omega), sum_range_succ', Word.odd_n, half_n _ (by rw [to64] <;> omega), to64 (by omega)]
    simp only [Nat.succ_mul, zero_mul, add_zero, add_assoc, add_comm d]; omega
theorem half_parts : ∀ k ≤ 11, ∀ q ≤ k, ∀ i < 64, ∀ j < 32, inHalf k (i * 32 + j) q = if q < 5 ∨ q = k then inHalf k j q else inHalf k (i * 32) q := by decide +kernel
theorem half_count : ∀ k ≤ 11, 5 ≤ k → ∀ q ≤ k, (∑ a ∈ range (2 ^ k), if inHalf k a q then 1 else 0 : ℤ) = 2 * 2 ^ (k - 2) := by decide +kernel
theorem grid_sum (f : ℕ → ℤ) (m) : ∀ q, ∑ i ∈ range (q * m), f i = ∑ j ∈ range q, ∑ i ∈ range m, f (j * m + i)
  | 0 => by simp
  | q + 1 => by rw [Nat.succ_mul, sum_range_add, grid_sum f m q, sum_range_succ]
theorem sumFrom_int (g : ℕ → ℤ) : ∀ n lo acc, sumFrom g n lo acc = acc + ∑ i ∈ range n, g (lo + i)
  | 0, _, _ => by simp [sumFrom]
  | n + 1, lo, acc => by rw [sumFrom, sumFrom_int g n, sum_range_succ']; simp only [add_assoc, add_comm 1, add_zero]; ring
attribute [local irreducible] nat in
theorem offsets_eq {D : Deal} (h : D.Good S) {place} (σ : Equiv.Perm (Fin S)) (hσ : ∀ y, D.sl (σ y) = 2 * y + nat place y % 2) {c : ℕ} (τ : Equiv.Perm (Fin (D.blocks * c))) {order}
    (ho : ∀ i, nat order i.1 / 2 = τ i) (hF : D.cubes * (D.k + 1) ≤ D.blocks * c) (hb : ∀ i, τ i < D.cubes * (D.k + 1) → (D.block.getD (τ i) 0).toNat = i / c) {t} (ht : t < 16 * D.blocks) :
    2 * (D.offsets place c order).getD t 0 = -∑ x ∈ range S, D.entry x t := by
  obtain ⟨h5, h10, hS, h26⟩ := h.sizes
  simp only [Deal.offsets]
  set zero := Sorting.spread _ 4 0 (D.cubes * (D.k + 1)) with hz
  have e0 {j q} (hj : j < D.cubes) (hq : q < D.k + 1) : zero.getD (j * (D.k + 1) + q) 0 =
      (∑ a ∈ range (2 ^ D.k), (if inHalf D.k a q then nat place (j * 2 ^ D.k + a) % 2 else 0 : ℕ) : ℤ) - 2 ^ (D.k - 2) := by
    have r : 2 ^ (D.k - 5) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have := Nat.mul_le_mul_right (2 ^ D.k) hj.le
    rw [hz, spread_get, if_pos (by nlinarith), Nat.mul_add_mod', Nat.mod_eq_of_lt hq, mul_comm j (D.k + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq, add_zero,
      show range (2 ^ D.k) = range (2 ^ (D.k - 5) * 32) by rw [show 32 = 2 ^ 5 from rfl, ← pow_add, Nat.sub_add_cancel h5], grid_sum,
      sum_congr rfl fun i hi => sum_congr rfl fun a ha => by rw [half_parts _ h10 q (by omega) i ((mem_range.1 hi).trans_le r) a (mem_range.1 ha)]]
    congr 1
    split <;> rw [sumFrom_int, zero_add]
    · rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      have := mem_range.1 ha
      rw [zero_add, spread_get, if_pos (show _ < _ * 96 by omega), show (j * 96 + a) / 96 = j by omega, show (j * 96 + a) % 96 = a by omega, if_pos this, show (32 : UInt64) = Nat.toUInt64 32 from rfl, flips_eq _ _ _ _ (by omega)]
      split <;> simp [add_assoc, add_comm a]
    · refine sum_congr rfl fun a ha => ?_
      have := mem_range.1 ha
      rw [zero_add, spread_get, if_pos (show _ < _ * 96 by omega), show (j * 96 + (32 + a)) / 96 = j by omega, show (j * 96 + (32 + a)) % 96 = 32 + a by omega, if_neg (show ¬ 32 + a < 32 by omega), if_pos (Nat.add_lt_add_left this 32),
        show (1 : UInt64) = Nat.toUInt64 1 from rfl, flips_eq _ _ _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left, mul_one, zero_add, add_assoc, Nat.cast_sum]
      split; exacts [rfl, sum_const_zero.symm]
  have e1 : ∑ x ∈ range S, D.entry x t = ∑ y ∈ range S, D.row (2 * y + nat place y % 2) t := by
    rw [sum_range, sum_range, ← Equiv.sum_comp σ]; simp only [Deal.entry, hσ]
  have e2 : ∑ y ∈ range S, D.row (2 * y + nat place y % 2) t = -2 * ∑ f ∈ range (D.cubes * (D.k + 1)), D.mix f t * zero.getD f 0 := by
    rw [hS, grid_sum, grid_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_congr rfl (g := fun a => ∑ q ∈ range (D.k + 1), D.mix (j * (D.k + 1) + q) t * ((if inHalf D.k a q then 1 else 0) - 2 * (if inHalf D.k a q then nat place (j * 2 ^ D.k + a) % 2 else 0 : ℕ))) fun a ha => ?_, sum_comm, mul_sum]
    · refine sum_congr rfl fun q hq => ?_
      have := mem_range.1 hq
      rw [e0 (mem_range.1 hj) this, ← mul_sum, sum_sub_distrib, half_count _ h10 h5 _ (by omega), ← mul_sum]; ring
    · rw [Deal.row, show ∀ a b : ℕ, (2 * a + b % 2) / 2 = a by omega, show ∀ a b : ℕ, (2 * a + b % 2) % 2 = b % 2 by omega, Nat.mul_add_mod', Nat.mod_eq_of_lt (mem_range.1 ha),
        mul_sum, show (j * 2 ^ D.k + a) / 2 ^ D.k = j by rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (mem_range.1 ha), add_zero]]
      exact sum_congr rfl fun q _ => by split <;> simp [mul_comm]
  have out (f) (hf : ¬ f < D.cubes * (D.k + 1)) : zero.getD f 0 = 0 := by rw [hz, spread_get, if_neg hf]
  rw [e1, e2, spread_get, if_pos ht, sumFrom_int, sum_subset (range_mono hF) fun f _ hf => by rw [out f (mt mem_range.2 hf), mul_zero], sum_range (n := D.blocks * c), ← Equiv.sum_comp τ,
    sum_congr rfl (g := fun i : Fin (D.blocks * c) => if i / c = t / 16 then (((D.letter.get! (16 * (nat order i / 2) + t % 16)).toNat : ℤ) - D.half) * zero.getD (nat order i / 2) 0 else 0) fun i _ => ?_,
    ← sum_range fun i => if i / c = t / 16 then (((D.letter.get! (16 * (nat order i / 2) + t % 16)).toNat : ℤ) - D.half) * zero.getD (nat order i / 2) 0 else 0, grid_sum,
    sum_eq_single_of_mem (t / 16) (mem_range.2 (by omega)) fun b _ hb => sum_eq_zero fun i hi => if_neg ?_, sum_congr rfl fun i hi => if_pos ?_]
  · ring
  iterate 2 have := mem_range.1 hi; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this]; omega
  rw [ho]
  by_cases g : τ i < D.cubes * (D.k + 1)
  · rw [← hb i g, Deal.mix, ite_mul, zero_mul]
  · simp [out _ g]

/-! ## The draw of a dealing -/

noncomputable def dealt {P : Dl} (h : S = P.M * 2 ^ (P.r + 1)) (first : Bool) (y : Str S P) : Dr (Fin S) (Fin (2 ^ 16)) P :=
  (((if first then 1 else Tuple.sort y.1).symm.trans (slotE h), (parse h y).1.2), (parse h y).2)
theorem deal_holds (m : Dist.Mat) (h : fair m.S q) (h0 : 0 < m.S) (hS : m.S ≤ 2 ^ 26) (hA : 0 < m.A ∧ m.A ≤ 256) (x first lo) :
    let D := deal (bytesOf x) m.S m.A q first lo; let z := dealt (dl_slots h) first (readAt (layS m.S (dl h)) x (256 * lo))
    D.1.Holds m (dl_slots h) z ∧ D.2.size = (dl h).B * 16 ∧ ∀ t : Fin ((dl h).B * 16), D.2.getD t 0 = m.off z (finProdFinEquiv.symm t) := by
  intro D z
  have s4 : m.S % 4 = 0 := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (show 2 ≤ q.1 by have := h.1; omega)).trans (Nat.dvd_of_mod_eq_zero h.2.2.1))
  have n4 : spots m.S q % 4 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h.2.2.2.2.1) _)
  have eN : (dl h).B * (dl h).c = spots m.S q := rfl
  have hN := h.2.2.2.2.2
  set y := readAt (layS m.S (dl h)) x (256 * lo) with hy
  have k1 (i : Fin m.S) : key (bytesOf x lo (m.S / 4)) i = y.1 i := by
    rw [hy, layS, read_pair]; dsimp only
    rw [read_many, read_word x lo (m.S / 4) (8 * i) le_rfl (by omega) (by omega), Nat.mod_eq_of_lt (UInt64.toNat_lt _)]; rfl
  set b := bytesOf x (lo + m.S / 4) (5 * (spots m.S q / 4))
  have k2 (i : Fin (spots m.S q)) : key b i = y.2.1 i := by
    rw [hy, layS, read_pair, read_pair]; dsimp only
    rw [read_many, read_word x (lo + m.S / 4) (5 * (spots m.S q / 4)) (8 * i) le_rfl (by omega) (by omega), Nat.mod_eq_of_lt (UInt64.toNat_lt _)]; rfl
  have k3 (i : Fin (spots m.S q)) (l : Fin 16) : (rd8 b (8 * spots m.S q + 32 * i + 2 * l) &&& 65535).toNat = y.2.2 i l := by
    rw [hy, layS, read_pair, read_pair]; dsimp only
    rw [read_many, read_many, read_word x (lo + m.S / 4) (5 * (spots m.S q / 4)) (8 * spots m.S q + 32 * i + 2 * l) (by omega) (by omega) (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 16
  obtain ⟨a, r⟩ := cubes_ok (bytesOf x lo (m.S / 4)) first hS
  obtain ⟨a', r'⟩ : Sorts _ _ (sorted b (spots m.S q)) := sorted_ok _ hN
  simp only [k1, k2, sort_val] at a r a' r'
  have blk (f : Fin (spots m.S q)) (hf : f < m.S / 2 ^ q.1 * (q.1 + 1)) : (D.1.block.getD f 0).toNat = (Tuple.sort y.2.1).symm f / q.2 := by
    have := Nat.div_le_self ((Tuple.sort y.2.1).symm f) q.2
    simp only [D, deal, spread_get, hf, if_true, Nat.toUInt32_eq, UInt32.toNat_ofNat']
    rw [r', show ∀ a b : ℕ, (2 * a + b % 2) / 2 = a by omega]; exact Nat.mod_eq_of_lt (this.trans_lt (by omega))
  have lt (f) : ((dl h).emb f : ℕ) < m.S / 2 ^ q.1 * (q.1 + 1) := (Fin.is_lt (finProdFinEquiv _)).trans_eq (by simp only [dl]; rw [Nat.sub_add_cancel (by have := h.1; omega)])
  have H : D.1.Holds m (dl_slots h) z := by
    refine ⟨⟨(Nat.sub_add_cancel (le_trans (by omega) h.1)).symm, rfl, rfl⟩, fun i => (r i).trans ?_, fun f => blk _ (lt f), fun f l => ?_⟩
    · simp only [z, dealt, parse, Equiv.trans_apply, Equiv.symm_apply_apply, Cube.bitOf]
      rcases Nat.mod_two_eq_zero_or_one (y.1 i) with g | g <;> rw [g] <;> rfl
    · have := lt f
      have := Nat.mod_lt (y.2.2 ((Tuple.sort y.2.1).symm ((dl h).emb f)) l) hA.1
      rw [get!_eq, List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
      simp only [D, deal]
      rw [spread_get, if_pos (by omega), show (16 * ((dl h).emb f : ℕ) + l) / 16 = (dl h).emb f by omega, show (16 * ((dl h).emb f : ℕ) + l) % 16 = l by omega, r' ((dl h).emb f),
        show ∀ a b : ℕ, (2 * a + b % 2) / 2 = a by omega, k3]
      exact Nat.mod_eq_of_lt (this.trans_le hA.2)
  refine ⟨H, (spread_size ..).trans (mul_comm ..), fun t => ?_⟩
  have := offsets_eq (deal_good h h0 hS (bytesOf x) m.A first lo) _ (fun i => (r _).trans (by rw [Equiv.symm_apply_apply, a i, Nat.mul_add_mod, Nat.mod_mod])) (c := q.2) (Tuple.sort y.2.1) (order := (sorted b (spots m.S q)).1) (fun i => by rw [a' i]; exact (by omega : ∀ a b : ℕ, (2 * a + b % 2) / 2 = a) _ _) (room h)
    (fun i hi => (blk _ hi).trans (congrArg (fun j : Fin _ => j.1 / q.2) (Equiv.symm_apply_apply ..))) (t := t) (t.2.trans_eq (mul_comm ..))
  rw [sum_range, sum_congr rfl fun i _ => entry_eq H i t, ← m.off_eq (show 0 < q.1 - 1 by have := h.1; omega)] at this
  exact Int.eq_of_mul_eq_mul_left two_ne_zero this
end KL.Run
