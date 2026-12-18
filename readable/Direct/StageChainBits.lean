-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the verifier computes of the chain's bits. -/
import Direct.StageChainMath
import Direct.Twins.Wholes
import Direct.Logic
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL
variable [Setting]

def Bits (n : ℕ) (l : List ℕ) : Prop := l.length = n ∧ ∀ b ∈ l, b < 2
theorem fold_base (c : ℕ) : ∀ (l : List ℕ) s, (l.map (·, c)).foldl (fun high d => d.2 * high + d.1) s = c ^ l.length * s + digits.V (l.map (·, c))
  | [], s => by simp [digits.V]
  | i :: l, s => by rw [digits.V, List.map_cons, List.foldl_cons, List.foldl_cons, fold_base c l, fold_base c l, List.length_cons]; ring
theorem binary_append (a b : List ℕ) : binary.V (a ++ b) = 2 ^ b.length * binary.V a + binary.V b := by
  rw [binary.V, digits.V, List.map_append, List.foldl_append, fold_base]; rfl
theorem binary_cons (i l) : binary.V (i :: l) = 2 ^ l.length * i + binary.V l := by simpa [binary.V, digits.V] using binary_append [i] l
theorem Bits.lt : ∀ {n l}, Bits n l → binary.V l < 2 ^ n
  | _, [], ⟨rfl, _⟩ => Nat.one_pos
  | _, i :: l, ⟨rfl, h⟩ => by
    have := Bits.lt ⟨rfl, fun b m => h b (.tail _ m)⟩
    have := Nat.mul_le_mul_left (2 ^ l.length) (Nat.le_of_lt_succ (h i (.head _)))
    rw [binary_cons, List.length_cons, pow_succ]; omega
theorem Bits.cut {m n l} (h : Bits (m + n) l) : binary.V (l.take m) = binary.V l / 2 ^ n ∧ binary.V (l.drop m) = binary.V l % 2 ^ n := by
  have a : Bits n (l.drop m) := ⟨by simp [h.1], fun b c => h.2 b (List.mem_of_mem_drop c)⟩
  have := binary_append (l.take m) (l.drop m)
  rw [List.take_append_drop, a.1] at this
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt a.lt, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt a.lt]; simp
theorem Bits.append {m n a b} (h : Bits m a) (g : Bits n b) : Bits (m + n) (a ++ b) := ⟨by simp [h.1, g.1], List.forall_mem_append.2 ⟨h.2, g.2⟩⟩
theorem Bits.in : ∀ {n l}, Bits n l → In l (tops (bitsAxes n))
  | _, [], ⟨rfl, _⟩ => .nil
  | _, i :: l, ⟨rfl, h⟩ => .cons (Nat.le_of_lt_succ (h i (.head _))) (Bits.in (l := l) ⟨rfl, fun b m => h b (.tail _ m)⟩)
theorem win_top {a b} (ha : a < 2) (hb : b < 2) : ∀ {n k j}, k < 2 ^ n → j < 2 ^ n → win (n + 1) (2 ^ n * a + k) (2 ^ n * b + j) = 3 ^ n * (a + b) + win n k j
  | 0, k, j, _, _ => by simp [win]; omega
  | n + 1, k, j, hk, hj => by
    rw [pow_succ'] at hk hj
    rw [win, pow_succ', mul_assoc, mul_assoc, Nat.mul_add_div two_pos, Nat.mul_add_div two_pos, win_top ha hb (by omega) (by omega), win, Nat.mul_add_mod, Nat.mul_add_mod]; ring
theorem window_eq : ∀ {n k j}, Bits n k → Bits n j → window.V k j = win n (binary.V k) (binary.V j)
  | 0, [], [], _, _ => rfl
  | n + 1, a :: k, b :: j, h, g => by
    have h' : Bits n k := ⟨by simpa using h.1, fun b m => h.2 b (.tail _ m)⟩
    have g' : Bits n j := ⟨by simpa using g.1, fun b m => g.2 b (.tail _ m)⟩
    rw [binary_cons, binary_cons, h'.1, g'.1, win_top (h.2 a (.head _)) (g.2 b (.head _)) h'.lt g'.lt, ← window_eq h' g', window.V, digits.V,
      List.zipWith_cons_cons, List.map_cons, List.foldl_cons, fold_base]
    simp [h'.1, g'.1, window.V]
  | 0, _ :: _, _, h, _ | 0, _, _ :: _, _, h | _ + 1, [], _, h, _ | _ + 1, _, [], _, h => by simpa using h.1
theorem overAll_bits : ∀ (n) {f : Values} (g : ℕ → F), (∀ l, Bits n l → f l = g (binary.V l)) → overAll (bitsAxes n) f = ∑ j ∈ range (2 ^ n), g j
  | 0, _, _, h => by simpa using! h [] ⟨rfl, nofun⟩
  | n + 1, _, g, h => by
    rw [pow_succ, sum_strides]
    exact sum_congr rfl fun i m => overAll_bits n _ fun l a => by
      rw [h _ ⟨by simp [a.1], List.forall_mem_cons.2 ⟨mem_range.1 m, a.2⟩⟩, binary_cons, a.1]
theorem overAll_behind (b : List ℕ) : ∀ (a : List ℕ) (f : Values), overAll (a ++ b) f = overAll a fun l => overAll b fun l' => f (l ++ l')
  | [], _ => rfl
  | _ :: a, _ => sum_congr rfl fun _ _ => overAll_behind b a _

theorem weighBits_eq {B : LeafV} {onH : ArrV} {onJ : Values} (onSum : ℕ → ℕ → F) (J : ℕ → F) (hJ : ∀ l, Bits 6 l → onJ l = J (binary.V l))
    {s} (hs : B.shape.prod / 3 ^ 7 = s) : ∃ y : LeafV, weighBits.V B onH onJ onSum = pure y ∧ y [] = ∑ g ∈ range 16, ∑ k ∈ range 12, onSum g k *
      ∑ j ∈ range 64, J j * overAll onH.shape fun h => onH h * B [windowAt s g k (digits.V (h.zip onH.shape)) j] := by
  refine ⟨_, rfl, (clip_in _ .nil).trans ((overAll_behind ..).trans (overAll_bits 4 _ fun g hg => ?_))⟩
  rw [sum_strides _ 4 3]
  refine sum_congr rfl fun hi m => overAll_bits 2 _ fun lo hl => ?_
  have a := hl.lt; have b := mem_range.1 m
  dsimp only
  rw [List.take_left' hg.1, List.drop_left' hg.1, binary_cons, hl.1]
  refine congrArg _ ((clip_in _ (List.rel_append hg.in (.cons (Nat.le_of_lt_succ b) hl.in))).trans (overAll_bits 6 _ fun j hj => ?_))
  have := win_lt 6 (4 * binary.V g + binary.V lo) (binary.V j)
  rw [hJ j hj, List.eraseIdx_append_of_length_le hg.1.le, hg.1, Nat.sub_self, List.eraseIdx_cons_zero, window_eq (hg.append hl) hj, binary_append, hl.1,
    show (g ++ hi :: lo)[4]! = hi by simp [← hg.1], hs]
  refine congrArg _ ((clip_in _ (In.single (show 729 * hi + win 6 (4 * _ + _) _ ≤ 2186 by omega))).trans ?_)
  simp only [onFirst, onNone, windowAt]
  rw [show (4 * hi + binary.V lo) / 4 = hi by omega, show (4 * hi + binary.V lo) % 4 = binary.V lo by omega]

theorem eqAtV_split {n l} (r h) (lt : l < 2 ^ n) : eqAtV r (2 ^ n * h + l) = eqAtV (r.take n) l * eqAtV (r.drop n) h :=
  eqBy_split (CoinV.val · 0) r h lt
theorem eqArray_eq (r : List CoinV) {n} (h : n = 1 → r = []) : ∃ y : ArrV, eqArray.V r n = pure y ∧ y.shape = [n] ∧ ∀ i < n, y [i] = eqAtV r i := by
  unfold eqArray.V; split
  · next e => obtain rfl := h e; exact ⟨_, rfl, by rw [e], fun _ _ => rfl⟩
  · exact ⟨_, rfl, rfl, fun i a => clip_in _ (In.single (Nat.le_sub_one_of_lt a))⟩
/-- **The sums of v by block.** -/
theorem byBlock_eq (x : Chain.V) (onSums : ℕ → ℕ → F) (onLane : ArrV) {onCard : ArrV} (r : List CoinV) {c} (hc : onCard.shape = [c]) (dvd : c ∣ 64) :
    ∃ y : LeafV, Chain.byBlock.V x onSums onLane onCard r = pure y ∧ ∀ b < x.periods * 4, y [b] = ∑ card ∈ range c, ∑ i ∈ range (512 / c),
      ∑ lane ∈ range 32, onCard [card] * eqAtV r i * onLane [lane] * (x.sifting c).v onSums (512 * b + 512 / c * card + i) lane := by
  obtain ⟨n, hn, e1, e2, two⟩ : ∃ n, block / c / 4 = n ∧ 512 / c = 4 * n ∧ 128 = n * c ∧ 2 ≤ n := by
    have := Nat.le_of_dvd (by omega) dvd
    interval_cases c <;> first | omega | exact ⟨_, rfl, rfl, rfl, by decide⟩
  obtain ⟨low, a1, -, hlow⟩ := eqArray_eq (r.take 2) (n := 4) nofun
  obtain ⟨high, a2, -, hhigh⟩ := eqArray_eq (r.drop 2) (n := n) (by omega)
  have size : Arr.size.V onCard = c := by simp [Arr.size.V, hc]
  simp only [Chain.byBlock.V, size, hn, a1, a2]
  refine ⟨_, rfl, fun b hb => (clip_in _ (In.single (show b ≤ x.periods * 4 - 1 by omega))).trans ?_⟩
  simp only [onFirst, onNone, show Chain.period / block = 4 from rfl, show block / 4 = 128 from rfl, show Chain.period / 4 = 512 from rfl]
  let u (k j : ℕ) := ∑ card ∈ range c, ∑ i ∈ range n, onCard [card] * high [i] * x.B1 [512 * win 7 k j + 128 * (b % 4) + (n * card + i)]
  trans ∑ i ∈ range x.periods, ∑ q ∈ range 4, if b = 4 * i + q then ∑ k2 ∈ range 10, ∑ k ∈ range (2 ^ 7), onSums (k / 8) k2 *
    (∑ j ∈ range (2 ^ 7), low [j / 32] * onLane [j % 32] * u k j) * x.B2 [Sifting.at2 (k / 8) k2 (b / 4) (k % 8)] else 0
  · refine sum_congr rfl fun i _ => sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    split_ifs with h; swap
    · exact sum_eq_zero fun _ _ => (overAll_bits 7 0 fun _ _ => by simp).trans (by simp)
    refine sum_congr rfl fun k2 _ => overAll_bits 7 _ fun k hk => ?_
    rw [one_mul, (hk.cut (m := 4) (n := 3)).1, (hk.cut (m := 4) (n := 3)).2]
    refine congrArg₂ _ (congrArg _ ((clip_in _ (.cons (Nat.le_of_lt_succ hq) hk.in)).trans (overAll_bits 7 _ fun j hj => ?_))) (by simp [digits.V, Sifting.at2, show b / 4 = i by omega])
    have := win_lt 7 (binary.V k) (binary.V j)
    rw [(hj.cut (m := 2) (n := 5)).1, (hj.cut (m := 2) (n := 5)).2, List.tail_cons, window_eq hk hj]
    refine congrArg _ ((clip_in _ (In.pair (Nat.le_sub_one_of_lt this) (Nat.le_of_lt_succ hq))).trans ?_)
    simp only [onFirst, onNone, u, show b % 4 = q by omega]
    refine (sum_congr rfl fun h m => congrArg₂ (· * ·) (clip_in _ (In.single (Nat.le_of_lt_succ (mem_range.1 m)))) rfl).trans ?_
    simp only [onFirst, onNone, sum_mul]
    rw [← third_first]
    refine sum_congr rfl fun card m => sum_congr rfl fun i m' => ?_
    simp only [mul_assoc]
    exact sum_same (by have := Lot.pair_lt (mem_range.1 m) (mem_range.1 m'); rwa [mul_comm c, ← e2, mul_comm card] at this) _
  rw [sum_eq_single_of_mem (b / 4) (mem_range.2 (by omega)) fun i _ ne => sum_eq_zero fun q m => if_neg (by have := mem_range.1 m; omega),
    sum_eq_single_of_mem (b % 4) (mem_range.2 (by omega)) fun q _ ne => if_neg (by omega), if_pos (by omega), e1]
  trans ∑ k2 ∈ range 10, ∑ g ∈ range 16, ∑ k ∈ range 8, ∑ lo ∈ range 4, ∑ lane ∈ range 32, ∑ card ∈ range c, ∑ i ∈ range n,
    onCard [card] * eqAtV r (4 * i + lo) * onLane [lane] * (onSums g k2 * (x.B2 [Sifting.at2 g k2 ((512 * b + 4 * n * card + (4 * i + lo)) / 2048) k] *
      x.B1 [Sifting.at1 g k (512 * b + 4 * n * card + (4 * i + lo)) lane]))
  · refine sum_congr rfl fun k2 _ => (sum_strides _ 8 16).trans (sum_congr rfl fun g _ => sum_congr rfl fun k hk => ?_)
    rw [show range (2 ^ 7) = range (32 * 4) from rfl, sum_strides]
    simp only [u, mul_sum, sum_mul]
    refine sum_congr rfl fun lo h1 => sum_congr rfl fun lane h2 => sum_congr rfl fun card h3 => sum_congr rfl fun i h4 => ?_
    rw [mem_range] at hk h1 h2 h3 h4
    have := Lot.pair_lt h3 h4
    rw [mul_comm c, ← e2, mul_comm card] at this
    rw [mul_assoc 4, Sifting.at1]
    generalize n * card = m at *
    rw [show eqAtV r (4 * i + lo) = _ from eqAtV_split (n := 2) r i h1, show (8 * g + k) / 8 = g by omega, show (8 * g + k) % 8 = k by omega,
      show (32 * lo + lane) / 32 = lo by omega, show (32 * lo + lane) % 32 = lane by omega, hlow lo h1, hhigh i h4,
      show (512 * b + 4 * m + (4 * i + lo)) / 2048 = b / 4 by omega, show (512 * b + 4 * m + (4 * i + lo)) % 4 = lo by omega,
      show (512 * b + 4 * m + (4 * i + lo)) % 2048 / 4 = 128 * (b % 4) + (m + i) by omega, add_assoc]
    ring
  simp only [sum_strides _ 4 n, Sifting.v, Sifting.twoLevels, Chain.V.sifting, mul_sum]
  symm
  rw [sum_congr rfl fun _ _ => fifth_first _, sum_comm]
  refine sum_congr rfl fun _ _ => (fifth_first _).trans (sum_congr rfl fun _ _ => (fifth_first _).trans (sum_congr rfl fun _ _ => ?_))
  exact (third_first _).trans (sum_congr rfl fun _ _ => third_first _)
end Readable.Direct
