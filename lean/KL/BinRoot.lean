-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinRoot.lean: a root's weights summed under the next fold: runs of places, and the opening by the transposed transform. -/
import KL.BinFold
import KL.Sums
import KL.Bin
namespace KL.Late
open HashCore Finset

noncomputable def twice (A B : ℕ) (m m' : Array Ef) : Wt →ₗ[Ef] Wt := fold B (val m') ∘ₗ fold A (val m)
theorem folds_twice {A B} (hA : 0 < A) (hB : 0 < B) (m m') : Folds (A * B) (twice A B m m') := (folds hA _).comp (folds hB _)
/-- The folds of one place of w words. -/
def shares (A B w : ℕ) (m m' d : Array Ef) : Memo :=
  let G := memo A fun o => foldArr A m d w o #[]
  memo (A * B) fun o => let g := G.at (o % A); foldArr B m' g g.size (o / A) #[]
theorem shares_has {A B} (hA : 0 < A) (hB : 0 < B) (w m m' d) : Has (A * B) (twice A B m m') (clip w (val d)) (shares A B w m m' d) := by
  have hG : Has A (fold A (val m)) (clip w (val d)) (memo A fun o => foldArr A m d w o #[]) := has_memo fun o => by simp [foldArr_val hA]
  refine has_memo fun o => ?_
  rw [foldArr_val hB, clip_val, hG _ (Nat.mod_lt _ hA), ← (folds hA _).cut]
  simp [twice]
/-- Adds n copies in steps of w. -/
def stride (B n w o : ℕ) (x : @& Array Ef) (G : @& Memo) (out : Array Ef) : Array Ef := scatter B n (val x) (o + w * ·) G out
def run (B n w : ℕ) (x : Array Ef) (G : Memo) : Memo := memo B fun o => stride B n w o x G #[]
theorem run_has {B Φ D G} (h : Folds B Φ) (hG : Has B Φ D G) (n w x) : Has B Φ (laid n (val x) (w * ·) D) (run B n w x G) :=
  has_memo fun o => by simp [stride, scatter_val h hG, shift_laid]

/-- The product of σ i over the bits i of j below l. -/
noncomputable def ten (σ : Wt) (l j : ℕ) : Ef := ∏ i ∈ range l, if j.testBit i then σ i else 1
def sub (v : Ef) : ℕ → Ef
  | 0 => v
  | l + 1 => let s := sub v l; add (mul s s) s
theorem basis_eq (j v) : Bin.basis j v = ten (sub v) 32 j := by
  have (l : ℕ) : Bin.level v l = sub v l := by induction l <;> simp [Bin.level, sub, pow_two, *]
  simp [Bin.basis, ten, this]
theorem ten_split (σ a l u) {r} (h : r < 2 ^ a) : ten σ (a + l) (2 ^ a * u + r) = ten σ a r * ten (fun i => σ (a + i)) l u := by
  rw [ten, prod_range_add]
  congr 1 <;> refine prod_congr rfl fun i hi => ?_ <;> simp [Nat.testBit_two_pow_mul_add _ h, mem_range.1 hi]
theorem ten_zero (σ l) : ten σ l 0 = 1 := by simp [ten]
theorem ten_le (σ) {l L j} (h : j < 2 ^ l) (le : l ≤ L) : ten σ L j = ten σ l j := by
  simpa [le, ten_zero] using ten_split σ l (L - l) 0 h
theorem clip_ten (σ l) : clip (2 ^ (l + 1)) (ten σ (l + 1)) = clip (2 ^ l) (ten σ l) + σ l • shift (2 ^ l) (clip (2 ^ l) (ten σ l)) := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, shift_apply, clip_apply, pow_succ]
  split_ifs with a b c d <;> try omega
  · simp [ten_le σ b]
  · have := ten_split σ l 1 1 ‹j - 2 ^ l < _›
    rw [mul_one, Nat.add_sub_cancel' ‹_›] at this
    rw [this]; simp [ten, mul_comm]
  all_goals simp

abbrev Seen := List (Ef × Array Ef)
noncomputable def Seen.all (L : Seen) (a l : ℕ) : Wt := (L.map fun q => q.1 • clip (2 ^ l) (ten (fun i => val q.2 (a + i)) l)).sum
/-- One level of the transposed transform: those with one factor, or that plus 1, share the products. -/
@[specialize] def level (f : Seen → Array Ef) (i h : ℕ) : ℕ → Seen → Array Ef
  | n + 1, q :: L =>
    let c := val q.2 i; let c' := add c 1
    let other := L.filter (val ·.2 i ≠ c)
    let hi := f (other.filter (val ·.2 i = c'))
    let lo := addScaled (f (q :: L.filter (val ·.2 i = c))) 0 1 hi
    let hi := addScaled hi 0 c lo
    addScaled (addScaled lo h 1 hi) 0 1 (level f i h n (other.filter (val ·.2 i ≠ c')))
  | _, _ => #[]
def spread (a : ℕ) : ℕ → Seen → Array Ef
  | 0, L => L.foldl (fun out q => addAt out 0 q.1) #[]
  | l + 1, L => level (spread a l) (a + l) (2 ^ l) L.length L
theorem Seen.split (L : Seen) (a l) (p : Ef × Array Ef → Prop) [DecidablePred p] : L.all a l = Seen.all (L.filter (p ·)) a l + Seen.all (L.filter (¬ p ·)) a l := by
  induction L with
  | nil => simp [Seen.all]
  | cons q L ih => by_cases h : p q <;> simp_all [Seen.all] <;> abel
theorem Seen.up (L : Seen) (a l c) (h : ∀ q ∈ L, val q.2 (a + l) = c) : L.all a (l + 1) = L.all a l + c • shift (2 ^ l) (L.all a l) := by
  induction L with
  | nil => simp [Seen.all]
  | cons q L ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [Seen.all, List.map_cons, List.sum_cons] at this ⊢
    rw [this, clip_ten, h q (by simp)]
    simp only [map_add, map_smul]
    module
theorem level_val {f a l} (hf : ∀ L, val (f L) = Seen.all L a l) : ∀ n (L : Seen), L.length ≤ n → val (level f (a + l) (2 ^ l) n L) = L.all a (l + 1)
  | 0, [], _ | _ + 1, [], _ => by simp [level, Seen.all]
  | n + 1, q :: L, h => by
    simp only [level, addScaled_val, hf]
    rw [level_val hf n _ ((List.length_filter_le ..).trans ((List.length_filter_le ..).trans (by simpa using h))), Seen.split (q :: L) a _ (val ·.2 (a + l) = val q.2 (a + l)),
      List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp), Seen.up (q :: _) a l (val q.2 (a + l)) (by simp),
      Seen.split (L.filter _) a (l + 1) (val ·.2 (a + l) = add (val q.2 (a + l)) 1), Seen.up (List.filter (val ·.2 (a + l) = add (val q.2 (a + l)) 1) (L.filter _)) a l (val q.2 (a + l) + 1) (by simp +contextual)]
    simp only [map_add, map_smul, shift_zero, ne_eq]
    module
theorem spread_val (a) : ∀ l (L : Seen), val (spread a l L) = L.all a l
  | 0, L => by
    have this (out) : val (L.foldl (fun out q => addAt out 0 q.1) out) = val out + L.all a 0 := by
      induction L generalizing out with
      | nil => simp [Seen.all]
      | cons q L ih =>
        rw [List.foldl_cons, ih, addAt_val, add_assoc]
        congr 3; funext j; simp [unit, clip_apply, ten]
    simp [spread, this]
  | l + 1, L => level_val (spread_val a l) _ L le_rfl

/-- ten σ l, laid out. -/
def tens (σ : @& Array Ef) (a : ℕ) : ℕ → Array Ef
  | 0 => #[1]
  | l + 1 => let t := tens σ a l; addScaled t (2 ^ l) (val σ (a + l)) t
theorem tens_val (σ a) : ∀ l, val (tens σ a l) = clip (2 ^ l) (ten (fun i => val σ (a + i)) l)
  | 0 => by funext j; rcases j with _ | j <;> simp [tens, val, clip_apply, ten]
  | l + 1 => by rw [tens, addScaled_val, tens_val, clip_ten]
def subs (v : Ef) : Array Ef := (Nat.fold 32 (fun _ _ (s : Array Ef × Ef) => (s.1.push s.2, add (mul s.2 s.2) s.2)) (#[], v)).1
theorem subs_val (v) {i} (h : i < 32) : val (subs v) i = sub v i := by
  have this (n) : Nat.fold n (fun _ _ (s : Array Ef × Ef) => (s.1.push s.2, add (mul s.2 s.2) s.2)) (#[], v) = (.ofFn (n := n) (sub v ·), sub v n) := by
    induction n with
    | zero => simp [sub]
    | succ n ih => rw [Nat.fold_succ, ih, Array.ofFn_succ]; simp [sub]
  rw [subs, this]; simp [val, h]
def dot (a b : @& Array Ef) (n : ℕ) : Ef := total (fun i => mulIn (val a i) (val b i)) 0 n
@[simp] theorem dot_eq (a b n) : dot a b n = ∑ i ∈ range n, val a i * val b i := by simp [dot]

/-- An opening's weights on card k of 2 ^ g: its coins and points. -/
noncomputable def opening (L : List (Ef × Ef)) (g k : ℕ) : Wt := (L.map fun q => q.1 • fun i => Bin.basis (2 ^ g * i + k) q.2).sum
def ready (L : List (Ef × Ef)) (g f : ℕ) (m : Array Ef) : Seen := L.map fun q => let σ := subs q.2; (mul q.1 (dot m (tens σ g f) (2 ^ f)), σ)
def opened (L : Seen) (g f l k : ℕ) : Array Ef := spread (g + f) l (L.map fun q => (mul q.1 (val (tens q.2 0 g) k), q.2))
theorem opened_val (L m) {g f l k} (hk : k < 2 ^ g) (h : g + f + l ≤ 32) : val (opened (ready L g f m) g f l k) = clip (2 ^ l) (fold (2 ^ f) (val m) (opening L g k)) := by
  rw [opened, spread_val, opening, ready, Seen.all, map_list_sum, map_list_sum]
  simp only [List.map_map]
  refine congrArg _ (List.map_congr_left fun q _ => ?_)
  funext u
  simp only [Function.comp, map_smul, Pi.smul_apply, clip_apply, fold_apply, tens_val, hk, if_true, mul_eq, dot_eq, smul_eq_mul]
  split_ifs with hu
  · rw [mul_assoc, mul_assoc, sum_mul]
    refine congrArg _ (sum_congr rfl fun r hr => ?_)
    have hr := mem_range.1 hr
    have e (a n j) (le : a + n ≤ 32) : ten (fun i => val (subs q.2) (a + i)) n j = ten (fun i => sub q.2 (a + i)) n j :=
      prod_congr rfl fun i hi => by beta_reduce; rw [subs_val _ (by have := mem_range.1 hi; omega)]
    rw [if_pos hr, basis_eq, e _ _ _ (by omega), e _ _ _ (by omega), e _ _ _ h, show 32 = g + (f + (32 - g - f)) by omega, ten_split _ _ _ _ hk, ten_split _ _ _ _ hr, ten_le _ hu (L := 32 - g - f) (by omega)]
    simp only [zero_add, add_assoc]; ring_nf
  · simp

/-- The product of the first or second of each pair by the bits of i. -/
def byBits : List (Ef × Ef) → ℕ → Ef | [], _ => 1 | q :: l, i => mul (if i % 2 = 1 then q.2 else q.1) (byBits l (i / 2))
/-- Its sum under n, and its value at n. -/
def cut : List (Ef × Ef) → ℕ → Ef × Ef
  | [], n => (if n % 2 = 1 then 1 else 0, 1)
  | q :: l, n => let a := cut l (n / 2); let s := mul (add q.1 q.2) a.1; let p := mul q.1 a.2; if n % 2 = 1 then (add s p, mul q.2 a.2) else (s, p)
theorem cut_eq : ∀ l n, cut l n = (∑ i ∈ range n, byBits l i, byBits l n)
  | [], n => by simp only [cut, byBits, sum_const, card_range, nsmul_one, CharTwo.natCast_eq_ite, Nat.even_iff, ← Nat.mod_two_ne_zero, ite_not]
  | q :: l, n => by
    have even (m) : ∑ i ∈ range (m * 2), byBits (q :: l) i = (q.1 + q.2) * ∑ i ∈ range m, byBits l i := by
      rw [sum_range_mul, mul_sum]; exact sum_congr rfl fun i _ => by simp [sum_range_succ, byBits, show (2 * i + 1) / 2 = i by omega, add_mul]
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd' <;> simp [cut, cut_eq l, byBits, sum_range_succ, mul_comm 2 m, show (m * 2 + 1) / 2 = m by omega] <;> simpa [byBits] using (even m).symm
def paired (σ : @& Array Ef) : List Ef → ℕ → List (Ef × Ef) | [], _ => [] | k :: ks, g => (add 1 k, mul k (val σ g)) :: paired σ ks (g + 1)
theorem paired_val (σ) : ∀ ks g i, byBits (paired σ ks g) i = byBits (ks.map fun k => (1 - k, k)) i * ten (fun b => val σ (g + b)) ks.length i
  | [], _, _ => by simp [paired, byBits, ten]
  | k :: ks, g, i => by
    simp only [paired, byBits, List.map_cons, paired_val σ ks, ten, List.length_cons, prod_range_succ', Nat.testBit_succ, Nat.testBit_zero, mul_eq, add_eq, CharTwo.sub_eq_add, add_assoc, add_comm 1, decide_eq_true_eq]
    split <;> simp <;> ring
/-- An opening's weights on 2 ^ g cards of n places, under m and the coins. -/
def valued (L : List (Ef × Ef)) (g n : ℕ) (m : Array Ef) (ks : List Ef) : Ef := L.foldr (fun q s => let σ := subs q.2; add s (mul (mul q.1 (dot m (tens σ 0 g) (2 ^ g))) (cut (paired σ ks g) n).1)) 0
theorem valued_eq (L m ks) {g n} (hn : n ≤ 2 ^ List.length ks) (h : g + ks.length ≤ 32) : valued L g n m ks =
    (L.map fun q => q.1 * ∑ r ∈ range (2 ^ g), val m r * ∑ i ∈ range n, byBits (ks.map fun k => (1 - k, k)) i * Bin.basis (2 ^ g * i + r) q.2).sum := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [valued, List.foldr_cons, ← valued, ih, List.map_cons, List.sum_cons]
    simp only [add_eq, mul_eq, dot_eq, cut_eq, paired_val, tens_val, add_comm (List.sum _), mul_assoc, sum_mul]
    refine congrArg (_ * · + _) (sum_congr rfl fun r hr => congrArg _ ((mul_sum ..).trans (sum_congr rfl fun i hi => ?_)))
    have hr := mem_range.1 hr
    have e (a n j) (le : a + n ≤ 32) : ten (fun i => val (subs q.2) (a + i)) n j = ten (fun i => sub q.2 (a + i)) n j :=
      prod_congr rfl fun i hi => by beta_reduce; rw [subs_val _ (by have := mem_range.1 hi; omega)]
    rw [clip_apply, if_pos hr, basis_eq, e _ _ _ (by omega), e _ _ _ h, show 32 = g + (32 - g) by omega, ten_split _ _ _ _ hr, ten_le _ ((mem_range.1 hi).trans_le hn) (L := 32 - g) (by omega)]
    simp only [zero_add]; ring
end KL.Late
