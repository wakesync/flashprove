-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The mathematics of sets: trees of products, runs laid end to end, counts in bits, and the points' luck. -/
import KL.ExactSets
import Direct.Runs
noncomputable section
open scoped Classical ENNReal
namespace Readable.Direct
open KL Finset FlashProve FlashProve.Compiler
section
variable {R : Type} [CommRing R]

/-- The product over run i of 2 ^ d leaves. -/
def node (leaf : ℕ → R) (d i : ℕ) : R := ∏ k ∈ range (2 ^ d), leaf (2 ^ d * i + k)
@[simp] theorem node_zero (leaf : ℕ → R) (i) : node leaf 0 i = leaf i := by simp [node]
theorem node_succ (leaf : ℕ → R) (d i) : node leaf (d + 1) i = node leaf d (2 * i) * node leaf d (2 * i + 1) := by
  simp only [node, pow_succ, mul_two (2 ^ d), prod_range_add]
  congr 1 <;> refine prod_congr rfl fun k _ => congrArg leaf (by ring)
@[to_additive] theorem prod_lots {M : Type} [CommMonoid M] (f : ℕ → M) (m n : ℕ) :
    ∏ i ∈ range (m * n), f i = ∏ a ∈ range n, ∏ b ∈ range m, f (m * a + b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ]
theorem prod_node (leaf : ℕ → R) {d n} (h : 2 ^ d ∣ n) : ∏ i ∈ range (n / 2 ^ d), node leaf d i = ∏ i ∈ range n, leaf i := by
  obtain ⟨m, rfl⟩ := h; rw [Nat.mul_div_cancel_left _ (by positivity), prod_lots]; rfl
theorem node_whole (leaf : ℕ → R) (d) : node leaf d 0 = ∏ i ∈ range (2 ^ d), leaf i := by simp [node]
theorem node_neg (leaf : ℕ → R) {d} (h : 0 < d) : node (fun i => -leaf i) d 0 = ∏ i ∈ range (2 ^ d), leaf i := by
  rw [node_whole, prod_neg, card_range, Even.neg_one_pow (Nat.even_pow.2 ⟨even_two, h.ne'⟩), one_mul]

/-- Runs of these lengths end to end, and then ones. -/
def laid : List ℕ → (ℕ → ℕ → R) → ℕ → R
  | [], _, _ => 1
  | n :: l, f, i => if i < n then f 0 i else laid l (f <| · + 1) (i - n)
theorem sum_laid {M : Type} [AddCommMonoid M] (G : ℕ → R → M) {l : List ℕ} (f : ℕ → ℕ → R) {n} (h : l.sum ≤ n) :
    ∑ i ∈ range n, G i (laid l f i) = ∑ m ∈ range l.length, ∑ i ∈ range l[m]!, G ((l.take m).sum + i) (f m i) +
      ∑ i ∈ range (n - l.sum), G (l.sum + i) 1 := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]; clear h
  induction l generalizing G f with
  | nil => simp [laid]
  | cons n l ih =>
    rw [List.sum_cons, add_assoc, sum_range_add, List.length_cons, sum_range_succ', add_comm, add_right_comm]
    congr 1
    · simpa [laid, add_assoc] using ih (G <| n + ·) (f <| · + 1)
    · exact sum_congr rfl fun i h => by simp [laid, show i < n from mem_range.1 h]
theorem prod_laid {l : List ℕ} (f : ℕ → ℕ → R) {n} (h : l.sum ≤ n) :
    ∏ i ∈ range n, laid l f i = ∏ m ∈ range l.length, ∏ i ∈ range l[m]!, f m i := by
  simpa using congrArg Additive.toMul (sum_laid (fun _ x => Additive.ofMul x) f h)
theorem laid_flatten {α : Type} (l : List (List α)) (g : ℕ → ℕ → R) (f : α → R)
    (h : ∀ m (hm : m < l.length) i (hi : i < l[m].length), g m i = f l[m][i]) (v : ℕ) :
    laid (l.map List.length) g v = l.flatten[v]?.elim 1 f := by
  induction l generalizing v g with
  | nil => simp [laid]
  | cons x l ih =>
    rw [List.map_cons, laid, List.flatten_cons, List.getElem?_append]
    split
    · rw [h 0 (by simp) _ ‹_›, List.getElem?_eq_getElem ‹_›]; rfl
    · exact ih _ (fun m hm => h (m + 1) (by simpa)) _
theorem laid_apply {ι : Type} (l : List ℕ) (f : ℕ → ℕ → ι → R) (i j) : laid l f i j = laid l (f · · j) i := by
  induction l generalizing f i with
  | nil => rfl
  | cons n l ih => simp only [laid]; split; exacts [rfl, ih ..]
theorem flatten_get {α : Type} {l : List (List α)} {n} (h : ∀ r ∈ l, r.length = n) {v} (hv : v < l.length) {i} (hi : i < n) :
    l.flatten[v * n + i]? = l[v][i]? := by
  induction l generalizing v with
  | nil => simp at hv
  | cons r l ih =>
    have e := h r (.head _)
    rw [List.flatten_cons]
    rcases v with _ | v
    · simp [List.getElem?_append_left (e ▸ hi)]
    · rw [List.getElem?_append_right (by rw [e, Nat.succ_mul]; omega), e, Nat.succ_mul, Nat.add_right_comm, Nat.add_sub_cancel]
      exact ih (fun r m => h r (.tail _ m)) (by simpa using hv)
theorem scanl_get (l : List ℕ) {m} (h : m ≤ l.length) : (l.scanl (· + ·) 0)[m]! = (l.take m).sum := by
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_scanl, List.sum_eq_foldl]
theorem sum_map_get {α M : Type} [Inhabited α] [AddCommMonoid M] (l : List α) (f : α → M) : (l.map f).sum = ∑ m ∈ range l.length, f l[m]! := by
  rw [← Fin.sum_univ_fun_getElem, sum_range]; simp

/-- The number that bits spell. -/
def tally (w : ℕ) (b : ℕ → R) : ℕ := ∑ k ∈ range w, if b k = 1 then 2 ^ k else 0
theorem tally_lt (w) (b : ℕ → R) : tally w b < 2 ^ w := by
  induction w with
  | zero => simp [tally]
  | succ w ih => rw [tally, sum_range_succ, pow_succ]; unfold tally at ih; split <;> omega
theorem tally_bits [Nontrivial R] {w n} (h : n < 2 ^ w) : tally w (fun k => if n.testBit k then (1 : R) else 0) = n := by
  have this (w) : tally w (fun k => if n.testBit k then (1 : R) else 0) = n % 2 ^ w := by
    induction w with
    | zero => simp [tally, Nat.mod_one]
    | succ w ih =>
      rw [tally, sum_range_succ, Nat.mod_pow_succ]; unfold tally at ih; rw [ih, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ w) with h | h <;> simp [h]
  rw [this, Nat.mod_eq_of_lt h]
/-- R_k of the text, counted from the top: R_w = 1 and R_k = R_(k+1)^2 T_k. -/
def powers (w : ℕ) (T : ℕ → R) (k : ℕ) : R := ∏ i ∈ range (w - k), T (k + i) ^ 2 ^ i
theorem powers_top (w) (T : ℕ → R) : powers w T w = 1 := by simp [powers]
theorem powers_step {w k} (T : ℕ → R) (h : k < w) : powers w T k = powers w T (1 + k) ^ 2 * T k := by
  rw [powers, show w - k = w - (1 + k) + 1 by omega, prod_range_succ', powers, ← prod_pow]
  simp only [pow_succ 2, pow_mul, pow_zero, pow_one, add_zero]
  exact congrArg (· * _) (prod_congr rfl fun i _ => by rw [show k + (i + 1) = 1 + k + i by omega])
theorem eq_powers {w} {T S : ℕ → R} (top : S w = 1) (step : ∀ k < w, S k = S (1 + k) ^ 2 * T k) : S 0 = powers w T 0 := by
  have (n k) (h : k + n = w) : S k = powers w T k := by
    induction n generalizing k with
    | zero => rw [show k = w from h, top, powers_top]
    | succ n ih => rw [step k (by omega), powers_step T (by omega), ih _ (by omega)]
  exact this w 0 (by omega)
theorem powers_counts [Nontrivial R] {w n} {b : ℕ → ℕ → R} (D : ℕ → R) (bits : ∀ k < w, ∀ v < n, b k v = 0 ∨ b k v = 1) :
    powers w (fun k => ∏ v ∈ range n, (1 + (D v - 1) * b k v)) 0 = ∏ v ∈ range n, D v ^ tally w (b · v) := by
  simp only [powers, Nat.sub_zero, zero_add, ← prod_pow]
  rw [prod_comm]
  refine prod_congr rfl fun v hv => ?_
  rw [tally, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun k hk => by rcases bits k (mem_range.1 hk) v (mem_range.1 hv) with h | h <;> simp [h]
/-- The listed values, each as often as its count says. -/
def repeated {α : Type} (listed : List α) (count : ℕ → ℕ) : List α := listed.zipIdx.flatMap fun q => .replicate (count q.2) q.1
theorem repeated_subset {α : Type} (listed : List α) (count) : repeated listed count ⊆ listed := fun x m => by
  obtain ⟨q, a, b⟩ := List.mem_flatMap.1 m
  exact List.eq_of_mem_replicate b ▸ List.fst_mem_of_mem_zipIdx a
theorem repeated_length {α : Type} (listed : List α) {count : ℕ → ℕ} {n} (h : ∀ v, count v ≤ n) : (repeated listed count).length ≤ listed.length * n := by
  simpa [repeated] using List.sum_le_card_nsmul (listed.zipIdx.map fun q => count q.2) n (List.forall_mem_map.2 fun q _ => h _)
theorem prod_repeated {α : Type} (listed : List α) (count : ℕ → ℕ) (f : α → R) {n} (h : listed.length ≤ n) :
    ((repeated listed count).map f).prod = ∏ v ∈ range n, listed[v]?.elim 1 f ^ count v := by
  rw [← prod_subset (range_mono h) fun v _ m => by rw [List.getElem?_eq_none (by simpa using m)]; simp]
  clear h
  induction listed using List.reverseRecOn with
  | nil => simp [repeated]
  | append_singleton l x ih =>
    simp only [repeated] at ih
    simp only [repeated, List.zipIdx_append, List.flatMap_append, List.map_append, List.prod_append, ih, List.length_append, List.length_singleton, prod_range_succ]
    congr 1
    · exact prod_congr rfl fun v m => by rw [List.getElem?_append_left (mem_range.1 m)]
    · simp
/-- How often the value of that number occurs, if no earlier one equals it. -/
def occurs {α : Type} (listed bag : List α) (v : ℕ) : ℕ := (bag.map listed.idxOf).count v
theorem prod_occurs {α : Type} {listed bag : List α} (sub : bag ⊆ listed) (f : α → R) {n} (h : listed.length ≤ n) :
    (bag.map f).prod = ∏ v ∈ range n, listed[v]?.elim 1 f ^ occurs listed bag v := by
  induction bag with
  | nil => simp [occurs]
  | cons x bag ih =>
    have m := List.idxOf_lt_length_iff.2 (sub (.head _))
    simp only [occurs] at ih
    simp only [List.map_cons, List.prod_cons, ih fun y k => sub (.tail _ k), occurs, List.count_cons, pow_add, prod_mul_distrib, beq_iff_eq, pow_ite, pow_one, pow_zero]
    rw [prod_ite_eq_of_mem _ _ _ (mem_range.2 (m.trans_le h)), List.getElem?_eq_getElem m, List.getElem_idxOf, mul_comm]; rfl
theorem sum_byKey {α : Type} {all : List ℕ} (apart : all.Nodup) {l : List (ℕ × α)} (h : ∀ q ∈ l, q.1 ∈ all) (f : ℕ × α → R) :
    (all.map fun o => ((l.filter (·.1 = o)).map f).sum).sum = (l.map f).sum := by
  rw [← List.sum_toFinset _ apart]
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun x m => h x (.tail _ m),
      ← sum_ite_eq_of_mem all.toFinset q.1 (fun _ => f q) (List.mem_toFinset.2 (h q (.head _))), ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by by_cases e : q.1 = s <;> simp [e]
/-- Entries by set. -/
@[to_additive] theorem prod_bySet {M α : Type} [CommMonoid M] (bag : List (ℕ × α)) {n} (h : ∀ q ∈ bag, q.1 < n) (f : ℕ → α → M) :
    ((List.range n).map fun s => (((bag.filter (·.1 = s)).map (·.2)).map (f s)).prod).prod = (bag.map fun q => f q.1 q.2).prod := by
  show ∏ s ∈ range n, _ = _
  induction bag with
  | nil => simp
  | cons q bag ih =>
    rw [List.map_cons, List.prod_cons, ← ih fun x m => h x (.tail _ m), ← prod_ite_eq_of_mem (range n) q.1 (f · q.2) (mem_range.2 (h q (.head _))),
      ← prod_mul_distrib]
    exact prod_congr rfl fun s _ => by by_cases e : q.1 = s <;> simp [e]
end

/-! ## Luck -/
variable {p : ℕ} [Big p]
/-- **The points.** Set s has rows of w s limbs (0: numbers). If the products agree at both points, each entry is counted. -/
theorem sets_luck (w : List ℕ) (few : (w.map fun n => 2 * (n + 1)).sum ≤ 2 ^ 60) (bag countedList : List (ℕ × List (ZMod p)))
    (fit : ∀ q ∈ bag ++ countedList, q.1 < w.length ∧ q.2.length = max (w.getD q.1 0) 1) {d} (size : bag.length + countedList.length ≤ d) :
    Pr (w.map fun n => 2 * (n + 1)) (fun raw => (∀ j < 2, let gap (q : ℕ × List (ZMod p)) := rowGap (w.getD q.1 0) (coinsOf p raw q.1) j q.2
      (bag.map gap).prod = (countedList.map gap).prod) ∧ ¬ bag ⊆ countedList) ≤ up (errSets p d) := by
  let L (bag : List (ℕ × List (ZMod p))) (s : ℕ) := (bag.filter (·.1 = s)).map (·.2)
  have a q m := (fit q (List.mem_append_left _ m)).1; have b q m := (fit q (List.mem_append_right _ m)).1
  refine (Pr_mono fun raw h => ?_).trans ((rows_catch (List.range w.length) id (w.getD · 0) (by simpa using List.nodup_range) (fun s m => ?_) few
    (L bag) (L countedList) (fun s r m => ?_) (fun s => (L bag s).length + (L countedList s).length) fun _ _ => by omega).trans (up_mono ?_))
  · refine fun H => h.2 fun q m => ?_
    have := (H (fun j hj => by simpa only [L, id, prod_bySet _ a, prod_bySet _ b] using h.1 j hj) q.1 (List.mem_range.2 (a q m))).subset
      (List.mem_map_of_mem (List.mem_filter.2 ⟨m, by simp⟩))
    obtain ⟨x, m', e⟩ := List.mem_map.1 this
    obtain ⟨m', e'⟩ := List.mem_filter.1 m'
    exact (Prod.ext (of_decide_eq_true e') e : x = q) ▸ m'
  · have := List.mem_range.1 m; simp [this]
  · rw [← List.map_append, ← List.filter_append] at m
    obtain ⟨x, k, rfl⟩ := List.mem_map.1 m
    obtain ⟨m, e⟩ := List.mem_filter.1 k
    exact of_decide_eq_true e ▸ (fit x m).2
  · have c (l : List (ℕ × List (ZMod p))) (h : ∀ q ∈ l, q.1 < w.length) : ((List.range w.length).map fun s => (L l s).length).sum = l.length := by
      simpa [L, Function.comp_def] using sum_bySet l h fun _ _ => (1 : ℕ)
    rw [List.sum_map_add, c _ a, c _ b]; unfold errSets; gcongr
end Readable.Direct
