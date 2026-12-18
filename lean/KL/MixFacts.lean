-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixFacts.lean: what the rules of a square's and a sigmoid's cell say of its planes. -/
import KL.Bf16Near
namespace KL.Bf16
open Spec Lin Finset
variable {b c : ℕ → ℤ} {j i : ℕ}
theorem val_congr {f : Lin} (h : ∀ q ∈ f.ks, b q.1 = c q.1) : f.val b = f.val c := by rw [Lin.val, List.map_congr_left fun q m => by rw [h q m], Lin.val]
theorem never_congr {r : Never} (h : ∀ q ∈ r, ∀ x ∈ q.1.ks ++ q.2.ks, b x.1 = c x.1) : r.val b = r.val c := by
  rw [Never.val, List.map_congr_left fun q m => by rw [val_congr fun x k => h q m x (List.mem_append_left _ k), val_congr fun x k => h q m x (List.mem_append_right _ k)], Never.val]
theorem State.hot {first n} (h : State b first n j) : (hot first n).val b = 0 := by rw [Bf16.hot, val_bitRule, h.weighed]; split_ifs <;> simp
namespace Square
structure Facts (b : ℕ → ℤ) (i : ℕ) : Prop where
  lower : State b 16 6 i
  kind : let m := spell b 1 11; b 13 = 0 ∧ b 14 = 0 ∧ b 15 = 0 ∧ 128 ≤ m ∨ b 13 = 1 ∧ b 14 = 0 ∧ b 15 = 0 ∧ i = 0 ∧ m < 128 ∨
    b 13 = 0 ∧ b 14 = 1 ∧ b 15 = 0 ∧ i = 0 ∧ m = 0 ∧ b 0 = 1 ∨ b 13 = 0 ∧ b 14 = 0 ∧ b 15 = 1 ∧ i = 6 ∧ m = 0 ∧ b 0 = 0
  many : b 12 = if 3 ≤ b 8 + b 9 + b 10 + b 11 then 1 else 0
theorem rules_iff (h : Bits b 22) (hi : State b 16 6 i) : (∀ r ∈ reading.rules, r.val b = 0) ↔ Facts b i := by
  have := h.spell 1 7; have sp := spell_add (b := b) (first := 1) 7 4; have := hi.1
  rw [spell_succ 3, spell_succ 2, spell_succ 1, spell_one] at sp
  have := h.le (k := 0); have := h.le (k := 8); have := h.le (k := 9); have := h.le (k := 10); have := h.le (k := 11); have := h.le (k := 12); have x := h 13; have y := h 14; have z := h 15
  simp only [reading, List.forall_mem_cons, State.hot hi, State.among hi, val_never, val_add, val_sub, decide_eq_true_eq, true_and]
  simp only [hot, tops, val_never, val_bitRule, val_add, val_sub, val_mul, val_plane, val_number, val_weighed, Lin.val_one, Lin.val_ofNat, sum_range_succ, sum_range_zero, Pi.one_apply,
    mul_eq_zero, Nat.reduceAdd, Nat.reduceLT, forall_const, List.not_mem_nil, false_imp_iff, and_true] at *
  refine ⟨fun r => ⟨hi, ?_, ?_⟩, fun ⟨_, k, m⟩ => ?_⟩
  iterate 2 rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> simp [x, y, z] at r ⊢ <;> omega
  clear x y z; rcases k with k | k | k | k <;> simp [k] <;> omega
theorem facts (h : Bits b 22) (r : ∀ r ∈ reading.rules, r.val b = 0) : ∃ i, Facts b i := (hot_state h le_rfl (r _ (.tail _ (.head _)))).imp fun _ k => (rules_iff h k).1 r
/-- The state that the room counts. -/
theorem Facts.rows (F : Facts b i) : let m := if b 14 + b 15 = 0 then i else 8; counted.val b = m ∧ ∀ k, ∀ x ∈ rows[k]?, x.val b = if k = m then 1 else 0 := by
  have k := F.kind; have x := F.lower.2
  refine ⟨by rcases k with k | k | k | k <;> simp [counted, State.state F.lower, k], fun n a m => ?_⟩
  have : n < 7 := (List.getElem?_eq_some_iff.1 m).1
  replace x := x (n - 1) (by omega)
  interval_cases n <;> cases m <;> simp only [State.among F.lower, val_sub, val_plane, decide_eq_true_eq, Nat.reduceAdd, Nat.reduceSub] at * <;> split_ifs at * <;> omega
end Square
namespace Logistic
theorem widths : ∀ j ≤ most, ∃ k ≤ 14, (knot j).width = 2 ^ k := by decide +kernel
theorem rules_iff (h : Bits b (15 + most)) (hj : State b 15 most j) : (∀ r ∈ reading.rules, r.val b = 0) ↔ (j = 0 → b 0 = 1) ∧ (j = most → b 0 = 0) ∧ spell b 1 14 < (knot j).width := by
  simp only [reading, of, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, State.hot hj, val_never, State.among hj, hj.pick, val_sub, val_plane, Lin.val_one, decide_eq_true_eq, List.mem_range, mul_eq_zero,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, and_assoc]
  obtain ⟨k, hk, e⟩ := widths j hj.1
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  refine and_congr (by omega) (and_congr (by omega) ?_)
  have a := h.spell 1 k (by omega); have c := h.spell (1 + k) n (by omega)
  simp only [e, Nat.pow_le_pow_iff_right one_lt_two]; rw [hn, spell_add]; push_cast
  refine ⟨fun r => ?_, fun r m l => ?_⟩
  · rw [spell, spell, sum_eq_zero (s := range n) fun m l => by rw [add_assoc, (r (k + m) (by simpa using l)).resolve_right (by simp), mul_zero]] at *; simpa using a.2
  split_ifs with q; swap; · exact .inr rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le q
  exact .inl (add_assoc 1 k m ▸ h.zero (show spell b (1 + k) n = 0 by nlinarith [two_pow_pos k]) (by omega) (by omega))
theorem facts (h : Bits b (15 + most)) (r : ∀ r ∈ reading.rules, r.val b = 0) : ∃ j, State b 15 most j ∧ (j = 0 → b 0 = 1) ∧ (j = most → b 0 = 0) ∧ spell b 1 14 < (knot j).width :=
  (hot_state h le_rfl (r _ (.head _))).imp fun _ k => ⟨k, (rules_iff h k).1 r⟩
end Logistic
namespace Floor
/-- Level 26 is read as level 0. -/
def low (b : ℕ → ℤ) (k : ℕ) : ℤ := if 30 ≤ k ∧ b 32 = 1 ∧ b 38 = 1 then 0 else b k
theorem low_at {k} (h : k < 30) : low b k = b k := if_neg (by omega)
theorem low_bits (h : Bits b 44) : Bits (low b) 44 := fun k m => by have := h k m; unfold low; omega
theorem low_val (f : Lin) (h : ∀ q ∈ f.ks, q.1 < 30 := by decide +kernel) : f.val (low b) = f.val b := val_congr fun q m => low_at (h q m)
variable (hj : State b 30 7 j) (hi : State b 37 7 i)
include hj hi
theorem low_states : State (low b) 30 7 (if 8 * j + i = 26 then 0 else j) ∧ State (low b) 37 7 (if 8 * j + i = 26 then 0 else i) := by
  have x : b 32 = _ := hj.2 2 (by omega); have y : b 38 = _ := hi.2 1 (by omega); have := hj.1; have := hi.1
  exact ⟨⟨by split <;> omega, fun k m => by have := hj.2 k m; unfold low; split_ifs at * <;> omega⟩, by split <;> omega, fun k m => by have := hi.2 k m; unfold low; split_ifs at * <;> omega⟩
theorem rules_iff : (∀ r ∈ reading.rules, r.val b = 0) ↔ 26 ≤ 8 * j + i ∧ ∀ r ∈ Store.reading.rules, r.val (low b) = 0 := by
  have s := low_states hj hi; have x : b 32 = _ := hj.2 2 (by omega); have := hj.1; have := hi.1
  have u : b 36 = _ := hj.2 6 (by omega); have v : b 43 = _ := hi.2 6 (by omega); have u' : low b 36 = _ := s.1.2 6 (by omega); have v' : low b 43 = _ := s.2.2 6 (by omega)
  have r : (∀ r ∈ Store.reading.rules.drop 7, r.val (low b) = 0) ↔ ∀ r ∈ Store.reading.rules.drop 7, r.val b = 0 := forall₂_congr fun r m => by
    rw [never_congr fun q k x y => low_at ((show ∀ r ∈ Store.reading.rules.drop 7, ∀ q ∈ r, ∀ x ∈ q.1.ks ++ q.2.ks, x.1 < 30 by decide +kernel) r m q k x y)]
  show (∀ r ∈ reading.rules.take 8 ++ Store.reading.rules.drop 7, _) ↔ _ ∧ ∀ r ∈ Store.reading.rules.take 7 ++ Store.reading.rules.drop 7, _
  rw [List.forall_mem_append, List.forall_mem_append, r, ← and_assoc]
  refine and_congr_left' ?_
  simp only [reading, Store.reading, List.cons_append, List.take, List.drop, List.eraseIdx, List.nil_append, List.forall_mem_cons, State.hot hj, State.hot hi, State.hot s.1, State.hot s.2]
  simp only [hot, val_bitRule, low_val (weighed 24 6 1), val_never, Store.level, Store.sign, val_add, val_sub, val_mul, val_plane, State.state hj, State.state hi, State.state s.1, State.state s.2, low_at, Nat.reduceLT,
    show low b 36 = b 36 by split_ifs at * <;> omega, show low b 43 = b 43 by split_ifs at * <;> omega, Lin.val_one, Lin.val_ofNat]
  simp only [Never.val, List.map, List.sum_cons, List.sum_nil, val_plane, x, State.among hj, State.among hi, decide_eq_true_eq, mul_eq_zero (a := b 24 + b 25), List.not_mem_nil, false_imp_iff, implies_true, true_and, and_true]
  clear u v u' v' s x r
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨by clear a d e f; split_ifs at * <;> omega, a, d, e, by clear a d e f; split_ifs at * <;> omega, f⟩,
    fun ⟨b, a, d, e, c, f⟩ => ⟨a, by clear a d e f; split_ifs at * <;> omega, by clear a d e f; split_ifs at * <;> omega, d, e, f⟩⟩
omit hj hi
theorem facts (h : Bits b 44) (r : ∀ r ∈ reading.rules, r.val b = 0) : ∃ j i, State b 30 7 j ∧ State b 37 7 i ∧ 26 ≤ 8 * j + i ∧ ∀ r ∈ Store.reading.rules, r.val (low b) = 0 :=
  let ⟨j, hj⟩ := hot_state h (by omega) (r _ (.tail _ (.head _))); let ⟨i, hi⟩ := hot_state h (by omega) (r _ (.tail _ (.tail _ (.head _)))); ⟨j, i, hj, hi, (rules_iff hj hi).1 r⟩
end Floor
end KL.Bf16
