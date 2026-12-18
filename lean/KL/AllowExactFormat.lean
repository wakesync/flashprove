-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowExactFormat.lean: entries of sets in bf16, and the order of unused tokens. From an earlier text of ../lean-spec. -/
import KL.CondKit
import KL.TurnHolds
import KL.SpecOnceFill
set_option exponentiation.threshold 900
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace KL.Bf16.Allowed
open Finset Function Spec Ends Nemotron
open Conditions (Everywhere)
variable {X : Whole} {w : Tensors} {V : World} {e : Env} {q : Among} {i : ℕ}
/-! One entry -/
def IsBf16 (part : ℕ → ℤ) : Prop := ∃ (m : ℤ) (s : ℕ), s ≤ 253 ∧ |m| < 256 ∧ (s = 0 ∨ 128 ≤ |m|) ∧ ∀ j < 4, part j = if j = s / 64 then m * 2 ^ (s % 64) else 0
def Fit (q : Among) (x : ℚ) : Prop := q.least ≤ x ∧ x ≤ q.most ∧ ∃ k : ℤ, x = k / 2 ^ q.unit
theorem fit_iff (u : q.unit ≤ 133) (y : ℤ) : (q.least * 2 ^ 133 ≤ y ∧ y ≤ q.most * 2 ^ 133 ∧ y % 2 ^ (133 - q.unit) = 0) ↔ Fit q (y / 2 ^ 133) := by
  have p : (0 : ℚ) < 2 ^ 133 := by positivity
  have s : (2 : ℚ) ^ 133 = 2 ^ (133 - q.unit) * 2 ^ q.unit := by rw [← pow_add, Nat.sub_add_cancel u]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [le_div_iff₀ p]; exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  · rw [div_le_iff₀ p]; exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  · rw [← Int.dvd_iff_emod_eq_zero]; refine exists_congr fun k => ?_
    rw [s, ← div_div, div_left_inj' (by positivity), div_eq_iff (by positivity), mul_comm (k : ℚ)]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
theorem limbed_congr {a b : ℕ → ℤ} (h : ∀ j < 4, a j = b j) : Spec.limbed a = Spec.limbed b := sum_congr rfl fun j m => by rw [h j (mem_range.1 m)]
theorem limbed_one (m : ℤ) {s : ℕ} (h : s < 256) : Spec.limbed (fun j => if j = s / 64 then m * 2 ^ (s % 64) else 0) = m * 2 ^ s := by
  rw [Spec.limbed, sum_eq_single_of_mem (s / 64) (mem_range.2 (by omega)) fun k _ n => by simp [n], if_pos rfl, mul_left_comm, ← pow_add, Nat.div_add_mod]
theorem point (u : q.unit ≤ 133) (lo : -2 ^ 128 < q.least) (hi : q.most < 2 ^ 128) (part : ℕ → ℤ) :
    (∃ word < 2 ^ 16, q.has word ∧ ∀ h < 4, part h = limbOf word h) ↔ IsBf16 part ∧ Fit q (Spec.limbed part / 2 ^ 133) := by
  rw [← fit_iff u]
  constructor
  · rintro ⟨n, l, a, b⟩
    have a : q.least * 2 ^ 133 ≤ Spec.limbed (limbOf n) ∧ _ := of_decide_eq_true a
    refine ⟨?_, by rwa [limbed_congr b]⟩
    obtain ⟨s, hs⟩ : ∃ s, s = n / 128 % 256 - 1 := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (-1) ^ (n / 2 ^ 15) * ((n : ℤ) % 2 ^ 15 - 128 * s) := ⟨_, rfl⟩
    have f : limbOf n = fun j => if j = s / 64 then m * 2 ^ (s % 64) else 0 := by subst hm hs; rfl
    have sg : m = (n : ℤ) % 2 ^ 15 - 128 * s ∨ m = -((n : ℤ) % 2 ^ 15 - 128 * s) := by
      rcases neg_one_pow_eq_or ℤ (n / 2 ^ 15) with k | k <;> rw [k] at hm <;> omega
    refine ⟨m, s, ?_, by rw [abs_lt]; omega, by rw [le_abs]; omega, fun j h => by rw [b j h, f]⟩
    by_contra c
    obtain rfl : s = 254 := by omega
    rw [f, limbed_one m (by norm_num)] at a
    have a1 := a.1; have a2 := a.2.1; clear a f hm; omega
  · rintro ⟨⟨m, s, hs, l, big, b⟩, a⟩
    rw [Int.abs_eq_natAbs] at l big
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (if m < 0 then 2 ^ 15 else 0) + 128 * s + m.natAbs := ⟨_, rfl⟩
    have sh : n / 128 % 256 - 1 = s := by split_ifs at hn <;> omega
    have mm : (-1 : ℤ) ^ (n / 2 ^ 15) * ((n : ℤ) % 2 ^ 15 - 128 * s) = m := by
      split_ifs at hn
      · rw [show n / 2 ^ 15 = 1 by omega]; omega
      · rw [show n / 2 ^ 15 = 0 by omega]; omega
    have b : ∀ h < 4, part h = limbOf n h := fun j h => by rw [b j h]; simp only [limbOf, sh, mm]
    exact ⟨n, by split_ifs at hn <;> omega, decide_eq_true (by rwa [← limbed_congr b]), b⟩
/-! One tensor -/
def Covers (ixs : List Spec.Ix) (sizes : List ℕ) : Prop := ∀ l, List.Forall₂ (· < ·) l sizes ↔ ∃ e, Ok e ∧ vals e ixs = l
theorem covers {vs : List Var} {sizes} (n : (vs.map (·.name)).Nodup) (s : vs.map (·.top + 1) = sizes) : Covers (each vs) sizes := fun l => by
  have k : List.Forall₂ (· < ·) l sizes ↔ List.Forall₂ (· ≤ ·) l (tops vs) := by subst s; simp [tops, Nat.lt_succ_iff]
  simp only [k, vals_each]
  exact ⟨exists_env (.of_map _ n), fun ⟨e, he, h⟩ => h ▸ Ok.tops he vs⟩
def All (w : Tensors) (i : ℕ) (name : String) (sizes : List ℕ) (P : ℚ → Prop) : Prop :=
  Everywhere sizes fun l => IsBf16 (fun j => w i name (l ++ [j])) ∧ P (numbers w i name l)
theorem holds_iff {sizes P} (u : q.unit ≤ 133) (lo : -2 ^ 128 < q.least) (hi : q.most < 2 ^ 128) (c : Covers q.ixs sizes)
    (p : ∀ part, IsBf16 part → (Fit q (Spec.limbed part / 2 ^ 133) ↔ P (Spec.limbed part / 2 ^ 133))) : q.Holds w ↔ All w q.layer q.key sizes P := by
  have k (part) := (point u lo hi part).trans (and_congr_right (p part))
  constructor
  · intro h l hl; obtain ⟨e, he, rfl⟩ := (c l).1 hl; exact (k _).1 (h e he)
  · intro h e he; exact (k fun j => w q.layer q.key (vals e q.ixs ++ [j])).2 (h _ ((c _).2 ⟨e, he, rfl⟩))
def Bit (x : ℚ) : Prop := x = 0 ∨ x = 1
theorem bit_iff {key ixs sizes} (c : Covers ixs sizes) : Among.Holds ⟨i, key, ixs, 0, 1, 0⟩ w ↔ All w i key sizes Bit :=
  holds_iff (q := ⟨i, key, ixs, 0, 1, 0⟩) (by simp) (by norm_num) (by norm_num) c fun part _ => by
    generalize (Spec.limbed part / 2 ^ 133 : ℚ) = x
    simp only [Fit, Bit, pow_zero, div_one]
    constructor
    · rintro ⟨a, b, k, rfl⟩; have a := Int.cast_le.1 a; have b := Int.cast_le.1 b
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    · rintro (rfl | rfl); exacts [⟨by simp, by simp, 0, by simp⟩, ⟨by simp, by simp, 1, by simp⟩]
def Num (n : ℕ) (x : ℚ) : Prop := 0 ≤ x ∧ x ≤ n ∧ ∃ k : ℤ, x = k / 2 ^ 64
theorem num_iff {key} {n : ℕ} (h : n < 2 ^ 14) : Among.Holds ⟨i, key, each [number, piece], 0, n, 64⟩ w ↔ All w i key [2, 4] (Num n) :=
  holds_iff (q := ⟨i, key, each [number, piece], 0, n, 64⟩) (by simp) (by norm_num) (by dsimp only; omega) (covers (by simp) rfl) fun part _ => by
    simp only [Fit, Num, Int.cast_zero, Int.cast_natCast]
/-- What the proof needs of the sizes. -/
structure Sized (X : Whole) : Prop where
  pos : 0 < X.Z.width ∧ 0 < X.Z.heads ∧ 0 < X.Z.sources ∧ 0 < X.Z.neurons ∧ 0 < X.Z.experts ∧ 0 < X.Z.turns ∧ 0 < X.ends.lines
  width : X.Z.width < 2 ^ 14
  lines : X.ends.lines ≤ 2 ^ 20
/-! The order of the unused tokens -/
def slack (x : ℕ → ℤ) (n : ℕ) : ℤ := ∑ v ∈ range n, (2 * ((n : ℤ) - v) - 1) * x v - (∑ v ∈ range n, x v) * ∑ v ∈ range n, x v
theorem slack_eq {x : ℕ → ℤ} : ∀ {n}, (∀ v < n, x v = 0 ∨ x v = 1) → slack x n = ∑ v ∈ range n, ∑ u ∈ range v, x u * (2 * (1 - x v))
  | 0, _ => by simp [slack]
  | n + 1, b => by
    rw [sum_range_succ, ← slack_eq fun v h => b v (by omega), ← sum_mul, slack, slack, sum_range_succ, sum_range_succ,
      sum_congr rfl (g := fun v : ℕ => (2 * ((n : ℤ) - v) - 1) * x v + 2 * x v) fun v _ => by push_cast; ring, sum_add_distrib, ← mul_sum]
    rcases b n (by omega) with h | h <;> rw [h] <;> push_cast <;> ring
theorem slack_iff {x : ℕ → ℤ} {n} (hn : n ≤ 2 ^ 20) (b : ∀ v < n, x v = 0 ∨ x v = 1) : prime ∣ slack x n ↔ ∀ v < n, ∀ u < v, x u = 1 → x v = 1 := by
  have t (v) (hv : v ∈ range n) (u) (hu : u ∈ range v) : 0 ≤ x u * (2 * (1 - x v)) ∧ x u * (2 * (1 - x v)) ≤ 2 ∧ (x u * (2 * (1 - x v)) = 0 ↔ (x u = 1 → x v = 1)) := by
    rw [mem_range] at hv hu; rcases b v hv with h | h <;> rcases b u (by omega) with k | k <;> simp [h, k]
  have nn (v) (hv : v ∈ range n) := sum_nonneg fun u hu => (t v hv u hu).1
  have up := sum_le_card_nsmul (range n) (fun v => ∑ u ∈ range v, x u * (2 * (1 - x v))) (2 ^ 21) fun v hv =>
    (sum_le_card_nsmul _ _ 2 fun u hu => (t v hv u hu).2.1).trans (by have := mem_range.1 hv; simp only [card_range, nsmul_eq_mul]; omega)
  have lo := sum_nonneg nn
  simp only [card_range, nsmul_eq_mul] at up
  rw [slack_eq b, show prime ∣ _ ↔ ∑ v ∈ range n, ∑ u ∈ range v, x u * (2 * (1 - x v)) = 0 from ⟨fun h => zero_of_le h (by omega) (by omega), fun h => h ▸ dvd_zero _⟩,
    sum_eq_zero_iff_of_nonneg nn]
  simp only [← mem_range]
  exact forall₂_congr fun v hv => (sum_eq_zero_iff_of_nonneg fun u hu => (t v hv u hu).1).trans (forall₂_congr fun u hu => (t v hv u hu).2.2)
theorem counted_eq (h : q.Holds V.weights) (he : Ok e) (u : q.unit ≤ 133) {x : ℤ} (k : numbers V.weights q.layer q.key (vals e q.ixs) = x / 2 ^ q.unit) :
    (Whole.counted q.layer q.key q.ixs q.unit).val V e ≡ x [ZMOD prime] := by
  obtain ⟨y, a, -, c⟩ := counted_val h he u
  rw [k, div_left_inj' (by positivity), Int.cast_inj] at a; exact a ▸ c
def mark (x : ℚ) : ℤ := if x = 1 then 1 else 0
theorem Bit.mark {x} (h : Bit x) : x = (mark x : ℤ) / 2 ^ 0 := by rcases h with rfl | rfl <;> simp [Allowed.mark]
theorem order_iff (z : Sized X) (b : Spec.Based X.onceData V) (U : Among.Holds ⟨0, "head/unused", each [X.ends.word], 0, 1, 0⟩ V.weights) (he : Ok e) :
    (let v := X.ends.word; let u := Whole.counted 0 "head/unused" (each [v]) 0; prime ∣ (Ex.sum v (datum "ends/odd" [v] * u) - Ex.sum v u * Ex.sum v u).val V e) ↔
    ∀ v < X.ends.lines, ∀ u < v, numbers V.weights 0 "head/unused" [u] = 1 → numbers V.weights 0 "head/unused" [v] = 1 := by
  have p := z.pos
  have top : X.ends.word.top + 1 = X.ends.lines := by simp; omega
  have A := (bit_iff (sizes := [X.ends.lines]) (covers (by simp) (by simp; omega))).1 U
  let x v := mark (numbers V.weights 0 "head/unused" [v])
  have c (v) (m : v ∈ range X.ends.lines) : (Whole.counted 0 "head/unused" (each [X.ends.word]) 0).val V (update e X.ends.word v) ≡ x v [ZMOD prime] :=
    counted_eq U (he.update (Nat.le_sub_one_of_lt (mem_range.1 m))) (by simp) (by
      simp only [vals_each, List.map_cons, List.map_nil, update_self]; exact (A [v] (.cons (mem_range.1 m) .nil)).2.mark)
  have d (v) (m : v ∈ range X.ends.lines) : (datum "ends/odd" [X.ends.word]).val V (update e X.ends.word v) = 2 * ((X.ends.lines : ℤ) - v) - 1 := by
    simp only [datum, Ex.val_leaf, vals_each, List.map_cons, List.map_nil, update_self]
    exact b.data _ (.head _) [v] (.cons (Nat.le_sub_one_of_lt (mem_range.1 m)) .nil)
  have s := Int.ModEq.sum c
  have k : _ ≡ slack x X.ends.lines [ZMOD prime] := (Int.ModEq.sum fun v m => (show _ ≡ _ [ZMOD prime] from congrArg (· % prime) (d v m)).mul (c v m)).sub (s.mul s)
  dsimp only
  rw [Ex.val_sub, Ex.val_mul, Ex.val_sum, Ex.val_sum, top]
  refine k.dvd_iff.trans ((slack_iff z.lines fun v _ => ?_).trans ?_)
  · simp only [x, mark]; split_ifs <;> simp
  · simp [x, mark]
theorem unused_holds (S : ∀ q ∈ X.sets, q.Holds w) : Among.Holds ⟨0, "head/unused", each [X.ends.word], 0, 1, 0⟩ w :=
  S (X.among 0 ("head/unused", each [X.ends.word])) (List.mem_append_right _ (List.mem_map_of_mem (by simp [Whole.endShapes])))
end KL.Bf16.Allowed
