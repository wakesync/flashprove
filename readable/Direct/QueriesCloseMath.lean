-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums behind the closing of the deferred terms. -/
import Direct.Expression
import Direct.IndexBits
noncomputable section
namespace Readable.Direct.Deferred
open Finset
variable {α : Type} {f g : Values}
theorem over_congr : ∀ {ns : List ℕ} {f g : Values}, (∀ i, List.Forall₂ (· < ·) i ns → f i = g i) → overAll ns f = overAll ns g
  | [], _, _, h => h _ .nil
  | _ :: _, _, _, h => sum_congr rfl fun _ m => over_congr fun _ l => h _ (.cons (mem_range.1 m) l)
theorem over_mul (c : F) : ∀ (ns : List ℕ) (f : Values), overAll ns f * c = overAll ns fun i => f i * c
  | [], _ => rfl
  | _ :: ns, _ => (sum_mul ..).trans (sum_congr rfl fun _ _ => over_mul c ns _)
theorem over_sum (s : Finset α) : ∀ (ns : List ℕ) (f : α → Values), ∑ a ∈ s, overAll ns (f a) = overAll ns fun i => ∑ a ∈ s, f a i
  | [], _ => rfl
  | _ :: ns, _ => sum_comm.trans (sum_congr rfl fun _ _ => over_sum s ns _)
theorem sum_list (s : Finset ℕ) (l : List α) (f : α → ℕ → F) (w : ℕ → F) :
    ∑ a ∈ s, (l.map (f · a)).sum * w a = (l.map fun x => ∑ a ∈ s, f x a * w a).sum := by
  induction l <;> simp [add_mul, sum_add_distrib, *]
/-- Weights that are gathered by a number, against a vector. -/
theorem gathered {n} (l : List α) (shape : α → List ℕ) (place : α → List ℕ → ℕ) (weight : α → Values) (w : ℕ → F)
    (h : ∀ x ∈ l, ∀ i, List.Forall₂ (· < ·) i (shape x) → place x i < n) :
    ∑ b ∈ range n, (l.map fun x => overAll (shape x) fun i => (if b = place x i then 1 else 0) * weight x i).sum * w b =
      (l.map fun x => overAll (shape x) fun i => weight x i * w (place x i)).sum := by
  rw [sum_list]
  refine congrArg _ (List.map_congr_left fun x m => ?_)
  simp only [over_mul, over_sum]
  exact over_congr fun i l => by simp [h x m i l]

variable (room rows : α → ℕ) (t : α → ℕ → F)
/-- Tables one under the other. -/
def stack (l : List α) (a row : ℕ) : F :=
  (l.zipWith (fun x first => ∑ r ∈ range (rows x), (if row = first + r then 1 else 0) * t x r) ((l.map room).scanl (· + ·) a)).sum
theorem stack_low : ∀ (l : List α) {a row}, row < a → stack room rows t l a row = 0
  | [], _, _, _ => rfl
  | x :: l, a, row, h => by
    have := stack_low l (a := a + room x) (row := row) (by omega)
    simp only [stack, List.map_cons, List.scanl_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    rw [this, add_zero]; exact sum_eq_zero fun r _ => by rw [if_neg (by omega), zero_mul]
theorem last_scanl : ∀ (l : List ℕ) a, (l.scanl (· + ·) a).getLast! = a + l.sum
  | [], _ => rfl
  | x :: l, a => by have := last_scanl l (a + x); cases l <;> simp_all [add_assoc]
theorem first_le : ∀ {l : List α} {a x first}, (x, first) ∈ l.zip ((l.map room).scanl (· + ·) a) → a ≤ first ∧ first + room x ≤ a + (l.map room).sum
  | y :: l, a, x, first, m => by
    simp only [List.map_cons, List.scanl_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, List.sum_cons] at m ⊢
    obtain ⟨rfl, rfl⟩ | m := m
    · omega
    · have := first_le m; omega
theorem stack_at : ∀ {l : List α} {a x first r}, (∀ y ∈ l, rows y ≤ room y) → (x, first) ∈ l.zip ((l.map room).scanl (· + ·) a) → r < rows x →
    stack room rows t l a (first + r) = t x r
  | y :: l, a, x, first, r, h, m, lt => by
    have low := stack_low room rows t l (a := a + room y) (row := first + r)
    have ih := stack_at (l := l) (a := a + room y) (x := x) (first := first) (r := r) fun z m => h z (.tail _ m)
    have := h y (.head _)
    simp only [stack, List.map_cons, List.scanl_cons, List.zip_cons_cons, List.zipWith_cons_cons, List.sum_cons, List.mem_cons, Prod.mk.injEq] at *
    obtain ⟨rfl, rfl⟩ | m := m
    · rw [low (by omega)]; simp [lt]
    · have := first_le room m
      rw [ih m lt, sum_eq_zero fun s k => by have := mem_range.1 k; rw [if_neg (by omega), zero_mul], zero_add]
theorem map_zip_firsts (l : List α) (a) (f : α → F) : ((l.zip ((l.map room).scanl (· + ·) a)).map (f ·.1)) = l.map f := by
  conv_rhs => rw [← List.map_fst_zip (l₁ := l) (l₂ := (l.map room).scanl (· + ·) a) (by simp), List.map_map]
  rfl
theorem wrapped {g d} (hg : g ∣ 64) (hd : d < 64) (f : ℕ → F) :
    ∑ high ∈ range (64 / g), ∑ low ∈ range g, (if d = g * high + low then 1 else 0) * f low = f (d % g) := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  have e high low (h : low < g) : d = g * high + low ↔ d / g = high ∧ d % g = low := by
    conv_lhs => rw [← Nat.div_add_mod d g, KL.digit_eq (Nat.mod_lt _ g0) h]
  rw [sum_eq_single_of_mem (d / g) (mem_range.2 (Nat.div_lt_div_of_lt_of_dvd hg hd)) fun x _ n => sum_eq_zero fun y m => by
    simp [e x y (mem_range.1 m), n.symm], sum_eq_single_of_mem (d % g) (mem_range.2 (Nat.mod_lt _ g0)) fun y m n => by
    simp [e _ y (mem_range.1 m), n.symm]]
  simp [Nat.div_add_mod]
/-- A sum by keys. -/
theorem by_key {κ} [DecidableEq κ] (key : α → κ) (f : α → F) {keys : List κ} (once : keys.Nodup) : ∀ {l : List α}, (∀ x ∈ l, key x ∈ keys) →
    (keys.map fun k => ((l.filter (key · = k)).map f).sum).sum = (l.map f).sum
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, ← by_key key f once fun y m => h y (.tail _ m), ← List.sum_toFinset _ once, ← List.sum_toFinset _ once]
    trans ∑ k ∈ keys.toFinset, ((if key x = k then f x else 0) + ((l.filter (key · = k)).map f).sum)
    · exact sum_congr rfl fun k _ => by by_cases e : key x = k <;> simp [e]
    · simp [sum_add_distrib, h x (.head _)]
theorem by_cards {C n} (h : C ∣ n) (f : ℕ → F) : ∑ c ∈ range C, ∑ i ∈ range (n / C), f (C * i + c) = ∑ b ∈ range n, f b := by
  conv_rhs => rw [← Nat.div_mul_cancel h, KL.sum_range_mul, sum_comm]
end Readable.Direct.Deferred
