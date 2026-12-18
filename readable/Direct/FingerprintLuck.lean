-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Five random factors tell every pair of rows from its word. -/
import Direct.FingerprintMath
import Direct.BinaryLuck
noncomputable section
namespace Readable.Direct
open KL Finset
/-- A linear form in the first n weights. -/
def Weighs (n : ℕ) (f : (ℕ → E) → E) : Prop := ∃ a : ℕ → E, ∀ b, f b = ∑ i ∈ range n, b i * a i
variable {n : ℕ} {α : Type}
theorem Weighs.one {j} (h : j < n) (x : E) {f : (ℕ → E) → E} (e : ∀ b, f b = b j * x) : Weighs n f :=
  ⟨fun i => if i = j then x else 0, fun b => by simp [e, h]⟩
theorem Weighs.sum {m} {f : ℕ → (ℕ → E) → E} (h : ∀ i < m, Weighs n (f i)) : Weighs n fun b => ∑ i ∈ range m, f i b := by
  choose! a e using h
  exact ⟨fun j => ∑ i ∈ range m, a i j, fun b => by simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i m => e i (mem_range.1 m) b⟩
theorem Weighs.list {l : List α} {f : α → (ℕ → E) → E} (h : ∀ x ∈ l, Weighs n (f x)) : Weighs n fun b => (l.map (f · b)).sum := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨a, e⟩ := h x (.head _); obtain ⟨a', e'⟩ := ih fun y m => h y (.tail _ m)
    exact ⟨a + a', fun b => by simp [e, e', mul_add, sum_add_distrib]⟩
theorem Weighs.luck {p} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {J : Type} {f : J → (ℕ → E) → E} (h : ∀ j, Weighs n (f j)) :
    Pr [roundUp n 32 / 2] (fun raw => ¬ ((∀ j, f j (column gen (roundUp n 32) (raw 0)) = 0) → ∀ j b, f j b = 0)) ≤ up (1 / 2 ^ 128) := by
  choose a e using h
  refine (Pr_mono fun raw => mt fun g all j b => ?_).trans (linear_columns gen (m := n) (n := roundUp n 32) ?_ ?_ a)
  · exact (e j b).trans (sum_eq_zero fun i m => by rw [g (fun j => (e ..).symm.trans (all j)) j i (mem_range.1 m), mul_zero])
  all_goals unfold roundUp ceilDiv; omega

variable (ts : List α) (slab : α → Slab) (c : ℕ) (pair : α → (card j1 a j2 q : ℕ) → E)
def printOf (k : Factors (ℕ → E)) : E := (ts.map fun t => (slab t).print c k (pair t)).sum
variable {ts slab c pair}
theorem printOf_spread {put : (ℕ → E) → Factors (ℕ → E)} (h : ∀ t ∈ ts, ∀ card < c, ∀ j1 < (slab t).J1, ∀ a < (slab t).A, ∀ j2 < (slab t).J2,
    ∀ q < (slab t).rows / 2, ∃ j < n, ∃ x, ∀ b, let k := put b
      k.b1 (a % 4096) * k.b2 (a / 4096) * k.d q * k.c1 card * k.c2 ((slab t).first + (slab t).J2 * j1 + j2) = b j * x) :
    Weighs n fun b => printOf ts slab c pair (put b) := .list fun t m => .sum fun _ a => .sum fun _ b => .sum fun _ c => .sum fun _ d => .sum fun _ e =>
  let ⟨_, lt, _, is⟩ := h t m _ a _ b _ c _ d _ e; .one lt _ fun b => by rw [is, mul_assoc]
theorem printOf_zero (apart : ts.Pairwise fun s t => (slab s).first + (slab s).J1 * (slab s).J2 ≤ (slab t).first) (h : ∀ k, printOf ts slab c pair k = 0) :
    ∀ t ∈ ts, ∀ card < c, ∀ j1 < (slab t).J1, ∀ a < (slab t).A, ∀ j2 < (slab t).J2, ∀ q < (slab t).rows / 2, pair t card j1 a j2 q = 0 := by
  intro t m card h0 j1 h1 a h2 j2 h3 q h4
  obtain ⟨l, r, rfl⟩ := List.append_of_mem m
  have inside {s : Slab} {u v} (a : u < s.J1) (b : v < s.J2) : s.J2 * u + v < s.J1 * s.J2 := by nlinarith
  let at' (i j : ℕ) : E := if j = i then 1 else 0
  let k : Factors (ℕ → E) := ⟨at' (a % 4096), at' (a / 4096), at' q, at' card, at' ((slab t).first + (slab t).J2 * j1 + j2)⟩
  have off (l : List α) (far : ∀ s ∈ l, (slab s).first + (slab s).J1 * (slab s).J2 ≤ (slab t).first ∨
      (slab t).first + (slab t).J1 * (slab t).J2 ≤ (slab s).first) : (l.map fun t => (slab t).print c k (pair t)).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun s m => sum_eq_zero fun _ _ => sum_eq_zero fun u hu => sum_eq_zero fun _ _ =>
      sum_eq_zero fun v hv => sum_eq_zero fun _ _ => by
        have := inside h1 h3; have := inside (mem_range.1 hu) (mem_range.1 hv); have := far s m
        rw [show k.c2 _ = 0 from if_neg (by omega), mul_zero, zero_mul])
  obtain ⟨-, right, left⟩ := List.pairwise_append.1 apart
  have := h k
  rw [printOf, List.map_append, List.sum_append, List.map_cons, List.sum_cons, off l fun s m => .inl (left s m t (.head _)),
    off r fun s m => .inr ((List.pairwise_cons.1 right).1 s m), zero_add, add_zero, Slab.print,
    sum_eq_single_of_mem card (mem_range.2 h0) fun _ _ ne => by simp [k, at', ne],
    sum_eq_single_of_mem j1 (mem_range.2 h1) fun u _ ne => sum_eq_zero fun _ _ => sum_eq_zero fun v hv => sum_eq_zero fun _ _ => by
      rw [show k.c2 _ = 0 from if_neg fun e => ne (by
        have := congrArg (· / (slab t).J2) (show (slab t).J2 * u + v = (slab t).J2 * j1 + j2 by omega)
        simpa [Nat.mul_add_div (Nat.zero_lt_of_lt h3), Nat.div_eq_of_lt, h3, mem_range.1 hv] using this), mul_zero, zero_mul],
    sum_eq_single_of_mem a (mem_range.2 h2) fun u _ ne => by
      have : at' (a % 4096) (u % 4096) * at' (a / 4096) (u / 4096) = 0 := by simp only [at']; split_ifs <;> first | omega | simp
      simp [k, this],
    sum_eq_single_of_mem j2 (mem_range.2 h3) fun _ _ ne => by simp [k, at', ne],
    sum_eq_single_of_mem q (mem_range.2 h4) fun _ _ ne => by simp [k, at', ne]] at this
  simpa [k, at'] using this
end Readable.Direct
