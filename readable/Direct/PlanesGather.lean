-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The planes of a gather, on plain values. -/
import Direct.IndexSums
namespace Readable
open Finset
variable {R : Type} [CommRing R]
def sumAll : List ℕ → (List ℕ → R) → R
  | [], f => f []
  | n :: ns, f => ∑ i ∈ range n, sumAll ns fun is => f (i :: is)
abbrev Below (is ns : List ℕ) : Prop := List.Forall₂ (· < ·) is ns
theorem sumAll_zero : ∀ {ns} {f : List ℕ → R}, (∀ is, Below is ns → f is = 0) → sumAll ns f = 0
  | [], _, h => h _ .nil
  | _ :: _, _, h => sum_eq_zero fun _ m => sumAll_zero fun _ u => h _ (.cons (mem_range.1 m) u)
theorem sumAll_single {ns a} (low : Below a ns) : ∀ {f : List ℕ → R}, (∀ is, Below is ns → is ≠ a → f is = 0) → sumAll ns f =
    f a := by
  induction low with
  | nil => exact fun _ => rfl
  | cons lt _ ih =>
    intro f h
    rw [sumAll, sum_eq_single_of_mem _ (mem_range.2 lt) fun i m ne => sumAll_zero fun _ u =>
      h _ (.cons (mem_range.1 m) u) (by simp [ne])]
    exact ih fun _ u ne => h _ (.cons lt u) (by simp [ne])
def numberOf (ds : List (ℕ × ℕ)) : ℕ := ds.foldl (fun high d => d.2 * high + d.1) 0
/-- The digits of a cell's number, and its part. -/
def address : List ℕ → (cell part : ℕ) → List ℕ
  | [], _, part => [part]
  | n :: bits, cell, part => cell % 2 ^ n :: address bits (cell / 2 ^ n) part
theorem address_of {p} : ∀ {bits vs}, Below vs (bits.map (2 ^ ·) ++ [p]) →
    let n := numberOf (vs.zip (bits.map (2 ^ ·) ++ [p])).dropLast.reverse
    n < 2 ^ bits.sum ∧ vs.getLast! < p ∧ vs = address bits n vs.getLast!
  | [], _, .cons h .nil => by simpa [numberOf, address]
  | n :: bits, v :: vs, .cons h u => by
    obtain ⟨a, b, c⟩ := address_of u
    have ne : vs ≠ [] := by rintro rfl; simp at u
    have : vs.zip (bits.map (2 ^ ·) ++ [p]) ≠ [] := by simp [ne]
    have last : (v :: vs).getLast! = vs.getLast! := by cases vs <;> simp at ne ⊢
    simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.dropLast_cons_of_ne_nil this, List.reverse_cons,
      numberOf,
      List.foldl_append, List.foldl_cons, List.foldl_nil, last, address, KL.Run.split_at h, List.sum_cons, pow_add] at *
    exact ⟨mul_comm (2 ^ n) (2 ^ bits.sum) ▸ KL.Run.below a h, b, congrArg _ c⟩
theorem address_below {p part} (h : part < p) : ∀ bits cell, Below (address bits cell part) (bits.map (2 ^ ·) ++ [p])
  | [], _ => .cons h .nil
  | _ :: _, _ => .cons (Nat.mod_lt _ (by positivity)) (address_below h ..)
theorem address_inj {p q} : ∀ {bits a b}, a < 2 ^ bits.sum → b < 2 ^ bits.sum → address bits a p = address bits b q → a = b ∧
    p = q
  | [], _, _, _, _, _ => by simp_all [address]
  | n :: bits, a, b, x, y, e => by
    simp only [List.sum_cons, pow_add, address, List.cons.injEq] at x y e
    obtain ⟨u, v⟩ := address_inj (Nat.div_lt_of_lt_mul x) (Nat.div_lt_of_lt_mul y) e.2
    exact ⟨by rw [← Nat.div_add_mod a (2 ^ n), u, e.1, Nat.div_add_mod], v⟩
theorem address_get {part} : ∀ bits cell, (address bits cell part)[bits.length]! = part ∧
    ∀ i < bits.length, (address bits cell part)[i]! = cell / 2 ^ (bits.take i).sum % 2 ^ bits[i]!
  | [], _ => by simp [address]
  | n :: bits, cell => by
    obtain ⟨a, b⟩ := address_get (part := part) bits (cell / 2 ^ n)
    refine ⟨by simpa [address] using a, ?_⟩
    rintro (_ | i) h; · simp [address]
    simpa [address, pow_add, Nat.div_div_eq_div_mul] using b i (by simpa using h)
/-- One-hots in runs that lie end to end. -/
theorem hots {a ns} (low : Below a ns) (row) : ∀ first,
    let x : R := ((starts ns first).mapIdx fun i s => if row = s + a[i]! then 1 else 0).sum
    (row < first ∨ first + ns.sum ≤ row → x = 0) ∧
    ∀ i < ns.length, ∀ v < ns[i]!, row = first + (ns.take i).sum + v → x = if a[i]! = v then 1 else 0 := by
  induction low with
  | nil => simp
  | @cons x n _ _ lt _ ih =>
    intro first
    obtain ⟨a, b⟩ := ih (first + n)
    simp only [starts_cons, List.mapIdx_cons, List.sum_cons, List.getElem!_cons_zero, List.getElem!_cons_succ, List.length_cons]
    refine ⟨fun h => by rw [if_neg (by omega), a (by omega), add_zero], ?_⟩
    rintro (_ | i) h v hv e <;> simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.take_succ_cons, List.take_zero,
      List.sum_cons, List.sum_nil] at hv e ⊢
    · rw [a (by omega), add_zero]; exact if_congr (by omega) rfl rfl
    · rw [if_neg (by omega), zero_add, b i (by omega) v hv (by omega)]
namespace Gather
variable (g : Gather)
theorem bits_sum : g.bits.sum = log2 g.cells := by
  rw [bits]; rcases log2 g.cells with _ | n; · rfl
  exact digitBits_sum _ (by unfold ceilDiv; omega)
/-- Gather.plane on plain values. -/
def planeAt (first row : ℕ) (value : ℕ → R) (target : ℕ → ℕ → R) : R :=
  ∑ v ∈ range g.values, (if row = first + v then 1 else 0) * value v + ((starts g.runs first).tail.mapIdx fun i start =>
    sumAll g.runs.tail fun vs => (if row = start + vs[i]! then 1 else 0) *
      target (numberOf (vs.zip g.runs.tail).dropLast.reverse) vs.getLast!).sum
theorem spells (first) {value : ℕ → R} {target} {value' : ℕ → ℤ} {cell part} (hc : cell < g.room) (hp : part < g.parts)
    (hv : ∀ v < g.values, value v = value' v) (ht : ∀ c < g.room, ∀ p < g.parts, target c p = if c = cell ∧ p =
      part then 1 else 0) :
    g.Spells first (g.planeAt first · value target) value' cell part ∧
    ∀ row, row < first ∨ first + g.planes ≤ row → g.planeAt first row value target = 0 := by
  rw [room, ← bits_sum] at hc ht
  have low := address_below hp g.bits cell
  have e row : g.planeAt first row value target = ∑ v ∈ range g.values, (if row = first + v then 1 else 0) * value v +
      ((starts g.runs.tail (first + g.values)).mapIdx fun i s => if row = s + (address g.bits cell part)[i]! then 1 else 0).sum
        := by
    simp only [planeAt, runs, List.cons_append, starts_cons, List.tail_cons]
    congr 3; funext i s
    obtain ⟨a, b, c⟩ := address_of low
    rw [sumAll_single low fun vs u ne => ?_, ht _ a _ b, if_pos (address_inj a hc c.symm), mul_one]
    obtain ⟨a, b, c⟩ := address_of u
    rw [ht _ a _ b, if_neg (c := _ ∧ _) fun x => ne (c.trans (by rw [x.1, x.2])), mul_zero]
  have hot row := hots (R := R) low row (first + g.values)
  have off row (h : row < first ∨ first + g.values ≤ row) : ∑ v ∈ range g.values, (if row = first + v then 1 else 0) * value v =
    0 :=
    sum_eq_zero fun v m => by have := mem_range.1 m; rw [if_neg (by omega), zero_mul]
  have get := address_get (part := part) g.bits cell
  simp only [e, planes, runs, List.cons_append, List.tail_cons, List.sum_cons]
  refine ⟨⟨fun v h => ?_, fun i h v u => ?_, fun v h => ?_⟩, fun row h => by
    rw [off _ (by omega), (hot row).1 (by omega), add_zero]⟩
  · rw [(hot _).1 (by omega)]; simp [h, hv]
  · rw [off _ (by simp [runs]; omega), (hot _).2 i (by simp; omega) v (by simpa [h, List.getElem?_append_left] using u)
      (by simp [runs, add_assoc]), get.2 i h, zero_add]
  · have : g.runs.dropLast = g.values :: g.bits.map (2 ^ ·) := List.dropLast_concat
    rw [this, off _ (by simp; omega), (hot _).2 g.bits.length (by simp) v (by simpa using h) (by simp [add_assoc]), get.1,
      zero_add]
theorem Spells.congr {g : Gather} {first} {x y : ℕ → R} {value cell part} (h : g.Spells first x value cell part)
    (e : ∀ row, first ≤ row → row < first + g.planes → y row = x row) : g.Spells first y value cell part := by
  have last : g.planes = g.runs.dropLast.sum + g.parts := by
    rw [show g.runs.dropLast = g.values :: g.bits.map (2 ^ ·) from List.dropLast_concat]; simp [planes, runs, add_assoc]
  refine ⟨fun v u => (e _ (by omega) (by simp [planes, runs]; omega)).trans (h.1 v u), fun i u v w =>
    (e _ (by omega) ?_).trans (h.2 i u v w),
    fun v u => (e _ (by omega) (by omega)).trans (h.3 v u)⟩
  have lt : i + 1 < g.runs.length := by simp [runs]; omega
  have := List.sum_take_succ g.runs _ lt
  have := List.sum_take_add_sum_drop g.runs (i + 1 + 1)
  have : g.runs[i + 1] = 2 ^ g.bits[i]! := by simp [runs, u]
  unfold planes; omega
end Gather
end Readable
