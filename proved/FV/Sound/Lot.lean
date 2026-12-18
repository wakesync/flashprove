-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The jobs of a lot add up to its leaf. -/
import FV.Lower.Lot
import FV.Sound.Job
namespace FV.Low.Lot
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}

theorem sumOver_filter {K : Type} [CommRing K] (f : Env → K) : ∀ (vs : List Var) {e}, Ok e → sumOver (vs.filter (·.top ≠ 0)) f e = sumOver vs f e
  | [], _, _ => rfl
  | v :: vs, e, he => by
    by_cases h : v.top = 0
    · have : e v = 0 := Nat.le_zero.1 (h ▸ he v)
      rw [List.filter_cons_of_neg (by simpa using h), KL.sumOver_cons, h, Finset.sum_range_one, Function.update_eq_self_iff.2 this.symm, sumOver_filter f vs he]
    · rw [List.filter_cons_of_pos (by simpa using h)]
      exact Finset.sum_congr rfl fun i hi => sumOver_filter f vs (he.update (Finset.mem_range_succ_iff.1 hi))

/-- The variables take given values once. -/
theorem sumOver_point {K : Type} [CommRing K] : ∀ {vs : List Var} {xs} (e), vs.Nodup → KL.In xs (KL.tops vs) →
    sumOver vs (fun e => if vs.map e = xs then (1 : K) else 0) e = 1
  | [], _, _, _, .nil => by simp
  | v :: vs, x :: xs, e, nodup, .cons le rest => by
    obtain ⟨own, nodup⟩ := List.nodup_cons.1 nodup
    have each (i : ℕ) : sumOver vs (fun e => if (v :: vs).map e = x :: xs then (1 : K) else 0) (Function.update e v i) = if i = x then 1 else 0 := by
      split_ifs with h
      · exact (KL.sumOver_ext _ _ fun e' same => by simp [same v own, h]).trans (sumOver_point _ nodup rest)
      · exact (KL.sumOver_ext _ _ fun e' same => by simp [same v own, h]).trans (KL.sumOver_zero _ _)
    simp only [KL.sumOver_cons, each, Finset.sum_ite_eq', Finset.mem_range_succ_iff, le, if_true]

theorem digit {a b n r : ℕ} (h : b < n) : a * n + b = r ↔ a = r / n ∧ b = r % n := by
  rw [eq_comm (a := a), eq_comm (a := b), Nat.div_mod_unique (by omega), and_iff_left h, add_comm, mul_comm]

variable {d : KL.Lot} {b : Reg}

/-- KL.Lot.place, where the row's group has n places. -/
def placeBy (d : KL.Lot) (β : ℕ → ℕ) (n r : ℕ) : ℕ := let i := r % d.groups; let j2 := r / d.groups / d.j % d.J2; let u := r / d.groups / d.j / d.J2
  (u * d.A + (d.g * i + β (d.byte (u / d.J1) (u % d.J1 * d.J2 + j2) (r / d.groups % d.j) i) % d.g % n)) * d.J2 + j2

theorem job_val (sized : Sized d) {first count n r c : ℕ} (some : 0 < count) (room : first + count ≤ d.groups) (wide : 0 < n) (row : r < d.rows) :
    (job d b first count n).val R ν [r, c] = if (first ≤ r % d.groups ∧ r % d.groups < first + count) ∧ c = placeBy d (ν b).byte n r then 1 else 0 := by
  obtain ⟨hS, hJ1, hJ2, hj, hg, -⟩ := sized
  unfold job placeBy
  extract_lets s j1 j2 k i y q G rowAt placeAt byteAt digitAt i' j2' u
  set v := (ν b).byte (d.byte (u / d.J1) (u % d.J1 * d.J2 + j2') (r / d.groups % d.j) i') % d.g with hv
  have small : v < d.g := Nat.mod_lt _ hg
  rw [Job.val, Int.cast_one, one_mul, sumOver_filter _ _ ok_zero]
  trans sumOver [s, j1, j2, k, i, y, q] (fun e => if ((first ≤ i' ∧ i' < first + count) ∧ c = (u * d.A + (d.g * i' + v % n)) * d.J2 + j2') ∧
    [s, j1, j2, k, i, y, q].map e = [u / d.J1, u % d.J1, j2', r / d.groups % d.j, i' - first, v % n, v / n] then (1 : (R.on ν).K) else 0) fun _ => 0
  · refine KL.sumOver_congr _ ok_zero fun e he _ => ?_
    have h₁ : rowAt.val e = ((((e s * d.J1 + e j1) * d.J2 + e j2) * d.j + e k) * d.groups + (first + e i) : ℕ) := by
      rw [Lin.val_ofAff he]; simp [KL.Aff.val, G]; ring
    have h₂ : placeAt.val e = (((e s * d.J1 + e j1) * d.A + (d.g * (first + e i) + e y)) * d.J2 + e j2 : ℕ) := by
      rw [Lin.val_ofAff he]; simp [KL.Aff.val]; ring
    have h₃ : byteAt.val e = (d.byte (e s) (e j1 * d.J2 + e j2) (e k) (first + e i) : ℕ) := by
      rw [Lin.val_ofAff he]; simp [KL.Aff.val, KL.Lot.byte]; ring
    have h₄ : digitAt.val e = (e q * n + e y : ℕ) := by rw [Lin.val_ofAff he]; simp [KL.Aff.val]; ring
    have b₁ : e j1 ≤ d.J1 - 1 := he j1; have b₂ : e j2 ≤ d.J2 - 1 := he j2; have b₃ : e k ≤ d.j - 1 := he k
    have b₄ : e i ≤ count - 1 := he i; have b₅ : e y ≤ n - 1 := he y
    simp only [product_cons, product_nil, mul_one, Fac.val_within]
    simp only [Fac.val, Kind.val, List.map_cons, List.map_nil, h₁, h₂, h₃, h₄, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast,
      ite_zero_mul_ite_zero, mul_one, ← ite_and, List.cons.injEq, Nat.cast_inj, and_true, Nat.cast_lt, Int.natCast_nonneg, true_and]
    refine if_congr ?_ rfl rfl
    rw [digit (by omega : first + e i < d.groups), digit (by omega : e k < d.j), digit (r := r / d.groups / d.j) (by omega : e j2 < d.J2)]
    have join : u / d.J1 * d.J1 + u % d.J1 = u := Nat.div_add_mod' ..
    constructor
    · rintro ⟨⟨⟨⟨⟨(eu : _ = u), (e₂ : _ = j2')⟩, e₃⟩, (e₄ : _ = i')⟩, ec⟩, -, ev⟩
      obtain ⟨e₀, e₁⟩ := (digit (by omega)).1 eu
      rw [e₀, e₁, e₂, e₃, e₄, ← hv, digit (by omega)] at ev
      rw [eu, e₄, e₂, ev.2] at ec
      exact ⟨⟨by omega, ec.symm⟩, e₀, e₁, e₂, e₃, by omega, ev.2, ev.1⟩
    · rintro ⟨⟨range, ec⟩, e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩
      rw [e₀, e₁, e₂, e₃, show first + e i = i' by omega, e₅, e₆, join, Nat.div_add_mod']
      exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ec.symm⟩, small, rfl⟩
  · split_ifs with h
    · refine (congrFun (congrArg _ (funext fun e => if_congr (and_iff_right h) rfl rfl)) _).trans (sumOver_point _ (by simp [s, j1, j2, k, i, y, q]) ?_)
      have side : u / d.J1 < d.S := by
        rwa [Nat.div_lt_iff_lt_mul hJ1, Nat.div_lt_iff_lt_mul hJ2, Nat.div_lt_iff_lt_mul hj, Nat.div_lt_iff_lt_mul (by omega)]
      have rest {a m} (h : 0 < m) : a % m ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ h)
      have : i' < first + count := h.1.2
      exact .cons (Nat.le_sub_one_of_lt side) <| .cons (rest hJ1) <| .cons (rest hJ2) <| .cons (rest hj) <|
        .cons (show i' - first ≤ count - 1 by omega) <| .cons (rest wide) <| .cons (Nat.div_le_div_right (Nat.le_sub_one_of_lt small)) .nil
    · exact KL.sumOver_eq_zero _ ok_zero fun _ _ _ => if_neg (h ·.1)

theorem jobs_val (sized : Sized d) {r c : ℕ} (row : r ≤ d.rows - 1) : total R ν (jobs d b) [r, c] = if c = d.place (ν b).byte r then 1 else 0 := by
  have ⟨hS, hJ1, hJ2, hj, hg, hA⟩ := sized
  have parts := Nat.div_add_mod d.A d.g; have short := Nat.mod_lt d.A hg
  have groups : d.groups = d.A / d.g + if 0 < d.A % d.g then 1 else 0 := by
    rw [KL.Lot.groups, Nat.div_eq_iff hg, add_mul, mul_comm _ d.g]; split_ifs <;> omega
  have some : 0 < d.groups := Nat.div_pos (by omega) hg
  have row : r < d.rows := Nat.lt_of_le_sub_one (by unfold KL.Lot.rows; positivity) row
  have group := Nat.mod_lt r some
  have place : d.place (ν b).byte r = placeBy d (ν b).byte (min d.g (d.A - d.g * (r % d.groups))) r := rfl
  have full : total R ν (if 0 < d.A / d.g then [job d b 0 (d.A / d.g) d.g] else []) [r, c] =
      if r % d.groups < d.A / d.g ∧ c = placeBy d (ν b).byte d.g r then 1 else 0 := by
    by_cases h : 0 < d.A / d.g
    · rw [if_pos h]; simp [job_val sized h (by omega : 0 + d.A / d.g ≤ _) hg row]
    · rw [if_neg h, if_neg (by omega)]; rfl
  have last : total R ν (if 0 < d.A % d.g then [job d b (d.A / d.g) 1 (d.A % d.g)] else []) [r, c] =
      if r % d.groups = d.A / d.g ∧ c = placeBy d (ν b).byte (d.A % d.g) r then 1 else 0 := by
    by_cases h : 0 < d.A % d.g
    · rw [if_pos h] at groups ⊢
      simp only [total_cons, total_nil, add_zero, job_val sized Nat.one_pos groups.ge h row]
      exact if_congr (and_congr_left' (by omega)) rfl rfl
    · rw [if_neg h] at groups ⊢; rw [if_neg (by omega)]; rfl
  rw [jobs, total_append, Pi.add_apply, full, last, place]
  by_cases h : r % d.groups < d.A / d.g
  · have : d.g * (r % d.groups) + d.g ≤ d.g * (d.A / d.g) := Nat.mul_le_mul_left d.g h
    simp only [h, h.ne, true_and, false_and, if_false, add_zero, min_eq_left (by omega : d.g ≤ d.A - d.g * (r % d.groups))]
  · have : r % d.groups = d.A / d.g := by split_ifs at groups <;> omega
    simp only [this, lt_irrefl, true_and, false_and, if_false, zero_add, show min d.g (d.A - d.g * (d.A / d.g)) = d.A % d.g by omega]
end FV.Low.Lot
