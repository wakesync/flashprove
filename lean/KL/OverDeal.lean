-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OverDeal.lean: the offsets d, and the mean of exp(θ Y) over one dealing. -/
import KL.OverCube
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 2000
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat
theorem eval1 {X : Type} [Fintype X] [Nonempty X] {n : ℕ} (i : Fin n) (g : X → ℝ) : (avg fun ω : Fin n → X => g (ω i)) = avg g :=
  (avg_comp (fun _ : Unit => i) (fun _ _ _ => rfl) fun t => g (t ())).trans (avg_equiv (Equiv.funUnique Unit X) g)
theorem eval2 {X : Type} [Fintype X] [Nonempty X] {n : ℕ} {i j : Fin n} (h : i ≠ j) (f g : X → ℝ) : (avg fun ω : Fin n → X => f (ω i) * g (ω j)) = avg f * avg g := by
  refine (avg_comp ![i, j] (fun a b e => by fin_cases a <;> fin_cases b <;> simp_all) fun t => f (t 0) * g (t 1)).trans ?_
  simpa using avg_pi 2 ![f, g]
theorem op_eq {Λ : Type} [Fintype Λ] [Nonempty Λ] (ξ : ℝ) (φ : Λ → ℤ) (g : ℤ → ℝ) :
    ∑ x : Bool × Λ, wt ξ x.1 / Fintype.card Λ * g (if x.1 then φ x.2 else 0) = g 0 + ξ * avg fun y => g (φ y) := by
  have : (Fintype.card Λ : ℝ) ≠ 0 := by simp
  simp [Fintype.sum_prod_type, wt, avg, ← mul_sum]
  field_simp; ring
namespace Mat
variable (m : Mat) {P : Dl}
/-- The coefficient of a first sum in the check sum o: 0 outside its block. -/
def co (z : (Fin (P.B * P.c) ≃ Fin P.B × Fin P.c) × (Fst P.M P.r → Fin 16 → Fin (2 ^ 16))) (o : Fin P.B × Fin 16) (f : Fst P.M P.r) : ℤ :=
  if (z.1 (P.emb f)).1 = o.1 then m.letter (z.2 f o.2) else 0
/-- Z of the zero row: the flips of a half, less 2^(k-2). -/
def zero (z : Sd (Fin m.S) P.M P.r) (f : Fst P.M P.r) : ℤ := (∑ x, if (z.1 x).1 = f.1 ∧ inH (z.1 x).2 f.2 = true then (if z.2 x then 1 else 0) else 0) - 2 ^ (P.r - 1)
/-- d of a dealing, without 2^(W-1). -/
def off (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) (o : Fin P.B × Fin 16) : ℤ := ∑ f, m.co z.2 o f * m.zero z.1 f
def load (a : Fst P.M P.r → ℤ) (y : Fin P.M × Lab (P.r + 1)) : ℝ := ∑ ρ, if inH y.2 ρ = true then (a (y.1, ρ) : ℝ) else 0
theorem load_eq (a : Fst P.M P.r → ℤ) (y : Fin P.M × Lab (P.r + 1)) (t : ℝ) :
    ∑ f : Fst P.M P.r, (a f : ℝ) * (if y.1 = f.1 ∧ inH y.2 f.2 = true then t else 0) = t * load a y := by
  rw [load, Fintype.sum_prod_type, sum_eq_single y.1 (fun i _ hi => by simp [hi.symm]) (by simp), mul_sum]
  exact sum_congr rfl fun ρ _ => by simp [mul_comm]
theorem part_eq (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) (x o) : (m.part z x o : ℝ) = (if z.1.2 x then -1 else 1) * load (m.co z.2 o) (z.1.1 x) := by
  rw [← load_eq, part, Int.cast_sum]
  refine sum_congr rfl fun f _ => ?_
  unfold co
  split_ifs <;> simp
theorem off_eq (hr : 0 < P.r) (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) (o) : 2 * m.off z o = -∑ x, m.part z x o := by
  have h1 : ∑ x, load (m.co z.2 o) (z.1.1 x) = 2 * 2 ^ (P.r - 1) * ∑ f, (m.co z.2 o f : ℝ) := by
    rw [z.1.1.sum_comp (load (m.co z.2 o)), Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum, ← pow_succ', Nat.sub_add_cancel hr]
    exact sum_congr rfl fun i _ => (cube_sq fun ρ => (m.co z.2 o (i, ρ) : ℝ)).1
  have h2 : (m.off z o : ℝ) = ∑ x, (if z.1.2 x then 1 else 0) * load (m.co z.2 o) (z.1.1 x) - 2 ^ (P.r - 1) * ∑ f, (m.co z.2 o f : ℝ) := by
    simp only [← load_eq]
    rw [sum_comm, mul_sum, ← sum_sub_distrib, off, Int.cast_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [← mul_sum, zero]; push_cast; ring
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  rw [h2, mul_sub, ← mul_assoc, ← h1, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [part_eq]; split_ifs <;> ring
/-- The check sum o of the row u, without 2^(W-1). -/
def sum1 (u : Fin m.S → Bool) (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) (o : Fin P.B × Fin 16) : ℤ := m.off z o + ∑ x, (if u x then 1 else 0) * m.part z x o
noncomputable def wgt (θ : ℝ) (r : ℕ) (s : ℤ) : ℝ := Real.exp (θ ^ 2 * 2 ^ (r + 1) / 32 * s ^ 2)
/-- **Hoeffding's bound**, cube by cube. -/
theorem flips (hr : 0 < P.r) (u : Fin m.S → Bool) (θ : ℝ) (e y o) :
    (avg fun σ => Real.exp (θ * m.sum1 u (P := P) ((e, σ), y) o)) ≤ ∏ i, fac (wgt θ P.r) fun ρ => m.co y o (i, ρ) := by
  have h1 : ∀ σ, Real.exp (θ * m.sum1 u (P := P) ((e, σ), y) o) =
      ∏ x, (fun x (b : Bool) => Real.exp ((if b then -1 else 1) * (θ * (if u x then 1 / 2 else -1 / 2) * load (m.co y o) (e x)))) x (σ x) := fun σ => by
    rw [← Real.exp_sum]
    have := congrArg (Int.cast : ℤ → ℝ) (m.off_eq hr ((e, σ), y) o)
    rw [sum1]; push_cast at this ⊢
    rw [show (m.off ((e, σ), y) o : ℝ) = ∑ x, -(m.part (P := P) ((e, σ), y) x o : ℝ) / 2 by rw [← sum_div, sum_neg_distrib]; linarith, ← sum_add_distrib, mul_sum]
    refine congrArg _ (sum_congr rfl fun x _ => ?_)
    rw [part_eq]; split_ifs <;> ring
  refine (avg_congr h1).trans_le ((avg_pi _ fun x (b : Bool) => Real.exp ((if b then -1 else 1) * (θ * (if u x then 1 / 2 else -1 / 2) * load (m.co y o) (e x)))).trans_le ?_)
  refine (prod_le_prod (g := fun x => Real.exp (θ ^ 2 / 8 * load (m.co y o) (e x) ^ 2)) (fun _ _ => avg_nonneg fun _ => (Real.exp_pos _).le) fun x _ => ?_).trans (le_of_eq ?_)
  · have := Real.cosh_le_exp_half_sq (θ * (if u x then 1 / 2 else -1 / 2) * load (m.co y o) (e x))
    rw [Real.cosh_eq] at this
    refine le_trans (le_of_eq ?_) (this.trans_eq (congrArg _ ?_))
    · generalize θ * (if u x then 1 / 2 else -1 / 2) * load (m.co y o) (e x) = t
      simp [avg, add_comm]
    · split_ifs <;> ring
  · rw [e.prod_comp fun t => Real.exp (θ ^ 2 / 8 * load (m.co y o) t ^ 2), Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.exp_sum, ← mul_sum]
    erw [(cube_sq fun ρ => (m.co y o (i, ρ) : ℝ)).2]
    simp only [fac, wgt, ← Real.exp_sum, ← Real.exp_add, ← mul_sum]
    push_cast
    congr 1; ring
abbrev Lt := Bool × (Fin 16 → Fin (2 ^ 16))
noncomputable def om (ξ : ℝ) (x : Lt) : ℝ := wt ξ x.1 / Fintype.card (Fin 16 → Fin (2 ^ 16))
def vl (l : Fin 16) (x : Lt) : ℤ := if x.1 then m.letter (x.2 l) else 0
/-- **One dealing**, whatever the slots. -/
theorem deal_mean (hr : 0 < P.r) (u : Fin m.S → Bool) (θ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (e o) {p V : ℝ} (hp : cubeP P.r (om ξ) (m.vl o.2) (wgt θ P.r) ≤ p)
    (hV : (1 + ξ) ^ (P.B * P.c - P.M * (P.r + 2)) * p ^ P.M ≤ V * (ξ ^ P.c * (P.B * P.c).choose P.c)) :
    (avg fun σ => avg fun y => Real.exp (θ * m.sum1 u (P := P) ((e, σ), y) o)) ≤ V := by
  have w0 : ∀ s, 0 ≤ wgt θ P.r s := fun _ => (Real.exp_pos _).le
  have f0 : ∀ a, 0 ≤ fac (r := P.r) (wgt θ P.r) a := fun a => mul_nonneg (w0 _) (mul_nonneg (w0 _) (prod_nonneg fun _ _ => w0 _))
  have hb := block_law (Fintype.card_fin _) P.emb o.1 hξ.le (fun y => avg fun l : Fst P.M P.r → Fin 16 → Fin (2 ^ 16) =>
    ∏ i, fac (wgt θ P.r) fun ρ => if y (i, ρ) then m.letter (l (i, ρ) o.2) else 0) fun _ => avg_nonneg fun _ => prod_nonneg fun _ _ => f0 _
  rw [cubes ξ (fun l : Fin 16 → Fin (2 ^ 16) => m.letter (l o.2))] at hb
  have hc : P.c ≤ P.B * P.c := Nat.le_mul_of_pos_left _ o.1.pos
  have p0 : (0 : ℝ) < ξ ^ P.c * (P.B * P.c).choose P.c := mul_pos (pow_pos hξ _) (by exact_mod_cast Nat.choose_pos hc)
  have c0 : 0 ≤ cubeP P.r (om ξ) (m.vl o.2) (wgt θ P.r) := sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => div_nonneg (by unfold wt; split_ifs <;> positivity) (by positivity)) (f0 _)
  rw [avg_swap]
  refine (avg_mono fun y => m.flips hr u θ e y o).trans (le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (hb.trans (le_trans ?_ hV))) p0)
  · rw [avg_prod]; simp only [co, decide_eq_true_eq]
  · rw [show Fintype.card (Fst P.M P.r) = P.M * (P.r + 2) by simp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 hp _) (by positivity)
/-- A half is out of the block, or in it with a letter. -/
theorem op_le (hA : 0 < m.A) {ξ : ℝ} (hξ : 0 ≤ ξ) (l : Fin 16) (g : ℤ → ℝ) (hg : ∀ s, 0 ≤ g s) :
    ∑ x, om ξ x * g (m.vl l x) ≤ g 0 + ξ / 2 ^ 16 * ∑ a ∈ range m.A, ((65535 - a) / m.A + 1 : ℕ) * g (a - (m.A / 2 : ℕ)) := by
  have h1 := (eval1 l fun u : Fin (2 ^ 16) => g (m.letter u)).le
  have h2 : ∑ u : Fin (2 ^ 16), g (m.letter u) ≤ ∑ a ∈ range m.A, ((65535 - a) / m.A + 1 : ℕ) * g (a - (m.A / 2 : ℕ)) := by
    unfold letter
    rw [Fin.sum_univ_eq_sum_range (fun u => g ((u % m.A : ℕ) - (m.A / 2 : ℕ))), ← sum_fiberwise_of_maps_to (g := (· % m.A)) fun x _ => mem_range.2 (Nat.mod_lt x hA)]
    refine sum_le_sum fun a _ => ?_
    rw [sum_congr rfl (g := fun _ => g (a - (m.A / 2 : ℕ))) fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card_of_injOn (· / m.A) (fun x hx => ?_) fun x hx y hy e => ?_).trans_eq (card_range _))) (hg _)
    · obtain ⟨a1, a2⟩ := mem_filter.1 hx
      have := Nat.div_add_mod x m.A; have := mem_range.1 a1
      exact mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hA).2 (by rw [mul_comm]; dsimp only; omega)))
    · rw [← Nat.div_add_mod x m.A, ← Nat.div_add_mod y m.A, (mem_filter.1 hx).2, (mem_filter.1 hy).2, show x / m.A = y / m.A from e]
  have h3 : ∑ x, om ξ x * g (m.vl l x) = g 0 + ξ * avg fun y : Fin 16 → Fin (2 ^ 16) => g (m.letter (y l)) := by
    simp only [om, vl]; exact op_eq (Λ := Fin 16 → Fin (2 ^ 16)) ξ (fun y => m.letter (y l)) g
  rw [h3, div_mul_eq_mul_div, mul_div_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1.trans ?_) hξ)
  rw [avg, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right h2 (by positivity)
end Mat
end KL.Dist
