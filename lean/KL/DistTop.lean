-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistTop.lean: the premise on distance for the matrix of MATRIX.md, from numbers alone. -/
import KL.DistGen
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 2000
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

variable {p : ℕ} [Big p]
theorem twice {Ω T : Type} [Fintype Ω] [Fintype T] [Nonempty Ω] [Nonempty T] (f : Ω → T) (Pa : T → Prop) (E : T → T → Prop) {γ δ : ℝ} (hγ : 0 ≤ γ)
    (h1 : ∀ z, share (fun ω => E z (f ω)) ≤ γ * share (fun z' => Pa z' ∧ E z z') + δ)
    (h2 : ∀ z', share (fun ω => Pa z' ∧ E (f ω) z') ≤ γ * share (fun z => Pa z ∧ Pa z' ∧ E z z') + δ) :
    share (fun ω : Ω × Ω => E (f ω.1) (f ω.2)) ≤ γ * (γ * share (fun z : T × T => Pa z.2 ∧ Pa z.1 ∧ E z.2 z.1) + δ) + δ := by
  rw [share, avg_prod]
  refine (avg_mono fun ω => h1 (f ω)).trans ?_
  rw [avg_add, avg_const, ← avg_mul_left]
  refine add_le_add (mul_le_mul_of_nonneg_left ((avg_swap _).trans_le ((avg_mono h2).trans_eq ?_)) hγ) le_rfl
  rw [avg_add, avg_const, ← avg_mul_left, share, avg_prod]; rfl
theorem either {T : Type} [Fintype T] {E : T × T → Prop} (E' : T × T → Prop) {ε : ℝ} (h : share E' ≤ ε) (hE : ∀ z, E z → E' z ∨ E' (z.2, z.1)) : share E ≤ ε + ε :=
  (share_mono hE).trans ((share_or_le _ _).trans (add_le_add h ((share_equiv (Equiv.prodComm T T) E').trans_le h)))
/-- Some of the places keep the distance. -/
theorem dist_of {F ι κ T : Type} [Field F] [Fintype ι] [Fintype κ] {K : ι → T → F} {K' : κ → T → F} {d : ℕ} (e : κ ↪ ι) (h : Dist K d) (hK : ∀ i, K' i = K (e i)) : Dist K' d := fun z h0 h1 => by
  have off : ∀ j ∉ Set.range e, extend e z 0 j = 0 := fun j hj => extend_apply' _ _ _ hj
  refine (h (extend e z 0) (fun g => h0 (funext fun i => (e.injective.extend_apply ..).symm.trans (congrFun g (e i)))) (funext fun t => Eq.trans ?_ (congrFun h1 t))).trans ?_
  · exact (Fintype.sum_of_injective e e.2 _ _ (fun j hj => by simp [off j hj]) fun i => by rw [e.injective.extend_apply, hK]).symm
  · refine le_trans (card_le_card fun j hj => ?_) (card_map e).le
    obtain ⟨i, rfl⟩ : j ∈ Set.range e := by_contra fun g => (mem_filter.1 hj).2 (off j g)
    simpa [e.injective.extend_apply] using hj
theorem low_at {B v : ℕ} {o : Fin B × Fin 16} (h : o.2 < v) (a : ℕ) : (a * 16 + finProdFinEquiv o) % 16 < v := by have := o.2.2; simp; omega
namespace Mat
variable (m : Mat) {v : Fin 17}
/-- q bounds a letter's chance, ρ that of sums of letters. -/
def Law (F : Type) [Field F] (q : ℝ) (ρ : ℕ → ℝ) : Prop :=
  0 ≤ q ∧ (∀ a : F, (#{l | (m.letter l : F) = a} : ℝ) ≤ q * Fintype.card (Fin (2 ^ 16))) ∧ Rho (fun l => (m.letter l : F)) ρ
/-- Weights on the heavier and the lighter side. -/
def pairs (d : ℕ) : Finset (ℕ × ℕ) := {y ∈ range (d + 1) ×ˢ range (d + 1) | 0 < y.1 ∧ y.1 + y.2 ≤ d ∧ y.2 ≤ y.1 ∧ (m.two = false → y.2 = 0)}
/-- **The numbers of a ladder's row.** -/
def Ladder (v : ℕ) (pa : Bool) (q : ℝ) (ρ : ℕ → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ U : ℕ × ℕ → ℝ, (∀ y ∈ m.pairs d, Pt v pa m.S q ρ m.P m.Q m.R y.1 y.2 (U y)) ∧ ∑ y ∈ m.pairs d, U y ≤ ε
def sides : ℕ := if m.two then 2 else 1
def wide (P : Dl) : ℕ := P.c * (2 ^ P.r * (m.A / 2))

theorem part_le (hA : 0 < m.A) {P : Dl} (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) (o) : ∑ x, (m.part z x o).natAbs ≤ m.wide P := by
  refine (sum_le_sum fun x _ => (Int.natAbs_sum_le _ _).trans (sum_le_sum (g := fun f : Fst P.M P.r =>
    if (z.2.1 (P.emb f)).1 = o.1 then (if (z.1.1 x).1 = f.1 ∧ inH (z.1.1 x).2 f.2 = true then m.A / 2 else 0) else 0) fun f _ => ?_)).trans ?_
  · have := Nat.mod_lt (z.2.2 f o.2) hA
    unfold letter
    split_ifs <;> omega
  · rw [sum_comm]
    refine (sum_le_sum (g := fun f : Fst P.M P.r => if (z.2.1 (P.emb f)).1 = o.1 then 2 ^ P.r * (m.A / 2) else 0) fun f _ => ?_).trans ?_
    · split_ifs
      · rw [← sum_filter, sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((card_le_card_of_injOn (t := univ) (fun x => Fin.removeNth (f.2.getD 0) (z.1.1 x).2) (fun _ _ => mem_coe.2 (mem_univ _)) fun a ha b hb e =>
          z.1.1.injective (Prod.ext ((mem_filter.1 ha).2.1.trans (mem_filter.1 hb).2.1.symm) (funext ((Fin.forall_iff_succAbove (f.2.getD 0)).2 ⟨?_, congrFun e⟩)))).trans (by simp))
        have h1 := (mem_filter.1 ha).2.2
        have h2 := (mem_filter.1 hb).2.2
        generalize f.2 = ρ at h1 h2 ⊢
        cases ρ <;> simp_all [inH]
      · simp
    · rw [← sum_filter, sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_card_of_injOn (t := univ) (fun f => (z.2.1 (P.emb f)).2) (fun _ _ => mem_coe.2 (mem_univ _)) fun a ha b hb e =>
        P.emb.2 (z.2.1.injective (Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) e))).trans (by simp))
theorem K_le (hA : 0 < m.A) (z : m.T) (t) : ∑ x, (m.K z x t).natAbs ≤ max (m.wide m.P) (max (m.wide m.Q) (m.wide m.R)) := by
  refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;> simp only [K, Fin.addCases_left, Fin.addCases_right] <;>
    refine (m.part_le hA _ _).trans (by omega)

variable {F : Type} [Field F]
theorem part_cast {P : Dl} (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) (x o) : (m.part z x o : F) = Kd (fun l => (m.letter l : F)) z x o := by
  simp [part, Kd, Hs, sgn, apply_ite (Int.cast : ℤ → F)]
/-- A short word of the two sides. -/
def Bad (F : Type) [Field F] (v d : ℕ) (z z' : m.T) : Prop := ∃ s s', 0 < s + s' ∧ s + s' ≤ d ∧ (m.two = false → s' = 0) ∧ Word v (fun l => (m.letter l : F)) z z' s s'
theorem word_of {z z' : m.T} {x y : Fin m.S → F} (h : ∀ t : Low m.sums v, ∑ i, (m.K z i t : F) * x i + ∑ i, (m.K z' i t : F) * y i = 0) :
    Word v (fun l => (m.letter l : F)) z z' #{i | x i ≠ 0} #{i | y i ≠ 0} := by
  refine ⟨x, y, rfl, rfl, fun o a => ?_, fun o a => ?_, fun o a => ?_⟩
  · simpa only [K, Fin.addCases_left, Equiv.symm_apply_apply, part_cast] using h ⟨Fin.castAdd _ (finProdFinEquiv o), by simpa using low_at a 0⟩
  · simpa only [K, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply, part_cast] using h ⟨Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv o)), low_at a _⟩
  · simpa only [K, Fin.addCases_right, Equiv.symm_apply_apply, part_cast] using h ⟨Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv o)), by simpa using low_at a 0⟩
variable {m} {φ : Fin (2 ^ 16) → F} {z z' : m.T} {s s' d : ℕ}
theorem word_swap : Word v φ z z' s s' → Word v φ z' z s' s := fun ⟨x, y, hx, hy, a, b, c⟩ =>
  ⟨y, x, hy, hx, fun o g => (add_comm _ _).trans (a o g), fun o g => (add_comm _ _).trans (b o g), fun o g => (add_comm _ _).trans (c o g)⟩
theorem word_re (τ) : Word v φ (Try.re τ z) z' s s' → Word v φ z z' s s' := fun ⟨x, y, hx, hy, a, b, c⟩ => by
  have e : ∀ {P : Dl} (w w' : Dr (Fin m.S) (Fin (2 ^ 16)) P), Nil v φ (Dr.re τ w) w' x y → Nil v φ w w' (x ∘ τ.symm) y := fun w w' h o g => by
    rw [← h o g, ← τ.sum_comp]
    simp only [Function.comp, Equiv.symm_apply_apply]; rfl
  exact ⟨x ∘ τ.symm, y, hx ▸ card_equiv τ.symm (by simp), hy, e _ _ a, e _ _ b, e _ _ c⟩

variable {pa : Bool} {q ε : ℝ} {ρ : ℕ → ℝ} (hF : BigChar F) (hL : m.Law F q ρ) (h : m.Ladder v pa q ρ d ε)
  (hP : pa = true → ∀ s s' r td tm, 0 < td → td ≤ 1 → 0 < tm → Para F (Fin s ⊕ Fin s') r td tm)
include hF hL h hP
theorem heavy : share (fun z : m.T × m.T => ∃ y ∈ m.pairs d, (0 < y.1 → ¬ Quad z.1) ∧ (0 < y.2 → ¬ Quad z.2) ∧ Word v (fun l => (m.letter l : F)) z.1 z.2 y.1 y.2) ≤ ε := by
  obtain ⟨U, hU, hε⟩ := h
  exact (share_exists _ _).trans ((sum_le_sum fun y hy => Pt.le ⟨slotE m.hP⟩ ⟨slotE m.hQ⟩ ⟨slotE m.hR⟩ hF hL.1 hL.2.1 hL.2.2 (fun e => hP e _ _)
    (by have := (mem_filter.1 hy).2.1; omega) (by rw [Fintype.card_fin]; exact hU y hy)).trans hε)
theorem one_le (hm : m.sane = true) (h2 : m.two = false) : share (fun ω => ¬ Dist (fun i (t : Low m.sums v) => (m.one ω i t : F)) (d + 1)) ≤ 1005 / 1000 * ε + 1 / 2 ^ 168 := by
  refine le_trans (share_mono fun ω hω z' => ?_) ((m.drawn_le hm (fun z => ∀ z', m.Bad F v d z z') fun τ z hz z' => ?_).trans ?_)
  · simp only [HZ.Dist, not_forall] at hω
    obtain ⟨x, h0, h1, h3⟩ := hω
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    have : 0 < #{i | x i ≠ 0} := card_pos.2 ⟨i, by simpa using hi⟩
    refine ⟨#{i | x i ≠ 0}, 0, this, by omega, fun _ => rfl, ?_⟩
    simpa using m.word_of (z' := z') (x := x) (y := 0) fun t => by simpa [HZ.sums, one] using congrFun h1 t
  · obtain ⟨s, s', a, b, c, w⟩ := hz z'
    exact ⟨s, s', a, b, c, word_re τ w⟩
  · have : Nonempty m.T := ⟨m.tryOf (Classical.arbitrary _)⟩
    have e := KL.Dist.both (fun z : m.T => ¬ Quad z ∧ ∀ z', m.Bad F v d z z') fun _ : m.T => True
    rw [show share (fun _ : m.T => True) = 1 by simp [share, avg_const], mul_one] at e
    rw [← e]
    refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (share_mono fun z ⟨⟨hq, hz⟩, _⟩ => ?_) (heavy hF hL h hP)) (by norm_num)) le_rfl
    obtain ⟨s, s', a, b, c, w⟩ := hz z.2
    obtain rfl := c h2
    exact ⟨(s, 0), by simp [pairs]; omega, fun _ => hq, by simp, w⟩
theorem both_le (hm : m.sane = true) (h2 : m.two = true) :
    share (fun ω => ¬ Dist (fun i (t : Low m.sums v) => (m.both ω i t : F)) (d + 1)) ≤ 1005 / 1000 * (1005 / 1000 * (ε + ε) + 1 / 2 ^ 168) + 1 / 2 ^ 168 := by
  have : Nonempty m.T := ⟨m.tryOf (Classical.arbitrary _)⟩
  refine le_trans (share_mono (E' := fun ω => m.Bad F v d (m.drawn ω.1) (m.drawn ω.2)) fun ω hω => ?_) ?_
  · simp only [HZ.Dist, not_forall] at hω
    obtain ⟨x, h0, h1, h3⟩ := hω
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    have h4 : 0 < #{i | x i ≠ 0} := card_pos.2 ⟨i, by simpa using hi⟩
    have h5 : #{i | x i ≠ 0} = #{i | x (Fin.castAdd _ i) ≠ 0} + #{i | x (Fin.natAdd _ i) ≠ 0} := by simp only [card_filter, Fin.sum_univ_add]
    refine ⟨_, _, h5 ▸ h4, by omega, by simp [h2], m.word_of (x := fun i => x (Fin.castAdd _ i)) (y := fun i => x (Fin.natAdd _ i)) fun t => ?_⟩
    simpa only [HZ.sums, Fin.sum_univ_add, Mat.both, Fin.addCases_left, Fin.addCases_right, smul_eq_mul, one, Pi.zero_apply] using congrFun h1 t
  refine (twice m.drawn (fun z => ¬ Quad z) (m.Bad F v d) (by norm_num)
    (fun z => m.drawn_le hm (m.Bad F v d z) fun τ z ⟨s, s', a, b, c, w⟩ => ⟨s, s', a, b, c, word_swap (word_re τ (word_swap w))⟩)
    fun z' => m.drawn_le hm (fun z => ¬ Quad z' ∧ m.Bad F v d z z') fun τ z ⟨hq, s, s', a, b, c, w⟩ => ⟨hq, s, s', a, b, c, word_re τ w⟩).trans ?_
  gcongr
  refine either _ (heavy hF hL h hP) ?_
  rintro z ⟨q1, q2, s, s', a, b, -, w⟩
  rcases le_total s s' with hs | hs
  · exact Or.inl ⟨(s', s), by simp [pairs, h2]; omega, fun _ => q2, fun _ => q1, word_swap w⟩
  · exact Or.inr ⟨(s, s'), by simp [pairs, h2]; omega, fun _ => q1, fun _ => q2, w⟩
end Mat

/-- The exact case of four places, as a premise. -/
def Paras (p : ℕ) [Big p] : Prop := ∀ s s' r td tm, 0 < td → td ≤ 1 → 0 < tm → Para (ZMod p) (Fin s ⊕ Fin s') r td tm

/-- The draw of all sides. -/
abbrev Mat.X (m : Mat) (T : ℕ) := Fin T → Fin (m.n + 1) → m.Raw
noncomputable def Mat.all (m : Mat) {T : ℕ} (ω : m.X T) (i : Fin T × Fin m.S) : Fin m.sums → ℤ := m.one (ω i.1) i.2
/-- **The distance for MATRIX.md**, from a row's numbers. -/
theorem Mat.far {m : Mat} {d e : ℕ} {v : Fin 17} {q ρ} {pa : Bool} (hP : pa = true → Paras p) (hm : m.sane = true) (hL : m.Law (ZMod p) q ρ) (h : m.Ladder v pa q ρ d (1 / 2 ^ e)) :
    share (fun ω : m.X m.sides => ¬ Dist (fun i (t : Low m.sums v) => (m.all ω i t : ZMod p)) (d + 1)) ≤ 1011 / 1000 * m.sides * (1 / 2 ^ e) + 1 / 2 ^ 166 := by
  have hF : BigChar (ZMod p) := fun n h0 hn => bigP n h0 (by omega)
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ e := by positivity
  obtain ⟨S, A, n, P, Q, R, _ | _, _, _, _⟩ := m
  · refine le_trans ?_ ((Mat.one_le hF hL h hP hm rfl).trans ?_)
    · refine le_trans ?_ (share_equiv (Equiv.funUnique (Fin 1) _) _).le
      refine share_mono fun ω h g => h ?_
      refine dist_of (Equiv.uniqueProd (Fin S) (Fin 1)).toEmbedding g fun ⟨s, x⟩ => ?_
      obtain rfl := Subsingleton.elim (α := Fin 1) s default; rfl
    generalize (1 / 2 ^ e : ℝ) = x at *
    norm_num [Mat.sides]; linarith
  · refine le_trans ?_ ((Mat.both_le hF hL h hP hm rfl).trans ?_)
    · rw [← share_equiv (finTwoArrowEquiv _)]
      refine share_mono fun ω => mt fun g => dist_of (((finTwoEquiv.prodCongr (.refl _)).trans (Equiv.boolProdEquivSum _)).trans finSumFinEquiv).toEmbedding g fun ⟨s, x⟩ => ?_
      revert s; exact Fin.forall_fin_two.2 ⟨funext fun t => congrArg (fun f : _ → ℤ => (f t.1 : ZMod p)) (Fin.addCases_left (motive := fun _ => _ → ℤ) x).symm,
        funext fun t => congrArg (fun f : _ → ℤ => (f t.1 : ZMod p)) (Fin.addCases_right (motive := fun _ => _ → ℤ) x).symm⟩
    generalize (1 / 2 ^ e : ℝ) = x at *
    norm_num [Mat.sides]; linarith
end KL.Dist
