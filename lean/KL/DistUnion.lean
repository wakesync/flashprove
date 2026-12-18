-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistUnion.lean: the union over supports, for uniform draws (MATRIX.md). -/
import KL.DistCell
import Theory.Cube.TksFour
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 2000
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

/-- The most live inputs of a word of weight s. -/
def Dl.most (P : Dl) (s : ℕ) : ℕ := min ((P.r + 2) * s) (P.B * P.c)
/-- Words of weights s and s' on the two sides have chance at most U: triples of ranges cover the numbers of live inputs. -/
def Pt (v : ℕ) (pa : Bool) (S : ℕ) (q : ℝ) (ρ : ℕ → ℝ) (P Q R : Dl) (s s' : ℕ) (U : ℝ) : Prop :=
  ∃ (n : ℕ) (a b c : ℕ → ℕ × ℕ) (V : ℕ → ℝ),
    (∀ x ≤ P.most (s + s'), ∀ y ≤ Q.most (s + s'), ∀ z ≤ R.most (s + s'), ¬ (x + y + z = 0 ∧ (s ∈ Icc 1 7 ∨ s' ∈ Icc 1 7)) →
      ∃ i < n, x ∈ Icc (a i).1 (a i).2 ∧ y ∈ Icc (b i).1 (b i).2 ∧ z ∈ Icc (c i).1 (c i).2) ∧
    (∀ i < n, Cov v pa S q ρ s s' (V i) (P, a i) (Q, b i) (R, c i)) ∧ S.choose s * (S.choose s' * ∑ i ∈ range n, V i) ≤ U

variable {F ι Λ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype Λ] [Nonempty Λ] {s s' : ℕ} {φ : Λ → F} {q : ℝ} {ρ : ℕ → ℝ} {pa : Bool} {P Q R : Dl} {w : Fin 17}

abbrev Try (ι Λ : Type) (P Q R : Dl) := Dr ι Λ P × Dr ι Λ Q × Dr ι Λ R
/-- A dealing's part of K. -/
def Kd (φ : Λ → F) (z : Dr ι Λ P) (x : ι) (o : Fin P.B × Fin 16) : F := ∑ f, if (z.2.1 (P.emb f)).1 = o.1 then Hs F z.1 x f * φ (z.2.2 f o.2) else 0
def Nil (w : ℕ) (φ : Λ → F) (z z' : Dr ι Λ P) (x y : ι → F) : Prop := ∀ o : Fin P.B × Fin 16, o.2 < w → ∑ i, Kd φ z i o * x i + ∑ i, Kd φ z' i o * y i = 0
def Word (w : ℕ) (φ : Λ → F) (z z' : Try ι Λ P Q R) (s s' : ℕ) : Prop :=
  ∃ x y : ι → F, #{i | x i ≠ 0} = s ∧ #{i | y i ≠ 0} = s' ∧ Nil w φ z.1 z'.1 x y ∧ Nil w φ z.2.1 z'.2.1 x y ∧ Nil w φ z.2.2 z'.2.2 x y
def Same (z : Dr ι Λ P) (A : Finset ι) : Prop := ∀ i ∈ A, ∀ j ∈ A, (z.1.1 i).1 = (z.1.1 j).1
/-- Four places share their cube in all three dealings. -/
def Quad (z : Try ι Λ P Q R) : Prop := ∃ A : Finset ι, #A = 4 ∧ Same z.1 A ∧ Same z.2.1 A ∧ Same z.2.2 A

noncomputable def cnt (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) (z z' : Dr ι Λ P) (v : Fin s ⊕ Fin s' → F) : ℕ :=
  #((zs (live (lam2 uu uu' (z.1, z'.1)) v)).image (spot P.emb (z.2.1, z'.2.1)))

theorem sum_K (uu : Fin s ↪ ι) {x : ι → F} (hx : ∀ i, x i ≠ 0 → i ∈ Set.range uu) (z : Dr ι Λ P) (b k) : ∑ i, Kd φ z i (b, k) * x i =
    ∑ f, if (z.2.1 (P.emb f)).1 = b then (∑ j, Hs F z.1 (uu j) f * x (uu j)) * φ (z.2.2 f k) else 0 := by
  rw [← Fintype.sum_of_injective uu uu.2 (fun j => Kd φ z (uu j) (b, k) * x (uu j)) _ (fun i hi => by rw [of_not_not (mt (hx i) hi), mul_zero]) fun _ => rfl]
  simp only [Kd, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  split_ifs
  · exact sum_congr rfl fun j _ => by ring
  · simp
theorem pass_of (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) {x y : ι → F} (hx : ∀ i, x i ≠ 0 → i ∈ Set.range uu) (hy : ∀ i, y i ≠ 0 → i ∈ Set.range uu')
    {z z' : Dr ι Λ P} (h : Nil w φ z z' x y) {a : ℕ × ℕ} (ha : cnt uu uu' z z' (Sum.elim (x ∘ uu) (y ∘ uu')) ∈ Icc a.1 a.2) :
    Pass w φ uu uu' (P, a) (z, z') (Sum.elim (x ∘ uu) (y ∘ uu')) := by
  refine ⟨by unfold Rng; unfold cnt at ha; convert ha <;> rfl, fun b k => ?_⟩
  have := h (b, k.castLE (Nat.le_of_lt_succ w.2)) k.2
  rw [sum_K uu hx, sum_K uu' hy] at this
  rw [Fintype.sum_sum_type]
  simp only [lam2_inl, lam2_inr]
  exact this
theorem cnt_le (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) (z z' : Dr ι Λ P) (v : Fin s ⊕ Fin s' → F) : cnt uu uu' z z' v ≤ P.most (s + s') := by
  refine le_min ?_ ((card_le_univ _).trans (by simp))
  refine card_image_le.trans ((card_le_card (t := univ.image fun y : Row (P.r + 1) × (Fin s ⊕ Fin s') =>
    y.2.map (fun j => ((z.1.1 (uu j)).1, y.1)) fun j => ((z'.1.1 (uu' j)).1, y.1)) fun o ho => ?_).trans (card_image_le.trans (by simp)))
  have ho : lam2 uu uu' (z.1, z'.1) o v ≠ 0 := by simpa [zs, live] using ho
  rcases o with o | o
  · rw [lam2_inl] at ho
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero ho
    exact mem_image.2 ⟨(o.2, .inl j), mem_univ _, congrArg Sum.inl (Prod.ext (by_contra fun e => hj (by simp [Hs, show ¬ _ = o.1 from e])) rfl)⟩
  · rw [lam2_inr] at ho
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero ho
    exact mem_image.2 ⟨(o.2, .inr j), mem_univ _, congrArg Sum.inr (Prod.ext (by_contra fun e => hj (by simp [Hs, show ¬ _ = o.1 from e])) rfl)⟩
theorem cnt_zero {uu : Fin s ↪ ι} {uu' : Fin s' ↪ ι} {z z' : Dr ι Λ P} {v : Fin s ⊕ Fin s' → F} (h : cnt uu uu' z z' v = 0) (o) :
    lam2 uu uu' (z.1, z'.1) o v = 0 := by
  have := Finset.ext_iff.1 (image_eq_empty.1 (card_eq_zero.1 h)) o
  simpa [zs, live] using this
/-- Below weight 8 a word without live first sums lies in one cube. -/
theorem same_of (uu : Fin s ↪ ι) (hs : s ∈ Icc 1 7) (z : Dr ι Λ P) {x : Fin s → F} (hx : ∀ j, x j ≠ 0) (h : ∀ o, ∑ j, Hs F z.1 (uu j) o * x j = 0) :
    4 ≤ s ∧ Same z (univ.map uu) := by
  have big : ∀ j, 4 ≤ #{i | (z.1.1 (uu i)).1 = (z.1.1 (uu j)).1} := fun j => by
    have : Nonempty (Fin s) := ⟨j⟩
    by_contra hlt
    refine mul_ne_zero (sgn_ne_zero _) (hx j) (three _ (Nat.le_of_lt_succ (not_le.1 hlt)) (fun i => (z.1.1 (uu i)).2)
      (fun a ha b hb e => uu.2 (z.1.1.injective (Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) e))) (fun i => sgn F (z.1.2 (uu i)) * x i)
      (rows_of_halves (ω := fun i => (z.1.2 (uu i), (z.1.1 (uu i)).2)) fun ρ => Eq.trans ?_ (h ((z.1.1 (uu j)).1, ρ))) j (by simp))
    simp [hForm, sum_filter, Hs, ite_and, apply_ite (fun f : (Fin s → F) →ₗ[F] F => f x)]
  rw [mem_Icc] at hs
  refine ⟨(big ⟨0, by omega⟩).trans ((card_le_univ _).trans_eq (Fintype.card_fin s)), ?_⟩
  simp only [Same, mem_map, mem_univ, true_and]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  by_contra hne
  have h1 := card_union_of_disjoint (s := ({k | (z.1.1 (uu k)).1 = (z.1.1 (uu i)).1} : Finset (Fin s))) (t := {k | (z.1.1 (uu k)).1 = (z.1.1 (uu j)).1})
    (disjoint_filter.2 fun k _ h1 h2 => hne (h1.symm.trans h2))
  have h2 := card_le_univ (({k | (z.1.1 (uu k)).1 = (z.1.1 (uu i)).1} : Finset (Fin s)) ∪ ({k | (z.1.1 (uu k)).1 = (z.1.1 (uu j)).1} : Finset (Fin s)))
  have := big i; have := big j
  rw [Fintype.card_fin] at h2
  omega
theorem quad_of (uu : Fin s ↪ ι) (hs : s ∈ Icc 1 7) (z : Try ι Λ P Q R) {x : Fin s → F} (hx : ∀ j, x j ≠ 0) (h0 : ∀ o, ∑ j, Hs F z.1.1 (uu j) o * x j = 0)
    (h1 : ∀ o, ∑ j, Hs F z.2.1.1 (uu j) o * x j = 0) (h2 : ∀ o, ∑ j, Hs F z.2.2.1 (uu j) o * x j = 0) : Quad z := by
  obtain ⟨A, hA, h4⟩ := exists_subset_card_eq (s := univ.map uu) (n := 4) (by simpa using (same_of uu hs _ hx h0).1)
  exact ⟨A, h4, fun i hi j hj => (same_of uu hs _ hx h0).2 i (hA hi) j (hA hj), fun i hi j hj => (same_of uu hs _ hx h1).2 i (hA hi) j (hA hj),
    fun i hi j hj => (same_of uu hs _ hx h2).2 i (hA hi) j (hA hj)⟩

theorem both {α β : Type} [Fintype α] [Fintype β] (E : α → Prop) (E' : β → Prop) : share (fun z : α × β => E z.1 ∧ E' z.2) = share E * share E' := by
  rw [share, avg_prod, share, avg_mul_right]
  refine avg_congr fun x => ?_
  rw [share, avg_mul_left]
  exact avg_congr fun y => by by_cases E x <;> by_cases E' y <;> simp [*]
noncomputable def en (A : {A : Finset ι // #A = s}) : Fin s ↪ ι := (A.1.equivFinOfCardEq A.2).symm.toEmbedding.trans (Embedding.subtype _)
theorem en_range (A : {A : Finset ι // #A = s}) (i : ι) : i ∈ Set.range (en A) ↔ i ∈ A.1 :=
  ⟨fun ⟨j, e⟩ => e ▸ ((A.1.equivFinOfCardEq A.2).symm j).2, fun h => ⟨A.1.equivFinOfCardEq A.2 ⟨i, h⟩, by simp [en]⟩⟩

variable (nP : Nonempty (ι ≃ Fin P.M × Lab (P.r + 1))) (nQ : Nonempty (ι ≃ Fin Q.M × Lab (Q.r + 1))) (nR : Nonempty (ι ≃ Fin R.M × Lab (R.r + 1)))
include nP nQ nR
/-- **Words of given weights.** -/
theorem Pt.le (hF : BigChar F) (hq : 0 ≤ q) (hφ : ∀ a, (#{l | φ l = a} : ℝ) ≤ q * Fintype.card Λ) (hρ : Rho φ ρ)
    (hP : pa = true → ∀ r td tm, 0 < td → td ≤ 1 → 0 < tm → Para F (Fin s ⊕ Fin s') r td tm) (hs : 0 < s + s') {U : ℝ} (h : Pt w pa (Fintype.card ι) q ρ P Q R s s' U) :
    share (fun z : Try ι Λ P Q R × Try ι Λ P Q R => (0 < s → ¬ Quad z.1) ∧ (0 < s' → ¬ Quad z.2) ∧ Word w φ z.1 z.2 s s') ≤ U := by
  obtain ⟨n, a, b, c, V, hc, hV, hU⟩ := h
  have : Nonempty (Fin s ⊕ Fin s') := Fintype.card_pos_iff.1 (by simpa using hs)
  refine le_trans (share_mono (E' := fun z => ∃ y ∈ (univ : Finset {A : Finset ι // #A = s}) ×ˢ (univ : Finset {A : Finset ι // #A = s'}) ×ˢ range n,
    ∃ v, Full v ∧ Pass w φ (en y.1) (en y.2.1) (P, a y.2.2) (z.1.1, z.2.1) v ∧ Pass w φ (en y.1) (en y.2.1) (Q, b y.2.2) (z.1.2.1, z.2.2.1) v ∧
      Pass w φ (en y.1) (en y.2.1) (R, c y.2.2) (z.1.2.2, z.2.2.2) v) ?_) ((share_exists _ _).trans (le_trans (sum_le_sum (g := fun y => V y.2.2) fun y hy => ?_) ?_))
  · rintro z ⟨q1, q2, x, y, hx, hy, h0, h1, h2⟩
    have rx : ∀ i, x i ≠ 0 ↔ i ∈ Set.range (en ⟨_, hx⟩) := fun i => by rw [en_range]; simp
    have ry : ∀ i, y i ≠ 0 ↔ i ∈ Set.range (en ⟨_, hy⟩) := fun i => by rw [en_range]; simp
    have hv : Full (Sum.elim (x ∘ en ⟨_, hx⟩) (y ∘ en ⟨_, hy⟩)) := fun j => by cases j; exacts [(rx _).2 ⟨_, rfl⟩, (ry _).2 ⟨_, rfl⟩]
    obtain ⟨i, hi, c0, c1, c2⟩ := hc _ (cnt_le (en ⟨_, hx⟩) (en ⟨_, hy⟩) z.1.1 z.2.1 (Sum.elim (x ∘ en ⟨_, hx⟩) (y ∘ en ⟨_, hy⟩)))
      _ (cnt_le (en ⟨_, hx⟩) (en ⟨_, hy⟩) z.1.2.1 z.2.2.1 (Sum.elim (x ∘ en ⟨_, hx⟩) (y ∘ en ⟨_, hy⟩)))
      _ (cnt_le (en ⟨_, hx⟩) (en ⟨_, hy⟩) z.1.2.2 z.2.2.2 (Sum.elim (x ∘ en ⟨_, hx⟩) (y ∘ en ⟨_, hy⟩))) fun ⟨e, hs⟩ => by
        rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff] at e
        rcases hs with hs | hs
        · exact q1 (mem_Icc.1 hs).1 (quad_of _ hs _ (fun j => hv (.inl j)) (fun o => (lam2_inl _ _ _ _ _).symm.trans (cnt_zero e.1.1 (.inl o)))
            (fun o => (lam2_inl _ _ _ _ _).symm.trans (cnt_zero e.1.2 (.inl o))) fun o => (lam2_inl _ _ _ _ _).symm.trans (cnt_zero e.2 (.inl o)))
        · exact q2 (mem_Icc.1 hs).1 (quad_of _ hs _ (fun j => hv (.inr j)) (fun o => (lam2_inr _ _ _ _ _).symm.trans (cnt_zero e.1.1 (.inr o)))
            (fun o => (lam2_inr _ _ _ _ _).symm.trans (cnt_zero e.1.2 (.inr o))) fun o => (lam2_inr _ _ _ _ _).symm.trans (cnt_zero e.2 (.inr o)))
    exact ⟨(⟨_, hx⟩, ⟨_, hy⟩, i), by simpa using hi, _, hv, pass_of _ _ (fun i => (rx i).1) (fun i => (ry i).1) h0 c0,
      pass_of _ _ (fun i => (rx i).1) (fun i => (ry i).1) h1 c1, pass_of _ _ (fun i => (rx i).1) (fun i => (ry i).1) h2 c2⟩
  · refine le_trans (le_of_eq ?_) ((hV y.2.2 (by simpa using hy)).le hF hq hφ hρ hP (en y.1) (en y.2.1) nP nQ nR)
    rw [share, ← avg_equiv ((Equiv.prodProdProdComm _ _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodProdProdComm _ _ _ _))).symm, avg_prod]
    exact avg_congr fun _ => avg_prod _
  · simpa [sum_product, Fintype.card_finset_len] using hU

/-- A try fails seldom. -/
theorem quad_le (mP : 0 < P.M) (mQ : 0 < Q.M) (mR : 0 < R.M) :
    share (Quad : Try ι Λ P Q R → Prop) ≤ (Fintype.card ι).choose 4 * (1 / P.M ^ 3 * (1 / Q.M ^ 3 * (1 / R.M ^ 3))) := by
  have one : ∀ {P : Dl} (_ : Nonempty (ι ≃ Fin P.M × Lab (P.r + 1))) (_ : 0 < P.M) (A : Finset ι) (_ : #A = 4),
      share (fun z : Dr ι Λ P => Same z A) ≤ 1 / P.M ^ 3 := fun {P} ⟨e⟩ hM A hA => by
    refine (share_fst_le fun z : Sd ι P.M P.r => ∀ i ∈ A, ∀ j ∈ A, (z.1 i).1 = (z.1 j).1).trans
      ((share_fst_le fun z : ι ≃ Fin P.M × Lab (P.r + 1) => ∀ i ∈ A, ∀ j ∈ A, (z i).1 = (z j).1).trans ?_)
    have h1 := share_cube4 e A hA
    have h2 : ((P.M ^ 4 * (2 ^ (P.r + 1)).descFactorial 4 : ℕ) : ℝ) ≤ (Fintype.card ι).descFactorial 4 := by
      rw [Fintype.card_congr e]; simpa [-Nat.descFactorial_succ] using (Nat.cast_le (α := ℝ)).2 (desc_mul P.M (2 ^ (P.r + 1)) hM)
    have h3 : (0 : ℝ) < (Fintype.card ι).descFactorial 4 := by exact_mod_cast Nat.descFactorial_pos.2 (hA ▸ card_le_univ A)
    have h4 : (0 : ℝ) < P.M := by exact_mod_cast hM
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ h3
    push_cast at h2
    nlinarith [mul_le_mul_of_nonneg_right h1 (pow_pos h4 3).le]
  refine (share_mono fun z ⟨A, h4, h⟩ => (⟨A, mem_powersetCard_univ.2 h4, h⟩ : ∃ A ∈ powersetCard 4 univ, Same z.1 A ∧ Same z.2.1 A ∧ Same z.2.2 A)).trans
    ((share_exists _ _).trans ?_)
  rw [← card_univ, ← card_powersetCard, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun A hA => ?_
  have hA := mem_powersetCard_univ.1 hA
  rw [both (fun z => Same z A) fun z : Dr ι Λ Q × Dr ι Λ R => Same z.1 A ∧ Same z.2 A, both (fun z => Same z A) fun z => Same z A]
  exact mul_le_mul (one nP mP A hA) (mul_le_mul (one nQ mQ A hA) (one nR mR A hA) (share_nonneg _) (by positivity))
    (mul_nonneg (share_nonneg _) (share_nonneg _)) (by positivity)
end KL.Dist
