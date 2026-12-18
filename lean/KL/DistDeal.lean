-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistDeal.lean: one dealing of two sides' places into cubes (MATRIX.md). -/
import KL.DistStage
import KL.DistChain
import Theory.Cube2.Deal
import Theory.Cube.Moment
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] {td tm : ℝ} {r M s s' : ℕ} {first : Bool}

noncomputable def lamI {I J : Type} [DecidableEq I] (κ : J ≃ I × Row (r + 1)) (β : σ → I) (ω : σ → Bool × Lab (r + 1)) (o : J) : (σ → F) →ₗ[F] F :=
  hForm {j | β j = (κ o).1} ω (κ o).2
noncomputable def partV {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (t : ℝ) (κ : J ≃ I × Row (r + 1)) (u : I → ℝ) (K : Submodule F (σ → F)) (β : σ → I)
    (ω : σ → Bool × Lab (r + 1)) : ℝ := ∑ c : J → Bool, if (∀ b, Inj {j | β j = b} ω) ∧ Live (lamI κ β ω) c (kept (lamI κ β ω) c K) then
      (∏ o, if c o = true then u (κ o).1 else 1) * pot t Full (kept (lamI κ β ω) c K) else 0

theorem partI (htd : 0 < td) (htm : 0 < tm) (htm1 : tm ≤ 1) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (κ : J ≃ I × Row (r + 1)) {u : I → ℝ} {w : I → ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, Paid F σ r td tm (u i) first (w i)) (β : σ → I) (K : Submodule F (σ → F)) (hK : first = true → K = ⊤) :
    avg (partV (td * tm) κ u K β) ≤ pot td Full K * ∏ b, w b #{j | β j = b} := by
  let e := Fintype.equivFin I
  have hT : ∀ b, (univ.filter fun j => e (β j) = e b) = univ.filter fun j => β j = b := fun b => by ext; simp
  refine le_trans (le_of_eq (avg_congr fun ω => ?_)) ((part_paidH htd htm htm1 (fun i => hu (e.symm i)) (fun i => hw (e.symm i)) (fun j => e (β j)) K hK).trans_eq ?_)
  · refine Fintype.sum_equiv ((Equiv.arrowCongr (κ.trans (e.prodCongr (Equiv.refl _))) (Equiv.refl _)).trans (Equiv.curry _ _ _)) _ _ fun c => ?_
    generalize hc : ((Equiv.arrowCongr (κ.trans (e.prodCongr (Equiv.refl _))) (Equiv.refl Bool)).trans (Equiv.curry _ _ _)) c = c'
    have hc : ∀ b ρ, c' (e b) ρ = c (κ.symm (b, ρ)) := fun b ρ => by rw [← hc]; simp [Function.curry]
    have hk : kept (lamI κ β ω) c K = K ⊓ cutQ (F := F) (fun j => e (β j)) ω c' := by
      unfold kept cutQ cutH
      rw [← e.iInf_comp, ← κ.symm.iInf_comp, iInf_prod]
      simp only [hT, hc, lamI, Equiv.apply_symm_apply]
    rw [hk]
    refine if_congr (and_congr ?_ ?_) ?_ rfl
    · rw [e.surjective.forall]; simp only [hT]
    · rw [e.surjective.forall, Live, κ.symm.surjective.forall, Prod.forall]
      simp only [hT, hc, lamI, Equiv.apply_symm_apply, Live]
    · rw [← e.prod_comp, ← κ.symm.prod_comp, Fintype.prod_prod_type]
      simp only [wtu, hc, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · rw [← e.prod_comp]; simp only [hT, Equiv.symm_apply_apply]

/-- A side's slots and flips. -/
abbrev Sd (ι : Type) (M r : ℕ) := (ι ≃ Fin M × Lab (r + 1)) × (ι → Bool)
theorem side_law (hne : Nonempty (ι ≃ Fin M × Lab (r + 1))) (uu : Fin s ↪ ι) (g : (Fin s → Fin M) → (Fin s → Bool × Lab (r + 1)) → ℝ) (hg : ∀ β ω, 0 ≤ g β ω) :
    (avg fun z : Sd ι M r => g (fun j => (z.1 (uu j)).1) fun j => (z.2 (uu j), (z.1 (uu j)).2)) ≤
      (2 ^ (r + 1)) ^ s / (Fintype.card ι).descFactorial s * ∑ β, avg (g β) := by
  have hs : (0 : ℝ) < (Fintype.card ι).descFactorial s := by
    exact_mod_cast Nat.descFactorial_pos.2 (by simpa using Fintype.card_le_of_embedding uu)
  refine ((avg_prod _).trans (avg_congr fun e : ι ≃ Fin M × Lab (r + 1) =>
    avg_comp uu uu.2 fun t : Fin s → Bool => g (fun j => (e (uu j)).1) fun j => (t j, (e (uu j)).2))).trans_le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, inj_law hne uu uu.2 fun a => avg fun t : Fin s → Bool => g (fun j => (a j).1) fun j => (t j, (a j).2)]
  refine (sum_le_sum (g := fun a : Fin s → Fin M × Lab (r + 1) => avg fun t : Fin s → Bool => g (fun j => (a j).1) fun j => (t j, (a j).2)) fun a _ => ?_).trans (le_of_eq ?_)
  · split_ifs
    · exact le_rfl
    · exact avg_nonneg fun _ => hg _ _
  · rw [← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [← avg_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm (g β), avg_prod, avg_swap]
    conv_rhs => rw [avg]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
    rfl

abbrev Fst (M r : ℕ) := Fin M × Row (r + 1)
/-- The entry of place x in the first sum o. -/
def Hs (F : Type) [Field F] (z : Sd ι M r) (x : ι) (o : Fst M r) : F := if (z.1 x).1 = o.1 ∧ inH (z.1 x).2 o.2 = true then sgn F (z.2 x) else 0
/-- The first sums of both sides on the supports uu and uu'. -/
noncomputable def lam2 (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) (ω : Sd ι M r × Sd ι M r) : Fst M r ⊕ Fst M r → (Fin s ⊕ Fin s' → F) →ₗ[F] F :=
  lamI (Equiv.sumProdDistrib _ _ _).symm (Sum.map (fun j => (ω.1.1 (uu j)).1) fun j => (ω.2.1 (uu' j)).1)
    (Sum.elim (fun j => (ω.1.2 (uu j), (ω.1.1 (uu j)).2)) fun j => (ω.2.2 (uu' j), (ω.2.1 (uu' j)).2))
theorem lam2_inl (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) (ω : Sd ι M r × Sd ι M r) (o) (x : Fin s ⊕ Fin s' → F) :
    lam2 uu uu' ω (.inl o) x = ∑ j, Hs F ω.1 (uu j) o * x (.inl j) := by
  simp [lam2, lamI, hForm, sum_filter, Hs, ite_and, apply_ite (fun f : (Fin s ⊕ Fin s' → F) →ₗ[F] F => f x)]
theorem lam2_inr (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) (ω : Sd ι M r × Sd ι M r) (o) (x : Fin s ⊕ Fin s' → F) :
    lam2 uu uu' ω (.inr o) x = ∑ j, Hs F ω.2 (uu' j) o * x (.inr j) := by
  simp [lam2, lamI, hForm, sum_filter, Hs, ite_and, apply_ite (fun f : (Fin s ⊕ Fin s' → F) →ₗ[F] F => f x)]

/-- [y^s] P^M / C(S, s). -/
noncomputable def cf (S M r s : ℕ) (w : ℕ → ℝ) : ℝ := (2 ^ (r + 1)) ^ s * coef M s w / S.choose s

theorem two_sides (hne : Nonempty (ι ≃ Fin M × Lab (r + 1))) (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) {w w' : ℕ → ℝ} {P : ℝ}
    (V : (Fin s → Fin M) → (Fin s → Bool × Lab (r + 1)) → (Fin s' → Fin M) → (Fin s' → Bool × Lab (r + 1)) → ℝ) (V0 : ∀ β ω β' ω', 0 ≤ V β ω β' ω')
    (hV : ∀ β β', (avg fun ω => avg (V β ω β')) ≤ P * ((∏ b, w #{j | β j = b}) * ∏ b, w' #{j | β' j = b})) :
    (avg fun z : Sd ι M r => avg fun z' : Sd ι M r => V (fun j => (z.1 (uu j)).1) (fun j => (z.2 (uu j), (z.1 (uu j)).2)) (fun j => (z'.1 (uu' j)).1)
      fun j => (z'.2 (uu' j), (z'.1 (uu' j)).2)) ≤ P * (cf (Fintype.card ι) M r s w * cf (Fintype.card ι) M r s' w') := by
  refine le_trans (avg_mono fun z => side_law hne uu' (V _ _) (V0 _ _)) ?_
  rw [← avg_mul_left]
  refine (mul_le_mul_of_nonneg_left (side_law hne uu (fun β ω => ∑ β', avg (V β ω β'))
    fun _ _ => sum_nonneg fun _ _ => avg_nonneg fun _ => V0 _ _ _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun β : Fin s → Fin M => ∑ β' : Fin s' → Fin M,
    P * ((∏ b, w #{j | β j = b}) * ∏ b, w' #{j | β' j = b})) fun β _ => ?_) (by positivity)) (by positivity)).trans (le_of_eq ?_)
  · rw [avg_sum]
    exact sum_le_sum fun β' _ => hV β β'
  · simp only [← mul_sum, ← sum_mul, cf, coef, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring

/-- **One dealing.** -/
theorem stage_eta (hne : Nonempty (ι ≃ Fin M × Lab (r + 1))) (htd : 0 < td) (htm : 0 < tm) (htm1 : tm ≤ 1) (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) {η η' : ℝ} {w w' : ℕ → ℝ}
    (h0 : 0 ≤ η) (h0' : 0 ≤ η') (hw : Paid F (Fin s ⊕ Fin s') r td tm η first w) (hw' : Paid F (Fin s ⊕ Fin s') r td tm η' first w') :
    Stage (lam2 (F := F) (M := M) (r := r) uu uu') (fun c => wtu η (c ∘ Sum.inl) * wtu η' (c ∘ Sum.inr)) td (td * tm) first
      (cf (Fintype.card ι) M r s w * cf (Fintype.card ι) M r s' w') := by
  intro K hK
  have hu : ∀ i : Fin M ⊕ Fin M, 0 ≤ Sum.elim (fun _ => η) (fun _ => η') i := fun i => by cases i <;> assumption
  refine le_trans (le_of_eq ?_) (two_sides hne uu uu' (fun β ω β' ω' => partV (td * tm) (Equiv.sumProdDistrib (Fin M) (Fin M) (Row (r + 1))).symm
    (Sum.elim (fun _ => η) fun _ => η') K (Sum.map β β') (Sum.elim ω ω')) (fun _ _ _ _ => sum_nonneg fun c _ => ?_) fun β β' => ?_)
  · rw [avg_prod]
    refine avg_congr fun z => avg_congr fun z' => ?_
    unfold partV lam2
    refine sum_congr rfl fun c _ => if_congr (and_iff_right fun b => ?_).symm ?_ rfl
    · rintro (i | i) hi (j | j) hj e <;> simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj <;> have := hi.trans hj.symm <;> simp at this e
      · exact congrArg _ (uu.2 (z.1.injective (Prod.ext this e)))
      · exact congrArg _ (uu'.2 (z'.1.injective (Prod.ext this e)))
    · rw [Fintype.prod_sum_type]; simp [wtu]
  · split_ifs
    · exact mul_nonneg (prod_nonneg fun o _ => by split_ifs; exacts [hu _, zero_le_one]) (pot_nonneg (mul_pos htd htm) _ _)
    · exact le_rfl
  · have := partI htd htm htm1 (Equiv.sumProdDistrib (Fin M) (Fin M) (Row (r + 1))).symm hu
      (w := Sum.elim (fun _ => w) fun _ => w') (fun i => by cases i <;> assumption) (Sum.map β β') K hK
    rw [← avg_equiv (Equiv.sumArrowEquivProdArrow _ _ _).symm, avg_prod, Fintype.prod_sum_type] at this
    refine le_trans (le_of_eq rfl) (this.trans_eq ?_)
    simp [card_filter, Fintype.sum_sum_type, -sum_boole]

/-- Runs add up. -/
theorem Stage.sum {Ω J : Type} [Fintype Ω] [Fintype J] [DecidableEq J] {lam : Ω → J → (σ → F) →ₗ[F] F} {t t' : ℝ} (ht' : 0 < t') {I : Type} (S : Finset I)
    {g : (J → Bool) → ℝ} {G C : I → ℝ} {f : I → (J → Bool) → ℝ} (hG : ∀ i ∈ S, 0 ≤ G i) (hg : ∀ c, g c ≤ ∑ i ∈ S, G i * f i c)
    (h : ∀ i ∈ S, Stage lam (f i) t t' first (C i)) : Stage lam g t t' first (∑ i ∈ S, G i * C i) := fun K hK => by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (h i hi K hK) (hG i hi)).trans_eq (by ring))
  simp only [avg_mul_left, mul_sum]
  rw [← avg_sum]
  refine avg_mono fun ω => ?_
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  split_ifs
  · simp only [← mul_assoc, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hg c) (pot_nonneg ht' _ _)
  · simp
end KL.Dist
