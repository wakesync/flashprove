-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/Walk.lean: the walk on the dimension, for any random forms; the squeeze's sums.
The proof of few uses a law for each index; the walk's monotonicity
is among the helpers.
-/
import Theory.Cube.Defs

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cube
open Finset HZ
open scoped Classical

variable {F V U Ω : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup U] [Module F U] [Fintype Ω] [Nonempty Ω] {θ : ℝ}

/-! ## Helpers: the walk's equations -/

theorem walk_zero' (θ : ℝ) (π : ℕ → ℝ) (m : ℕ) : walk θ π 0 m = if m = 0 then 0 else 1 := rfl

theorem walk_ss (θ : ℝ) (π : ℕ → ℝ) (t m : ℕ) : walk θ π (t + 1) (m + 1) =
    max (θ * walk θ π t m) (π (m + 1) * walk θ π t (m + 1) + (1 - π (m + 1)) * (θ * walk θ π t m)) := rfl

theorem walk_at0 (θ : ℝ) (π : ℕ → ℝ) (t : ℕ) : walk θ π t 0 = 0 := by
  cases t with
  | zero => simp [walk]
  | succ t => rfl

theorem pot_nonneg (hθ : 0 < θ) (good : V → Prop) (K : Submodule F V) : 0 ≤ pot θ good K := by
  unfold pot
  split_ifs
  · exact pow_nonneg (inv_nonneg.2 hθ.le) _
  · exact le_rfl

theorem pot_mono (hθ : 0 < θ) {good good' : V → Prop} (h : ∀ x, good x → good' x) (K : Submodule F V) :
    pot θ good K ≤ pot θ good' K := by
  by_cases h1 : ∃ x ∈ K, good x
  · have h2 : ∃ x ∈ K, good' x := let ⟨x, hx, hg⟩ := h1; ⟨x, hx, h x hg⟩
    refine le_of_eq ?_
    rw [pot, pot, if_pos h1, if_pos h2]
  · have h3 : pot θ good K = 0 := by rw [pot, if_neg h1]
    rw [h3]
    exact pot_nonneg hθ good' K

/-- A space with a good word has a dimension. -/
theorem one_le_pot (hθ : 0 < θ) (hθ1 : θ ≤ 1) {good : V → Prop} (h0 : ¬ good 0) {K : Submodule F V} (h : ∃ x ∈ K, good x) :
    1 ≤ θ * pot θ good K := by
  obtain ⟨x, hx, hg⟩ := h
  have hne : x ≠ 0 := fun h' => h0 (h' ▸ hg)
  have hd : Module.finrank F K ≠ 0 := fun h' => by
    rw [Submodule.finrank_eq_zero.1 h', Submodule.mem_bot] at hx
    exact hne hx
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank F K = n + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hd).symm⟩
  have h1 : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hθ1
  rw [pot, if_pos ⟨x, hx, hg⟩, hn, pow_succ', ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
  exact one_le_pow₀ h1

theorem walk_nonneg (hθ : 0 ≤ θ) (π : ℕ → ℝ) (t m : ℕ) : 0 ≤ walk θ π t m := by
  induction t generalizing m with
  | zero =>
    rw [walk_zero']
    split_ifs <;> norm_num
  | succ t ih =>
    cases m with
    | zero => rw [walk_at0]
    | succ m =>
      rw [walk_ss]
      exact le_max_of_le_left (mul_nonneg hθ (ih m))

/-! ## One form -/

/-- A form that is not zero on K: the dimension of K and that of its image both fall by exactly one. -/
theorem drop_one (ρ : V →ₗ[F] U) (μ : U →ₗ[F] F) (K : Submodule F V) (h : ¬ K ≤ LinearMap.ker (μ ∘ₗ ρ)) :
    Module.finrank F (K ⊓ LinearMap.ker (μ ∘ₗ ρ) : Submodule F V) + 1 = Module.finrank F K ∧
    Module.finrank F ((K ⊓ LinearMap.ker (μ ∘ₗ ρ)).map ρ) + 1 = Module.finrank F (K.map ρ) := by
  obtain ⟨y, hyK, hy⟩ := SetLike.not_le_iff_exists.1 h
  have hy' : μ (ρ y) ≠ 0 := fun h0 => hy (LinearMap.mem_ker.2 h0)
  have hρy : ρ y ≠ 0 := fun h0 => hy' (by rw [h0, map_zero])
  obtain ⟨K', hK'⟩ : ∃ K', K' = K ⊓ LinearMap.ker (μ ∘ₗ ρ) := ⟨_, rfl⟩
  rw [← hK']
  have hle : K' ≤ K := hK' ▸ inf_le_left
  have hlt : K' < K := lt_of_le_of_ne hle fun h1 => hy (by
    have h2 : y ∈ K' := h1 ▸ hyK
    rw [hK'] at h2
    exact (Submodule.mem_inf.1 h2).2)
  have hlt' : K'.map ρ < K.map ρ := by
    refine lt_of_le_of_ne (Submodule.map_mono hle) fun h2 => hy' ?_
    have h4 : ρ y ∈ K'.map ρ := h2 ▸ Submodule.mem_map_of_mem hyK
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.1 h4
    rw [hK'] at hz
    rw [← hzy]
    exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 hz).2
  have hup : K.map ρ ≤ K'.map ρ ⊔ Submodule.span F {ρ y} := by
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_sup.2 ⟨ρ (x - (μ (ρ x) / μ (ρ y)) • y), ⟨x - (μ (ρ x) / μ (ρ y)) • y, ?_, rfl⟩,
      (μ (ρ x) / μ (ρ y)) • ρ y, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    · rw [hK']
      refine Submodule.mem_inf.2 ⟨K.sub_mem hx (K.smul_mem _ hyK), ?_⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_smul, map_sub, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hy', sub_self]
    · rw [map_sub, map_smul, sub_add_cancel]
  have h1 := finrank_inf_ker K (μ ∘ₗ ρ)
  rw [← hK'] at h1
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  have h3 := Submodule.finrank_mono hup
  have h4 := Submodule.finrank_add_le_finrank_add_finrank (K'.map ρ) (Submodule.span F {ρ y})
  have h5 := finrank_span_singleton (K := F) hρy
  have h6 := Submodule.finrank_lt_finrank_of_lt hlt'
  constructor <;> omega

/-- One random form that reads the image under ρ. -/
theorem one_step (hθ : 0 < θ) (good : V → Prop) (ρ : V →ₗ[F] U) (hgood : ∀ x, good x → ρ x ≠ 0) (lam : Ω → U →ₗ[F] F)
    (π G : ℕ → ℝ) (hG : ∀ m, 0 ≤ G m) (K : Submodule F V)
    (hstay : (∃ x ∈ K, good x) → share (fun ω => K ≤ LinearMap.ker (lam ω ∘ₗ ρ)) ≤ π (Module.finrank F (K.map ρ))) :
    (avg fun ω => pot θ good (K ⊓ LinearMap.ker (lam ω ∘ₗ ρ)) *
        G (Module.finrank F ((K ⊓ LinearMap.ker (lam ω ∘ₗ ρ)).map ρ))) ≤
      pot θ good K * step θ π G (Module.finrank F (K.map ρ)) := by
  by_cases hK : ∃ x ∈ K, good x
  swap
  · have h0 : ∀ ω, pot θ good (K ⊓ LinearMap.ker (lam ω ∘ₗ ρ)) *
        G (Module.finrank F ((K ⊓ LinearMap.ker (lam ω ∘ₗ ρ)).map ρ)) = 0 := fun ω => by
      rw [pot, if_neg fun ⟨x, hx, hg⟩ => hK ⟨x, (Submodule.mem_inf.1 hx).1, hg⟩, zero_mul]
    have h1 : pot θ good K = 0 := by rw [pot, if_neg hK]
    rw [avg_congr h0, avg_zero, h1, zero_mul]
  obtain ⟨x0, hx0, hg0⟩ := hK
  have hd0 : Module.finrank F (K.map ρ) ≠ 0 := fun h => by
    have h3 : ρ x0 ∈ K.map ρ := Submodule.mem_map_of_mem hx0
    rw [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot] at h3
    exact hgood x0 hg0 h3
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank F (K.map ρ) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hd0).symm⟩
  have hs := hstay ⟨x0, hx0, hg0⟩
  rw [hm] at hs
  rw [hm]
  have hpK : pot θ good K = θ⁻¹ ^ Module.finrank F K := by rw [pot, if_pos ⟨x0, hx0, hg0⟩]
  have hp0 : 0 ≤ pot θ good K := pot_nonneg hθ good K
  obtain ⟨a, ha⟩ : ∃ a, a = θ * G m := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = G (m + 1) := ⟨_, rfl⟩
  have hω : ∀ ω, pot θ good (K ⊓ LinearMap.ker (lam ω ∘ₗ ρ)) * G (Module.finrank F ((K ⊓ LinearMap.ker (lam ω ∘ₗ ρ)).map ρ)) ≤
      pot θ good K * (a + (if K ≤ LinearMap.ker (lam ω ∘ₗ ρ) then (1 : ℝ) else 0) * (b - a)) := fun ω => by
    by_cases hD : K ≤ LinearMap.ker (lam ω ∘ₗ ρ)
    · rw [inf_eq_left.2 hD, if_pos hD, hm, hb]
      apply le_of_eq
      ring
    · rw [if_neg hD, zero_mul, add_zero]
      obtain ⟨h1, h2⟩ := drop_one ρ (lam ω) K hD
      have h2' : Module.finrank F ((K ⊓ LinearMap.ker (lam ω ∘ₗ ρ)).map ρ) = m := by omega
      rw [h2', ha]
      have hpot : pot θ good (K ⊓ LinearMap.ker (lam ω ∘ₗ ρ)) ≤ θ * pot θ good K := by
        rw [hpK]
        unfold pot
        split_ifs
        · refine le_of_eq ?_
          rw [← h1, pow_succ', ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
        · exact mul_nonneg hθ.le (pow_nonneg (inv_nonneg.2 hθ.le) _)
      calc _ ≤ θ * pot θ good K * G m := mul_le_mul_of_nonneg_right hpot (hG m)
        _ = _ := by ring
  refine (avg_mono hω).trans ?_
  rw [← avg_mul_left, avg_add, avg_const, ← avg_mul_right]
  obtain ⟨t, ht⟩ : ∃ t, t = avg (fun ω : Ω => if K ≤ LinearMap.ker (lam ω ∘ₗ ρ) then (1 : ℝ) else 0) := ⟨_, rfl⟩
  rw [← ht]
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact avg_nonneg fun ω => by split_ifs <;> norm_num
  have ht1 : t ≤ π (m + 1) := by
    rw [ht]
    exact hs
  refine mul_le_mul_of_nonneg_left ?_ hp0
  show a + t * (b - a) ≤ max (θ * G m) (π (m + 1) * G (m + 1) + (1 - π (m + 1)) * (θ * G m))
  rw [← ha, ← hb]
  rcases le_total b a with hba | hab
  · refine le_max_of_le_left ?_
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 hba)]
  · refine le_max_of_le_right ?_
    have := mul_le_mul_of_nonneg_right ht1 (sub_nonneg.2 hab)
    nlinarith

/-! ## Many forms -/

theorem iInf_reindex {I : Type} {n : ℕ} (e : I ≃ Fin n) (f : I → Submodule F V) : (⨅ j, f (e.symm j)) = ⨅ i, f i := by
  ext y
  simp only [Submodule.mem_iInf]
  constructor
  · intro hy i
    simpa using hy (e i)
  · intro hy j
    exact hy _

theorem inf_iInf_fin0 (K : Submodule F V) (f : Fin 0 → Submodule F V) : K ⊓ ⨅ i, f i = K :=
  inf_eq_left.2 (le_iInf fun i => Fin.elim0 i)

theorem many_fin (hθ : 0 < θ) (good : V → Prop) (ρ : V →ₗ[F] U) (hgood : ∀ x, good x → ρ x ≠ 0) (π : ℕ → ℝ) (n : ℕ) :
    ∀ (lam : Fin n → Ω → U →ₗ[F] F),
    (∀ i (K : Submodule F V), (∃ x ∈ K, good x) →
      share (fun ω => K ≤ LinearMap.ker (lam i ω ∘ₗ ρ)) ≤ π (Module.finrank F (K.map ρ))) →
    ∀ K : Submodule F V, (avg fun ω : Fin n → Ω => pot θ good (K ⊓ ⨅ i, LinearMap.ker (lam i (ω i) ∘ₗ ρ))) ≤
      pot θ good K * walk θ π n (Module.finrank F (K.map ρ)) := by
  induction n with
  | zero =>
    intro lam _ K
    rw [avg_unique]
    show pot θ good (K ⊓ ⨅ i : Fin 0, LinearMap.ker (lam i ((default : Fin 0 → Ω) i) ∘ₗ ρ)) ≤ _
    rw [inf_iInf_fin0]
    by_cases hK : ∃ x ∈ K, good x
    · obtain ⟨x0, hx0, hg0⟩ := hK
      have hd0 : Module.finrank F (K.map ρ) ≠ 0 := fun h => by
        have h3 : ρ x0 ∈ K.map ρ := Submodule.mem_map_of_mem hx0
        rw [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot] at h3
        exact hgood x0 hg0 h3
      rw [walk_zero', if_neg hd0]
      exact (mul_one _).ge
    · have h1 : pot θ good K = 0 := by rw [pot, if_neg hK]
      rw [h1, zero_mul]
  | succ n ih =>
    intro lam hstay K
    rw [avg_cons]
    have e : ∀ (x : Ω) (w : Fin n → Ω), K ⊓ ⨅ i, LinearMap.ker (lam i ((Fin.cons x w : Fin (n + 1) → Ω) i) ∘ₗ ρ) =
        (K ⊓ LinearMap.ker (lam 0 x ∘ₗ ρ)) ⊓ ⨅ i : Fin n, LinearMap.ker (lam i.succ (w i) ∘ₗ ρ) := fun x w => by
      ext y
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    have step1 : ∀ x : Ω, (avg fun w : Fin n → Ω => pot θ good (K ⊓ ⨅ i, LinearMap.ker (lam i ((Fin.cons x w : Fin (n + 1) → Ω) i) ∘ₗ ρ))) ≤
        pot θ good (K ⊓ LinearMap.ker (lam 0 x ∘ₗ ρ)) *
          walk θ π n (Module.finrank F ((K ⊓ LinearMap.ker (lam 0 x ∘ₗ ρ)).map ρ)) := fun x => by
      calc _ = avg fun w : Fin n → Ω => pot θ good ((K ⊓ LinearMap.ker (lam 0 x ∘ₗ ρ)) ⊓
              ⨅ i : Fin n, LinearMap.ker (lam i.succ (w i) ∘ₗ ρ)) := avg_congr fun w => by rw [e x w]
        _ ≤ _ := ih (fun i => lam i.succ) (fun i K hK => hstay i.succ K hK) _
    refine (avg_mono step1).trans ?_
    exact one_step hθ good ρ hgood (lam 0) π (walk θ π n) (fun m => walk_nonneg hθ.le π n m) K (hstay 0 K)

/-- Independent forms, one for each index. -/
theorem many_steps (hθ : 0 < θ) (good : V → Prop) (ρ : V →ₗ[F] U) (hgood : ∀ x, good x → ρ x ≠ 0) {I : Type} [Fintype I]
    [DecidableEq I] (lam : I → Ω → U →ₗ[F] F) (π : ℕ → ℝ)
    (hstay : ∀ i (K : Submodule F V), (∃ x ∈ K, good x) →
      share (fun ω => K ≤ LinearMap.ker (lam i ω ∘ₗ ρ)) ≤ π (Module.finrank F (K.map ρ))) (K : Submodule F V) :
    (avg fun ω : I → Ω => pot θ good (K ⊓ ⨅ i, LinearMap.ker (lam i (ω i) ∘ₗ ρ))) ≤
      pot θ good K * walk θ π (Fintype.card I) (Module.finrank F (K.map ρ)) := by
  have e := Fintype.equivFin I
  have h1 := many_fin hθ good ρ hgood π (Fintype.card I) (fun j => lam (e.symm j)) (fun j K hK => hstay _ K hK) K
  refine le_trans (le_of_eq ?_) h1
  rw [← avg_equiv (e.arrowCongr (Equiv.refl Ω))]
  refine avg_congr fun ω => ?_
  exact congrArg (fun A => pot θ good (K ⊓ A)) (iInf_reindex e (fun i => LinearMap.ker (lam i (ω i) ∘ₗ ρ))).symm

theorem chain_fin (hθ : 0 < θ) (good : V → Prop) (n : ℕ) : ∀ (cut : Fin n → Ω → Submodule F V) (g : Fin n → ℝ), (∀ i, 0 ≤ g i) →
    (∀ i (K : Submodule F V), (avg fun ω => pot θ good (K ⊓ cut i ω)) ≤ pot θ good K * g i) →
    ∀ K : Submodule F V, (avg fun ω : Fin n → Ω => pot θ good (K ⊓ ⨅ i, cut i (ω i))) ≤ pot θ good K * ∏ i, g i := by
  induction n with
  | zero =>
    intro cut g _ _ K
    rw [avg_unique]
    show pot θ good (K ⊓ ⨅ i : Fin 0, cut i ((default : Fin 0 → Ω) i)) ≤ _
    rw [inf_iInf_fin0, Fin.prod_univ_zero]
    exact (mul_one _).ge
  | succ n ih =>
    intro cut g hg h K
    rw [avg_cons, Fin.prod_univ_succ]
    have e : ∀ (x : Ω) (w : Fin n → Ω), K ⊓ ⨅ i, cut i ((Fin.cons x w : Fin (n + 1) → Ω) i) =
        (K ⊓ cut 0 x) ⊓ ⨅ i : Fin n, cut i.succ (w i) := fun x w => by
      ext y
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    have h1 : ∀ x : Ω, (avg fun w : Fin n → Ω => pot θ good (K ⊓ ⨅ i, cut i ((Fin.cons x w : Fin (n + 1) → Ω) i))) ≤
        pot θ good (K ⊓ cut 0 x) * ∏ i : Fin n, g i.succ := fun x => by
      calc _ = avg fun w : Fin n → Ω => pot θ good ((K ⊓ cut 0 x) ⊓ ⨅ i : Fin n, cut i.succ (w i)) :=
            avg_congr fun w => by rw [e x w]
        _ ≤ _ := ih (fun i => cut i.succ) (fun i => g i.succ) (fun i => hg _) (fun i K => h i.succ K) _
    refine (avg_mono h1).trans ?_
    rw [← avg_mul_right]
    calc _ ≤ pot θ good K * g 0 * ∏ i : Fin n, g i.succ :=
          mul_le_mul_of_nonneg_right (h 0 K) (prod_nonneg fun i _ => hg _)
      _ = _ := by ring

/-- Independent cuts multiply. -/
theorem chain (hθ : 0 < θ) (good : V → Prop) {I : Type} [Fintype I] [DecidableEq I] (cut : I → Ω → Submodule F V) (g : I → ℝ)
    (hg : ∀ i, 0 ≤ g i) (h : ∀ i (K : Submodule F V), (avg fun ω => pot θ good (K ⊓ cut i ω)) ≤ pot θ good K * g i)
    (K : Submodule F V) : (avg fun ω : I → Ω => pot θ good (K ⊓ ⨅ i, cut i (ω i))) ≤ pot θ good K * ∏ i, g i := by
  have e := Fintype.equivFin I
  have h1 := chain_fin hθ good (Fintype.card I) (fun j => cut (e.symm j)) (fun j => g (e.symm j)) (fun j => hg _)
    (fun j K => h _ K) K
  rw [Equiv.prod_comp e.symm g] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← avg_equiv (e.arrowCongr (Equiv.refl Ω))]
  refine avg_congr fun ω => ?_
  exact congrArg (fun A => pot θ good (K ⊓ A)) (iInf_reindex e (fun i => cut i (ω i))).symm

/-! ## A form with a law for each index -/

section Few
variable {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ]

/-- The form with letters m, index j read through its own law φ j. -/
def formJ (φ : J → Λ → F) (m : J → Λ) : (J → F) →ₗ[F] F := ∑ j, φ j (m j) • LinearMap.proj j

theorem formJ_apply (φ : J → Λ → F) (m : J → Λ) (x : J → F) : formJ φ m x = ∑ j, φ j (m j) * x j := by
  simp [formJ, LinearMap.sum_apply]

theorem few_aux [Nonempty Λ] (φ : J → Λ → F) {q : ℝ} (hq : 0 ≤ q)
    (hφ : ∀ j a, (#{l | φ j l = a} : ℝ) ≤ q * Fintype.card Λ) (m : ℕ) :
    ∀ A : Submodule F (J → F), m ≤ Module.finrank F A → share (fun l : J → Λ => A ≤ LinearMap.ker (formJ φ l)) ≤ q ^ m := by
  induction m with
  | zero =>
    intro A _
    rw [pow_zero]
    have h := avg_mono (f := fun l : J → Λ => if A ≤ LinearMap.ker (formJ φ l) then (1 : ℝ) else 0) (g := fun _ => (1 : ℝ))
      (fun l => by
        show (if A ≤ LinearMap.ker (formJ φ l) then (1 : ℝ) else 0) ≤ 1
        split_ifs <;> norm_num)
    exact h.trans (le_of_eq (avg_const 1))
  | succ m ih =>
    intro A hm
    obtain ⟨x, hxA, j0, hx⟩ : ∃ x ∈ A, ∃ j0, x j0 ≠ 0 := by
      by_contra hno
      push Not at hno
      have h1 : A = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        funext j
        exact hno x hx j
      rw [h1, finrank_bot] at hm
      omega
    obtain ⟨A', hA'⟩ : ∃ A', A' = A ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : J => F) j0) := ⟨_, rfl⟩
    have hdim : m ≤ Module.finrank F A' := by
      have h1 := finrank_inf_ker A (LinearMap.proj (R := F) (φ := fun _ : J => F) j0)
      rw [← hA'] at h1
      omega
    have ih' := ih A' hdim
    have hoff : ∀ (a : Λ) (r : {j // j ≠ j0} → Λ) (a' : Λ), A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a, r))) →
        A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a', r))) := fun a r a' h y hy => by
      have h1 := LinearMap.mem_ker.1 (h hy)
      have hy0 : y j0 = 0 := by
        rw [hA'] at hy
        exact hy.2
      rw [LinearMap.mem_ker, formJ_apply]
      rw [formJ_apply] at h1
      rw [← h1]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = j0
      · rw [hj, hy0, mul_zero, mul_zero]
      · simp [Equiv.piSplitAt, hj]
    obtain ⟨a0⟩ := ‹Nonempty Λ›
    have hA'le : A' ≤ A := hA' ▸ inf_le_left
    have hsplit : share (fun l : J → Λ => A ≤ LinearMap.ker (formJ φ l)) =
        avg fun r : {j // j ≠ j0} → Λ => avg fun a : Λ =>
          if A ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a, r))) then (1 : ℝ) else 0 := by
      have h1 : share (fun l : J → Λ => A ≤ LinearMap.ker (formJ φ l)) =
          avg fun z : Λ × ({j // j ≠ j0} → Λ) => if A ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm z)) then (1 : ℝ) else 0 :=
        (avg_equiv (Equiv.piSplitAt j0 fun _ => Λ).symm _).symm
      rw [h1, avg_prod, avg_swap]
    have hsplit' : share (fun l : J → Λ => A' ≤ LinearMap.ker (formJ φ l)) =
        avg fun r : {j // j ≠ j0} → Λ => if A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a0, r))) then (1 : ℝ) else 0 := by
      have h1 : share (fun l : J → Λ => A' ≤ LinearMap.ker (formJ φ l)) =
          avg fun z : Λ × ({j // j ≠ j0} → Λ) => if A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm z)) then (1 : ℝ) else 0 :=
        (avg_equiv (Equiv.piSplitAt j0 fun _ => Λ).symm _).symm
      rw [h1, avg_prod, avg_swap]
      refine avg_congr fun r => ?_
      have h2 : ∀ a : Λ, (if A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a, r))) then (1 : ℝ) else 0) =
          if A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a0, r))) then (1 : ℝ) else 0 := fun a => by
        by_cases h : A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a, r)))
        · rw [if_pos h, if_pos (hoff a r a0 h)]
        · rw [if_neg h, if_neg fun h' => h (hoff a0 r a h')]
      rw [avg_congr h2]
      exact avg_const _
    rw [hsplit]
    have hcard : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
    have hval : ∀ z : Λ × ({j // j ≠ j0} → Λ), formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm z) x =
        φ j0 z.1 * x j0 + ∑ j ∈ (univ.erase j0).attach, φ j.1 (z.2 ⟨j.1, (mem_erase.1 j.2).1⟩) * x j := fun z => by
      rw [formJ_apply, ← add_sum_erase univ _ (mem_univ j0), ← sum_attach (univ.erase j0)]
      congr 1
      · simp [Equiv.piSplitAt]
      · refine sum_congr rfl fun j _ => ?_
        have := (mem_erase.1 j.2).1
        simp [Equiv.piSplitAt, this]
    have hr : ∀ r : {j // j ≠ j0} → Λ, (avg fun a : Λ =>
        if A ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a, r))) then (1 : ℝ) else 0) ≤
        q * if A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a0, r))) then (1 : ℝ) else 0 := fun r => by
      by_cases h : A' ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a0, r)))
      · rw [if_pos h, mul_one]
        show (∑ a, _) / _ ≤ q
        rw [sum_boole, div_le_iff₀ hcard]
        refine le_trans ?_ (hφ j0 (-(∑ j ∈ (univ.erase j0).attach, φ j.1 (r ⟨j.1, (mem_erase.1 j.2).1⟩) * x j) / x j0))
        refine Nat.cast_le.2 (card_le_card fun a ha => ?_)
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        have h2 := LinearMap.mem_ker.1 (ha hxA)
        rw [hval] at h2
        rw [eq_div_iff hx]
        linear_combination h2
      · rw [if_neg h, mul_zero]
        have h2 : ∀ a : Λ, (if A ≤ LinearMap.ker (formJ φ ((Equiv.piSplitAt j0 fun _ => Λ).symm (a, r))) then (1 : ℝ) else 0) = 0 := fun a =>
          if_neg fun h' => h (hoff a r a0 (hA'le.trans h'))
        rw [avg_congr h2, avg_zero]
    refine (avg_mono hr).trans ?_
    rw [← avg_mul_left, ← hsplit', pow_succ, mul_comm (q ^ m)]
    exact mul_le_mul_of_nonneg_left ih' hq

end Few

/-- A form with independent coefficients, each by its own law, vanishes on m dimensions with chance q^m. -/
theorem few {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ] (φ : J → Λ → F) {q : ℝ} (hq : 0 ≤ q)
    (hφ : ∀ j a, (#{l | φ j l = a} : ℝ) ≤ q * Fintype.card Λ) (A : Submodule F (J → F)) :
    share (fun l : J → Λ => ∀ y ∈ A, ∑ j, φ j (l j) * y j = 0) ≤ q ^ Module.finrank F A := by
  have h := few_aux φ hq hφ (Module.finrank F A) A le_rfl
  refine le_trans (le_of_eq ?_) h
  unfold share
  refine avg_congr fun l => ?_
  have e : (∀ y ∈ A, ∑ j, φ j (l j) * y j = 0) ↔ A ≤ LinearMap.ker (formJ φ l) := by
    constructor
    · intro h y hy
      rw [LinearMap.mem_ker, formJ_apply]
      exact h y hy
    · intro h y hy
      have := LinearMap.mem_ker.1 (h hy)
      rwa [formJ_apply] at this
  by_cases hc : A ≤ LinearMap.ker (formJ φ l)
  · rw [if_pos (e.2 hc), if_pos hc]
  · rw [if_neg (fun h' => hc (e.1 h')), if_neg hc]

/-! ## The squeeze's sums, block by block -/

section Sq
variable {J B Λ : Type} [Fintype J] [DecidableEq J] [DecidableEq B] [Fintype Λ]

/-- The first sums of the block b; the others set to 0. -/
def mask (blk : J → B) (b : B) : (J → F) →ₗ[F] (J → F) :=
  LinearMap.pi fun o => if blk o = b then LinearMap.proj o else 0

theorem mask_apply (blk : J → B) (b : B) (y : J → F) (o : J) : mask blk b y o = if blk o = b then y o else 0 := by
  unfold mask
  rw [LinearMap.pi_apply]
  split_ifs <;> simp

/-- The words that pass the v sums of block b, with letters l. -/
def cutB (φ : Λ → F) (Z : V →ₗ[F] (J → F)) (blk : J → B) {v : ℕ} (l : J → Fin v → Λ) (b : B) : Submodule F V :=
  ⨅ k, LinearMap.ker (formJ (fun _ => φ) (fun o => l o k) ∘ₗ (mask blk b ∘ₗ Z))

theorem sumB_eq (φ : Λ → F) (Z : V →ₗ[F] (J → F)) (blk : J → B) (b : B) (m : J → Λ) (x : V) :
    (formJ (fun _ => φ) m ∘ₗ (mask blk b ∘ₗ Z)) x = ∑ o, (if blk o = b then Z x o * φ (m o) else 0) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, formJ_apply]
  refine sum_congr rfl fun o _ => ?_
  rw [mask_apply]
  split_ifs <;> ring

theorem mem_cutB (φ : Λ → F) (Z : V →ₗ[F] (J → F)) (blk : J → B) {v : ℕ} (l : J → Fin v → Λ) (b : B) (x : V) :
    x ∈ cutB φ Z blk l b ↔ ∀ k, ∑ o, (if blk o = b then Z x o * φ (l o k) else 0) = 0 := by
  simp only [cutB, Submodule.mem_iInf, LinearMap.mem_ker, sumB_eq]

theorem cutB_congr (φ : Λ → F) (Z : V →ₗ[F] (J → F)) (blk : J → B) {v : ℕ} (l l' : J → Fin v → Λ) (b : B)
    (h : ∀ o k, blk o = b → l o k = l' o k) : cutB φ Z blk l b = cutB φ Z blk l' b := by
  ext x
  rw [mem_cutB, mem_cutB]
  have hs : ∀ k, ∑ o, (if blk o = b then Z x o * φ (l o k) else 0) = ∑ o, (if blk o = b then Z x o * φ (l' o k) else 0) :=
    fun k => sum_congr rfl fun o _ => by
      by_cases hb : blk o = b
      · rw [if_pos hb, if_pos hb, h o k hb]
      · rw [if_neg hb, if_neg hb]
  simp only [hs]

/-- Letters on the places of the blocks of T, extended by c0. -/
def extT (blk : J → B) (T : Finset B) (c0 : Λ) {v : ℕ} (a : {p : J × Fin v // blk p.1 ∈ T} → Λ) : J → Fin v → Λ :=
  fun o k => if hb : blk o ∈ T then a ⟨(o, k), hb⟩ else c0

/-- A place of a block of T, with its block. -/
def pickT (blk : J → B) (T : Finset B) {v : ℕ} (p : {p : J × Fin v // blk p.1 ∈ T}) : ↥T × J × Fin v :=
  (⟨blk p.1.1, p.2⟩, p.1.1, p.1.2)

theorem pickT_injective (blk : J → B) (T : Finset B) {v : ℕ} : Function.Injective (pickT (v := v) blk T) := fun p p' h => by
  simp only [pickT, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.2.1 h.2.2)

/-- The blocks of T read disjoint letters: one draw of all letters is as good as a draw for each block. -/
theorem spread [Nonempty Λ] (φ : Λ → F) (Z : V →ₗ[F] (J → F)) (blk : J → B) (T : Finset B) (v : ℕ)
    (Ψ : (↥T → Submodule F V) → ℝ) :
    (avg fun l : J → Fin v → Λ => Ψ fun b => cutB φ Z blk l b.1) =
      avg fun ω : ↥T → J → Fin v → Λ => Ψ fun b => cutB φ Z blk (ω b) b.1 := by
  obtain ⟨c0⟩ := ‹Nonempty Λ›
  have h1 : (avg fun l : J → Fin v → Λ => Ψ fun b => cutB φ Z blk l b.1) =
      avg fun a : {p : J × Fin v // blk p.1 ∈ T} → Λ => Ψ fun b => cutB φ Z blk (extT blk T c0 a) b.1 := by
    rw [← avg_equiv (Equiv.curry J (Fin v) Λ),
      ← avg_comp (Subtype.val : {p : J × Fin v // blk p.1 ∈ T} → J × Fin v) Subtype.val_injective]
    refine avg_congr fun r => ?_
    congr 1
    funext b
    refine cutB_congr φ Z blk _ _ b.1 fun o k hb => ?_
    have hb' : blk o ∈ T := hb ▸ b.2
    have e : extT blk T c0 (r ∘ Subtype.val) o k = r (o, k) := by simp [extT, hb']
    rw [e]
    rfl
  have h2 : (avg fun ω : ↥T → J → Fin v → Λ => Ψ fun b => cutB φ Z blk (ω b) b.1) =
      avg fun a : {p : J × Fin v // blk p.1 ∈ T} → Λ => Ψ fun b => cutB φ Z blk (extT blk T c0 a) b.1 := by
    rw [← avg_equiv ((Equiv.curry ↥T (J × Fin v) Λ).trans (Equiv.arrowCongr (Equiv.refl ↥T) (Equiv.curry J (Fin v) Λ))),
      ← avg_comp (pickT blk T) (pickT_injective blk T)]
    refine avg_congr fun r => ?_
    congr 1
    funext b
    refine cutB_congr φ Z blk _ _ b.1 fun o k hb => ?_
    have hb' : blk o ∈ T := hb ▸ b.2
    have e : extT blk T c0 (r ∘ pickT blk T) o k = r (⟨blk o, hb'⟩, o, k) := by simp [extT, hb', pickT]
    rw [e]
    have hbb : (⟨blk o, hb'⟩ : ↥T) = b := Subtype.ext hb
    rw [hbb]
    rfl
  rw [h1, h2]

end Sq

end Cube
