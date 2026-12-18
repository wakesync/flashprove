-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Rows.lean: a sum over which rows are in Z, row by row; one label bit and the total.
-/
import Theory.Cube2.Defs
import Theory.Cube.Stage

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cube2
open Finset HZ Cube
open scoped Classical

variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {td tm u : ℝ} {r : ℕ}

/-- A space's worth: td^-dim while it holds a word with no zero, times tm^-dim of its image on T. -/
noncomputable def val (td tm : ℝ) (T : Finset σ) (K : Submodule F (σ → F)) : ℝ :=
  pot td Full K * tm⁻¹ ^ Module.finrank F (K.map (res (F := F) T))

/-- K after the rows outside Z; c tells the rows in Z. -/
noncomputable def kept {I : Type} (lam : I → (σ → F) →ₗ[F] F) (c : I → Bool) (K : Submodule F (σ → F)) : Submodule F (σ → F) :=
  K ⊓ ⨅ i, if c i = true then ⊤ else LinearMap.ker (lam i)

/-- No row of Z vanishes on K. -/
def Live {I : Type} (lam : I → (σ → F) →ₗ[F] F) (c : I → Bool) (K : Submodule F (σ → F)) : Prop :=
  ∀ i, c i = true → ¬ K ≤ LinearMap.ker (lam i)

/-- u^|Z|. -/
noncomputable def wtu {I : Type} [Fintype I] (u : ℝ) (c : I → Bool) : ℝ := ∏ i, if c i = true then u else 1

/-- The sum over Z; unless g, some row is in Z. -/
noncomputable def sumZ {I : Type} [Fintype I] [DecidableEq I] (td tm u : ℝ) (T : Finset σ) (g : Bool)
    (lam : I → (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)) : ℝ :=
  ∑ c : I → Bool, if (g = true ∨ ∃ i, c i = true) ∧ Live lam c (kept lam c K) then wtu u c * val td tm T (kept lam c K) else 0

theorem val_nonneg (htd : 0 < td) (htm : 0 < tm) (T : Finset σ) (K : Submodule F (σ → F)) : 0 ≤ val td tm T K :=
  mul_nonneg (pot_nonneg htd _ _) (pow_nonneg (inv_nonneg.2 htm.le) _)

theorem wtu_nonneg {I : Type} [Fintype I] (hu : 0 ≤ u) (c : I → Bool) : 0 ≤ wtu u c :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

theorem kept_le {I : Type} (lam : I → (σ → F) →ₗ[F] F) (c : I → Bool) (K : Submodule F (σ → F)) : kept lam c K ≤ K := inf_le_left

theorem mem_kept {I : Type} (lam : I → (σ → F) →ₗ[F] F) (c : I → Bool) (K : Submodule F (σ → F)) (x : σ → F) :
    x ∈ kept lam c K ↔ x ∈ K ∧ ∀ i, c i = false → lam i x = 0 := by
  unfold kept
  rw [Submodule.mem_inf, Submodule.mem_iInf]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  cases h : c i <;> simp

theorem sumZ_equiv {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (e : I ≃ J) (T : Finset σ) (g : Bool)
    (lam : J → (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)) :
    sumZ td tm u T g (fun i => lam (e i)) K = sumZ td tm u T g lam K := by
  unfold sumZ
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun c => ?_
  have hc : ∀ i, (Equiv.arrowCongr e (Equiv.refl Bool)) c (e i) = c i := fun i => by simp
  have h1 : kept (fun i => lam (e i)) c K = kept lam ((Equiv.arrowCongr e (Equiv.refl Bool)) c) K := by
    ext x
    rw [mem_kept, mem_kept]
    refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h i hi => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      exact h i (by rwa [hc] at hj)
    · exact h (e i) (by rwa [hc])
  have h2 : wtu u c = wtu u ((Equiv.arrowCongr e (Equiv.refl Bool)) c) := by
    unfold wtu
    refine Fintype.prod_equiv e _ _ fun i => ?_
    rw [hc]
  have h3 : ((g = true ∨ ∃ i, c i = true) ∧ Live (fun i => lam (e i)) c (kept (fun i => lam (e i)) c K)) ↔
      ((g = true ∨ ∃ j, (Equiv.arrowCongr e (Equiv.refl Bool)) c j = true) ∧
        Live lam ((Equiv.arrowCongr e (Equiv.refl Bool)) c) (kept lam ((Equiv.arrowCongr e (Equiv.refl Bool)) c) K)) := by
    rw [h1]
    refine and_congr (or_congr Iff.rfl ⟨fun ⟨i, hi⟩ => ⟨e i, by rwa [hc]⟩, fun ⟨j, hj⟩ => ?_⟩) ⟨fun h j hj => ?_, fun h i hi => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      exact ⟨i, by rwa [hc] at hj⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      exact h i (by rwa [hc] at hj)
    · exact h (e i) (by rwa [hc])
  rw [h2, h1] at *
  exact if_congr h3 rfl rfl

/-- Choices on Option I. -/
def optE (I : Type) : Bool × (I → Bool) ≃ (Option I → Bool) where
  toFun p := fun o => o.elim p.1 p.2
  invFun c := (c none, fun i => c (some i))
  left_inv _ := rfl
  right_inv c := funext fun o => by cases o <;> rfl

/-- **One row more**, the first of all. -/
theorem sumZ_option {I : Type} [Fintype I] [DecidableEq I] (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) (T : Finset σ) (g : Bool)
    (lam : Option I → (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)) :
    sumZ td tm u T g lam K ≤ (if K ≤ LinearMap.ker (lam none) then 0 else u * sumZ td tm u T true (fun i => lam (some i)) K) +
      sumZ td tm u T g (fun i => lam (some i)) (K ⊓ LinearMap.ker (lam none)) := by
  have hW : ∀ (b : Bool) (c : I → Bool), wtu u (optE I (b, c)) = (if b = true then u else 1) * wtu u c := fun b c => by
    unfold wtu
    rw [Fintype.prod_option]
    rfl
  have hK1 : ∀ c : I → Bool, kept lam (optE I (true, c)) K = kept (fun i => lam (some i)) c K := fun c => by
    ext x
    rw [mem_kept, mem_kept]
    refine and_congr_right fun _ => ⟨fun h i hi => h (some i) hi, fun h o ho => ?_⟩
    cases o with
    | none => simp [optE] at ho
    | some i => exact h i ho
  have hK0 : ∀ c : I → Bool, kept lam (optE I (false, c)) K = kept (fun i => lam (some i)) c (K ⊓ LinearMap.ker (lam none)) := fun c => by
    ext x
    rw [mem_kept, mem_kept, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, h none rfl⟩, fun i hi => h (some i) hi⟩
    · rintro ⟨⟨hx, h0⟩, h⟩
      refine ⟨hx, fun o ho => ?_⟩
      cases o with
      | none => exact h0
      | some i => exact h i ho
  unfold sumZ
  rw [← (optE I).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  refine add_le_add ?_ (le_of_eq (sum_congr rfl fun c _ => ?_))
  · by_cases hK : K ≤ LinearMap.ker (lam none)
    · rw [if_pos hK]
      refine le_of_eq (sum_eq_zero fun c _ => if_neg fun h => ?_)
      exact h.2 none rfl ((kept_le _ _ _).trans hK)
    · rw [if_neg hK, mul_sum]
      refine sum_le_sum fun c _ => ?_
      rw [hW, if_pos rfl, hK1]
      split_ifs with h1 h2 h2
      · exact le_of_eq (by ring)
      · exact absurd ⟨Or.inl rfl, fun i hi => h1.2 (some i) hi⟩ h2
      · exact mul_nonneg hu (mul_nonneg (wtu_nonneg hu c) (val_nonneg htd htm _ _))
      · rw [mul_zero]
  · rw [hW, if_neg (show ¬ (false = true) by simp), one_mul, hK0]
    refine if_congr (and_congr (or_congr Iff.rfl ⟨fun ⟨o, ho⟩ => ?_, fun ⟨i, hi⟩ => ⟨some i, hi⟩⟩)
      ⟨fun h i hi => h (some i) hi, fun h o ho => ?_⟩) rfl rfl
    · cases o with
      | none => simp [optE] at ho
      | some i => exact ⟨i, ho⟩
    · cases o with
      | none => simp [optE] at ho
      | some i => exact h i ho

theorem sumZ_succ (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) (T : Finset σ) (g : Bool) {n : ℕ}
    (lam : Fin (n + 1) → (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)) :
    sumZ td tm u T g lam K ≤ (if K ≤ LinearMap.ker (lam 0) then 0 else u * sumZ td tm u T true (fun i : Fin n => lam i.succ) K) +
      sumZ td tm u T g (fun i : Fin n => lam i.succ) (K ⊓ LinearMap.ker (lam 0)) := by
  have h := sumZ_option htd htm hu T g (fun o => lam ((finSuccEquiv n).symm o)) K
  rw [sumZ_equiv (finSuccEquiv n).symm T g lam K] at h
  simpa using h

/-- No word without zeros: nothing is left. -/
theorem sumZ_dead {I : Type} [Fintype I] [DecidableEq I] (T : Finset σ) (g : Bool) (lam : I → (σ → F) →ₗ[F] F)
    {K : Submodule F (σ → F)} (hK : ¬ ∃ x ∈ K, Full x) : sumZ td tm u T g lam K = 0 :=
  sum_eq_zero fun c _ => by
    have : val td tm T (kept lam c K) = 0 := by
      unfold val pot
      rw [if_neg fun ⟨x, hx, hf⟩ => hK ⟨x, kept_le _ _ _ hx, hf⟩, zero_mul]
    rw [this, mul_zero, ite_self]

theorem pot_dead {K : Submodule F (σ → F)} (hK : ¬ ∃ x ∈ K, Full x) : pot td Full K = 0 := if_neg hK

/-- A drop costs td. -/
theorem pot_drop (htd : 0 < td) (lam : (σ → F) →ₗ[F] F) {K : Submodule F (σ → F)} (h : ¬ K ≤ LinearMap.ker lam) :
    pot td Full (K ⊓ LinearMap.ker lam) ≤ td * pot td Full K := by
  obtain ⟨h1, -⟩ := drop_one LinearMap.id lam K (by simpa using h)
  rw [LinearMap.comp_id] at h1
  by_cases hg : ∃ x ∈ K ⊓ LinearMap.ker lam, Full x
  · have hg' : ∃ x ∈ K, Full x := let ⟨x, hx, hf⟩ := hg; ⟨x, (Submodule.mem_inf.1 hx).1, hf⟩
    rw [pot, pot, if_pos hg, if_pos hg', ← h1, pow_succ', ← mul_assoc, mul_inv_cancel₀ htd.ne', one_mul]
  · rw [pot_dead hg]
    exact mul_nonneg htd.le (pot_nonneg htd _ _)

/-- **The tail**: any rows. -/
theorem sumZ_tail (htd : 0 < td) (htm : 0 < tm) (htm1 : tm ≤ 1) (hu : 0 ≤ u) (T : Finset σ) (n : ℕ) :
    ∀ (g : Bool) (lam : Fin n → (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)),
      sumZ td tm u T g lam K ≤ max 1 (u + td) ^ n * tm⁻¹ ^ #T * pot td Full K := by
  have hi1 : 1 ≤ tm⁻¹ := (one_le_inv₀ htm).2 htm1
  induction n with
  | zero =>
    intro g lam K
    unfold sumZ
    rw [Fintype.sum_unique]
    have hk : ∀ c : Fin 0 → Bool, kept lam c K = K := fun c => by
      ext x
      rw [mem_kept]
      exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩
    have hw : ∀ c : Fin 0 → Bool, wtu u c = 1 := fun c => by simp [wtu]
    have hv : val td tm T K ≤ tm⁻¹ ^ #T * pot td Full K := by
      unfold val
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi1 ?_) (pot_nonneg htd _ _)
      calc Module.finrank F (K.map (res (F := F) T)) ≤ Module.finrank F (T → F) := Submodule.finrank_le _
        _ = #T := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rw [pow_zero, one_mul, hk, hw, one_mul]
    split_ifs
    · exact hv
    · exact (val_nonneg htd htm T K).trans hv
  | succ n ih =>
    intro g lam K
    set B := max 1 (u + td) ^ n * tm⁻¹ ^ #T with hB
    have hB0 : 0 ≤ B := by positivity
    have hp := pot_nonneg htd (Full : (σ → F) → Prop) K
    refine (sumZ_succ htd htm hu T g lam K).trans ?_
    have e : max 1 (u + td) ^ (n + 1) * tm⁻¹ ^ #T * pot td Full K = max 1 (u + td) * (B * pot td Full K) := by
      rw [hB, pow_succ]; ring
    rw [e]
    by_cases hK : K ≤ LinearMap.ker (lam 0)
    · rw [if_pos hK, zero_add, inf_eq_left.2 hK]
      exact (ih g _ K).trans (le_mul_of_one_le_left (mul_nonneg hB0 hp) (le_max_left _ _))
    · rw [if_neg hK]
      have h1 := mul_le_mul_of_nonneg_left (ih true (fun i : Fin n => lam i.succ) K) hu
      have h2 := (ih g (fun i : Fin n => lam i.succ) (K ⊓ LinearMap.ker (lam 0))).trans
        (mul_le_mul_of_nonneg_left (pot_drop htd (lam 0) hK) hB0)
      calc _ ≤ u * (B * pot td Full K) + B * (td * pot td Full K) := add_le_add h1 h2
        _ = (u + td) * (B * pot td Full K) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hB0 hp)

/-! ## One label bit -/

/-- The step as a mix: idle rows have share a, rows of one place b. -/
theorem mix {e k u A X1 x a b lo : ℝ} (ha : e ≤ a) (ha' : a ≤ lo) (hb : b = k * e) :
    a * X1 + b * (u * A) + (1 - a - b) * x ≤ e * X1 + u * k * e * A + (1 - (k + 1) * e) * x + (lo - e) * max (X1 - x) 0 := by
  subst hb
  have h1 : (a - e) * (X1 - x) ≤ (lo - e) * max (X1 - x) 0 := by
    calc (a - e) * (X1 - x) ≤ (a - e) * max (X1 - x) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
  linarith [h1, mul_comm k e]

/-- Rows of one place. -/
theorem share_lone {X : Type} [Fintype X] [DecidableEq X] :
    share (fun c : X → Bool => #{j | c j = true} = 1) = Fintype.card X * (1 / 2) ^ Fintype.card X := by
  rw [share_eq, Fintype.card_fun, Fintype.card_bool]
  have h : ∀ S : Finset (X → Bool), (∀ c, c ∈ S ↔ #{j | c j = true} = 1) → #S = Fintype.card X := fun S hS => by
    rw [← card_univ (α := X)]
    refine (card_bij (fun j _ => fun i => decide (i = j)) (fun j _ => ?_) (fun i _ j _ h => ?_) fun c hc => ?_).symm
    · rw [hS]
      simp only [decide_eq_true_eq]
      rw [card_eq_one]
      exact ⟨j, by ext i; simp⟩
    · have := congrFun h i
      simpa using this
    · obtain ⟨j, hj⟩ := card_eq_one.1 ((hS c).1 hc)
      refine ⟨j, mem_univ _, funext fun i => ?_⟩
      have : (c i = true) ↔ i = j := by
        simpa using Finset.ext_iff.1 hj i
      cases hci : c i
      · simp only [decide_eq_false_iff_not]
        exact fun h => by rw [this.2 h] at hci; cases hci
      · simp only [decide_eq_true_eq]
        exact this.1 hci
  rw [h _ fun c => by simp]
  push_cast
  rw [one_div, inv_pow]
  rfl

theorem share_pair {α : Type} [Fintype α] [Nonempty α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ a, p a → ¬ q a) (x y z : ℝ) :
    (avg fun a => if p a then x else if q a then y else z) = share p * x + share q * y + (1 - share p - share q) * z := by
  have h : ∀ a, (if p a then x else if q a then y else z) =
      (if p a then (1 : ℝ) else 0) * x + ((if q a then (1 : ℝ) else 0) * y + (z + ((if p a then (1 : ℝ) else 0) * (-z) + (if q a then (1 : ℝ) else 0) * (-z)))) := fun a => by
    by_cases hp : p a
    · simp [hp, hpq a hp]
    · by_cases hq : q a <;> simp [hp, hq]
  have e : ∀ (p : α → Prop) [DecidablePred p], share p = avg (fun a => if p a then (1 : ℝ) else 0) := fun p _ => by
    unfold share
    exact avg_congr fun a => by by_cases h : p a <;> simp [h]
  rw [avg_congr h, avg_add, avg_add, avg_add, avg_add, ← avg_mul_right, ← avg_mul_right, ← avg_mul_right, ← avg_mul_right, avg_const,
    e p, e q]
  ring

theorem lone_row {T : Finset σ} (s c : T → Bool) (hc : #{j | c j = true} = 1) (K : Submodule F (σ → F)) :
    ¬ ∃ x ∈ K ⊓ LinearMap.ker (labF F s c ∘ₗ res (F := F) T), Full x := by
  rintro ⟨x, hx, hf⟩
  obtain ⟨j, hj⟩ := card_eq_one.1 hc
  haveI : Nonempty σ := ⟨j⟩
  have h := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hx).2
  rw [LinearMap.comp_apply, labF_apply] at h
  have hcj : ∀ i, c i = true ↔ i = j := fun i => by simpa using Finset.ext_iff.1 hj i
  have h' : sgn F (s j) * x j = 0 := by
    rw [← h, sum_eq_single j]
    · rw [if_pos ((hcj j).2 rfl)]; rfl
    · intro i _ hij
      rw [if_neg fun hh => hij ((hcj i).1 hh), zero_mul]
    · simp
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact sgn_ne_zero _ h1
  · exact hf j h1

/-- **One label bit.** -/
theorem bit_step (hF : BigChar F) (htd : 0 < td) {T : Finset σ} (hT1 : 1 ≤ #T) (hT : #T ≤ 64) (s : T → Bool)
    (A X : ℕ → ℝ) (hX : ∀ m, m < #T → 0 ≤ X m) (K : Submodule F (σ → F)) (hK : ∃ x ∈ K, Full x) :
    (avg fun c : T → Bool => (if K ≤ LinearMap.ker (labF F s c ∘ₗ res (F := F) T) then 0
        else u * (pot td Full K * A (Module.finrank F (K.map (res (F := F) T))))) +
      pot td Full (K ⊓ LinearMap.ker (labF F s c ∘ₗ res (F := F) T)) *
        X (Module.finrank F ((K ⊓ LinearMap.ker (labF F s c ∘ₗ res (F := F) T)).map (res (F := F) T)))) ≤
      pot td Full K * bitStep #T td u A X (Module.finrank F (K.map (res (F := F) T))) := by
  haveI : Nonempty σ := let ⟨j, _⟩ := card_pos.1 (show 0 < #T by omega); ⟨j⟩
  obtain ⟨hm1, hmk⟩ := finrank_res_bounds hT1 hK
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank F (K.map (res (F := F) T)) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm1).symm⟩
  set p := pot td Full K with hp
  have hp0 : 0 ≤ p := pot_nonneg htd _ _
  rw [hm]
  rw [hm] at hmk
  set idle : (T → Bool) → Prop := fun c => K ≤ LinearMap.ker (labF F s c ∘ₗ res (F := F) T) with hidle
  have hdis : ∀ c : T → Bool, idle c → ¬ #{j | c j = true} = 1 := fun c hc h1 => by
    refine lone_row s c h1 K ?_
    rwa [inf_eq_left.2 hc]
  have hpt : ∀ c : T → Bool, ((if K ≤ LinearMap.ker (labF F s c ∘ₗ res (F := F) T) then 0 else u * (p * A (m + 1))) +
      pot td Full (K ⊓ LinearMap.ker (labF F s c ∘ₗ res (F := F) T)) *
        X (Module.finrank F ((K ⊓ LinearMap.ker (labF F s c ∘ₗ res (F := F) T)).map (res (F := F) T)))) ≤
      (if idle c then p * X (m + 1) else if #{j | c j = true} = 1 then p * (u * A (m + 1)) else p * (u * A (m + 1) + td * X m)) := fun c => by
    by_cases hc : idle c
    · have hc' : K ≤ LinearMap.ker (labF F s c ∘ₗ res (F := F) T) := hc
      rw [if_pos hc', if_pos hc, inf_eq_left.2 hc', hm, zero_add]
    · have hc' : ¬ K ≤ LinearMap.ker (labF F s c ∘ₗ res (F := F) T) := hc
      rw [if_neg hc', if_neg hc]
      by_cases h1 : #{j | c j = true} = 1
      · rw [if_pos h1, pot_dead (lone_row s c h1 K), zero_mul, add_zero]
        exact le_of_eq (by ring)
      · rw [if_neg h1]
        obtain ⟨-, h2⟩ := drop_one (res (F := F) T) (labF F s c) K hc'
        have h2' : Module.finrank F ((K ⊓ LinearMap.ker (labF F s c ∘ₗ res (F := F) T)).map (res (F := F) T)) = m := by omega
        rw [h2']
        have h3 := mul_le_mul_of_nonneg_right (pot_drop htd _ hc') (hX m (by omega))
        calc _ ≤ u * (p * A (m + 1)) + td * p * X m := add_le_add le_rfl h3
          _ = _ := by ring
  refine (avg_mono hpt).trans ?_
  rw [share_pair idle (fun c : T → Bool => #{j | c j = true} = 1) hdis]
  have hlo : share idle ≤ lo #T (m + 1) := by
    have := stay_lab hF hT s K hK
    rw [hm] at this
    exact this
  have hlone : share (fun c : T → Bool => #{j | c j = true} = 1) = #T * (1 / 2) ^ #T := by
    rw [share_lone, Fintype.card_coe]
  have he : (1 / 2 : ℝ) ^ #T ≤ share idle := by
    have h0 : share (fun c : T → Bool => c = fun _ => false) = (1 / 2 : ℝ) ^ #T := by
      rw [share_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      have : ∀ S : Finset (T → Bool), (∀ c, c ∈ S ↔ c = fun _ => false) → #S = 1 := fun S hS =>
        card_eq_one.2 ⟨fun _ => false, by ext c; rw [hS, mem_singleton]⟩
      rw [this _ fun c => by simp]
      push_cast
      rw [one_div, one_div, inv_pow]
    rw [← h0]
    refine share_mono fun c hc => ?_
    show K ≤ _
    intro x _
    rw [LinearMap.mem_ker, LinearMap.comp_apply, labF_apply, hc]
    simp
  have hmix := mix (e := (1 / 2 : ℝ) ^ #T) (k := #T) (u := u) (A := A (m + 1)) (X1 := X (m + 1)) (x := u * A (m + 1) + td * X m)
    he hlo hlone
  calc _ = p * (share idle * X (m + 1) + share (fun c : T → Bool => #{j | c j = true} = 1) * (u * A (m + 1)) +
        (1 - share idle - share (fun c : T → Bool => #{j | c j = true} = 1)) * (u * A (m + 1) + td * X m)) := by ring
    _ ≤ p * _ := mul_le_mul_of_nonneg_left hmix hp0
    _ = _ := by rw [bitStep]

theorem lo_ge {k m : ℕ} (hm : m ≤ k) : (1 / 2 : ℝ) ^ k ≤ lo k m := by
  unfold lo
  refine le_min (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) ?_
  rw [one_div, inv_pow, ← one_div]
  have : (1 : ℝ) ≤ (k.choose (k / 2) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self k 2)
  exact div_le_div_of_nonneg_right this (by positivity)

theorem e_small (k : ℕ) : 0 ≤ 1 - ((k : ℝ) + 1) * (1 / 2) ^ k := by
  have h : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at h
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, sub_nonneg, div_le_one h2]
  exact h

theorem bitStep_nonneg {k : ℕ} (htd : 0 ≤ td) (hu : 0 ≤ u) {A X : ℕ → ℝ} (hA : ∀ m ≤ k, 0 ≤ A m) (hX : ∀ m ≤ k, 0 ≤ X m) :
    ∀ m ≤ k, 0 ≤ bitStep k td u A X m := by
  intro m hm
  cases m with
  | zero => exact le_rfl
  | succ m =>
    rw [bitStep]
    have h1 := hA (m + 1) hm
    have h2 := hX (m + 1) hm
    have h3 := hX m (by omega)
    have h4 := e_small k
    have h5 := sub_nonneg.2 (lo_ge hm)
    have h6 := le_max_right (X (m + 1) - (u * A (m + 1) + td * X m)) 0
    positivity

theorem bitsA_nonneg {k : ℕ} (htd : 0 ≤ td) (htm : 0 < tm) (hu : 0 ≤ u) (n : ℕ) : ∀ m ≤ k, 0 ≤ bitsA k td tm u n m := by
  induction n with
  | zero =>
    intro m _
    unfold bitsA
    split_ifs <;> positivity
  | succ n ih => exact bitStep_nonneg htd hu ih ih

theorem bitsZ_nonneg {k : ℕ} (htd : 0 ≤ td) (htm : 0 < tm) (hu : 0 ≤ u) (n : ℕ) : ∀ m ≤ k, 0 ≤ bitsZ k td tm u n m := by
  induction n with
  | zero => intro m _; exact le_rfl
  | succ n ih => exact bitStep_nonneg htd hu (bitsA_nonneg htd htm hu n) ih

/-- The bits, all in Z or not (g), or some in Z. -/
noncomputable def bits (g : Bool) (k : ℕ) (td tm u : ℝ) (n : ℕ) : ℕ → ℝ := if g = true then bitsA k td tm u n else bitsZ k td tm u n

theorem bits_nonneg {k : ℕ} (g : Bool) (htd : 0 ≤ td) (htm : 0 < tm) (hu : 0 ≤ u) (n : ℕ) : ∀ m ≤ k, 0 ≤ bits g k td tm u n m := by
  unfold bits
  split_ifs
  · exact bitsA_nonneg htd htm hu n
  · exact bitsZ_nonneg htd htm hu n

/-- **The label bits.** -/
theorem bits_le (hF : BigChar F) (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) {T : Finset σ} (hT1 : 1 ≤ #T) (hT : #T ≤ 64)
    (s : T → Bool) (n : ℕ) : ∀ (g : Bool) (K : Submodule F (σ → F)),
      (avg fun C : Fin n → T → Bool => sumZ td tm u T g (fun i => labF F s (C i) ∘ₗ res (F := F) T) K) ≤
        pot td Full K * bits g #T td tm u n (Module.finrank F (K.map (res (F := F) T))) := by
  haveI : Nonempty σ := let ⟨j, _⟩ := card_pos.1 (show 0 < #T by omega); ⟨j⟩
  induction n with
  | zero =>
    intro g K
    rw [avg_unique]
    by_cases hK : ∃ x ∈ K, Full x
    swap
    · rw [sumZ_dead _ _ _ hK, pot_dead hK, zero_mul]
    obtain ⟨hm1, hmk⟩ := finrank_res_bounds hT1 hK
    unfold sumZ
    rw [Fintype.sum_unique]
    have hk : ∀ (lam : Fin 0 → (σ → F) →ₗ[F] F) (c : Fin 0 → Bool), kept lam c K = K := fun lam c => by
      ext x
      rw [mem_kept]
      exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩
    have hw : ∀ c : Fin 0 → Bool, wtu u c = 1 := fun c => by simp [wtu]
    rw [hk, hw, one_mul]
    unfold bits
    cases g
    · rw [if_neg (show ¬ (false = true) by simp)]
      refine le_trans (le_of_eq (if_neg fun h => ?_)) (by simp [bitsZ])
      rcases h.1 with h | ⟨i, _⟩
      · cases h
      · exact i.elim0
    · rw [if_pos rfl]
      have e : bitsA #T td tm u 0 (Module.finrank F (K.map (res (F := F) T))) = tm⁻¹ ^ Module.finrank F (K.map (res (F := F) T)) := by
        show (if _ = 0 then (0 : ℝ) else _) = _
        rw [if_neg (by omega)]
      rw [e]
      split_ifs
      · exact le_rfl
      · exact val_nonneg htd htm T K
  | succ n ih =>
    intro g K
    by_cases hK : ∃ x ∈ K, Full x
    swap
    · rw [avg_congr fun C => sumZ_dead _ _ _ hK, avg_zero, pot_dead hK, zero_mul]
    obtain ⟨hm1, hmk⟩ := finrank_res_bounds hT1 hK
    rw [avg_cons]
    have h1 : ∀ c : T → Bool, (avg fun C : Fin n → T → Bool => sumZ td tm u T g
        (fun i => labF F s ((Fin.cons c C : Fin (n + 1) → T → Bool) i) ∘ₗ res (F := F) T) K) ≤
        (if K ≤ LinearMap.ker (labF F s c ∘ₗ res (F := F) T) then 0
          else u * (pot td Full K * bitsA #T td tm u n (Module.finrank F (K.map (res (F := F) T))))) +
        pot td Full (K ⊓ LinearMap.ker (labF F s c ∘ₗ res (F := F) T)) *
          bits g #T td tm u n (Module.finrank F ((K ⊓ LinearMap.ker (labF F s c ∘ₗ res (F := F) T)).map (res (F := F) T))) := fun c => by
      refine (avg_mono fun C => sumZ_succ htd htm hu T g _ K).trans ?_
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [avg_add]
      refine add_le_add ?_ (ih g _)
      split_ifs
      · exact le_of_eq avg_zero
      · rw [← avg_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ hu
        have := ih true K
        unfold bits at this
        rwa [if_pos rfl] at this
    refine (avg_mono h1).trans ((bit_step hF htd hT1 hT s (bitsA #T td tm u n) (bits g #T td tm u n)
      (fun m hm => bits_nonneg g htd.le htm hu n m hm.le) K hK).trans (le_of_eq ?_))
    unfold bits
    cases g <;> rfl

end Cube2
