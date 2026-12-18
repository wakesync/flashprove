-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistCube.lean: one cube of k + 1 halves (MATRIX.md). -/
import KL.DistChain
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {td tm u : ℝ} {r : ℕ} {T : Finset σ}

/-- One more imposed half. -/
noncomputable def Dop (k : ℕ) (td u : ℝ) (X : ℕ → ℝ) (m : ℕ) : ℝ := bitStep k td u X X m - u * X m
/-- One more imposed form of signs. -/
noncomputable def Top (k : ℕ) (td u : ℝ) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => td * X m + (if m + 1 < k then lo k (m + 1) else 0) * max (X (m + 1) - (u * X (m + 1) + td * X m)) 0
/-- The r inner halves, with (g) or without the term where all halves are imposed. -/
noncomputable def inner (g : Bool) (r k : ℕ) (td tm u : ℝ) (m : ℕ) : ℝ := min (bits g k td tm u r m) (bitsA k td tm u r m)
/-- G (x' / x)^m of a cube of 2^(r+1) addresses that holds k places. -/
noncomputable def cubeW (g : Bool) (r k : ℕ) (td tm u : ℝ) (m : ℕ) : ℝ :=
  u ^ 2 * bitsA k td tm u r m + 2 * u * Dop k td u (bitsA k td tm u r) m + Top k td u (Top k td u (inner g r k td tm u)) m

noncomputable def idle (u : ℝ) (f : (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)) : ℝ := if K ≤ LinearMap.ker f then 1 - u else 1
noncomputable def Phi (td : ℝ) (T : Finset σ) (X : ℕ → ℝ) (K : Submodule F (σ → F)) : ℝ := pot td Full K * X (Module.finrank F (K.map (res (F := F) T)))

theorem rk_le (K : Submodule F (σ → F)) : Module.finrank F (K.map (res (F := F) T)) ≤ #T :=
  (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
theorem idle_eq (f : (σ → F) →ₗ[F] F) (X : ℕ → ℝ) (K : Submodule F (σ → F)) : idle u f K * Phi td T X (K ⊓ LinearMap.ker f) =
    ((if K ≤ LinearMap.ker f then 0 else u * Phi td T X K) + Phi td T X (K ⊓ LinearMap.ker f)) + -(u * Phi td T X K) := by
  unfold idle
  split_ifs with h
  · rw [inf_eq_left.2 h]; ring
  · ring
theorem idle_two (f g : (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)) : idle u f K * idle u g (K ⊓ LinearMap.ker f) =
    (1 - u) ^ (2 + Module.finrank F (K ⊓ LinearMap.ker f ⊓ LinearMap.ker g : Submodule F (σ → F)) - Module.finrank F K) := by
  have d : ∀ (f : (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)), ∃ e, idle u f K = (1 - u) ^ e ∧
      Module.finrank F (K ⊓ LinearMap.ker f : Submodule F (σ → F)) + 1 = Module.finrank F K + e := fun f K => by
    by_cases h : K ≤ LinearMap.ker f
    · exact ⟨1, by rw [idle, if_pos h, pow_one], by rw [inf_eq_left.2 h]⟩
    · exact ⟨0, by rw [idle, if_neg h, pow_zero], by simpa using (drop_one LinearMap.id f K (by simpa using h)).1⟩
  obtain ⟨e, h1, h2⟩ := d f K
  obtain ⟨e', h3, h4⟩ := d g (K ⊓ LinearMap.ker f)
  rw [h1, h3, ← pow_add]; congr 1; omega
theorem Top_nonneg {k : ℕ} (htd : 0 ≤ td) {X : ℕ → ℝ} (hX : ∀ m ≤ k, 0 ≤ X m) : ∀ m ≤ k, 0 ≤ Top k td u X m
  | 0, _ => le_rfl
  | m + 1, hm => add_nonneg (mul_nonneg htd (hX m (by omega))) (mul_nonneg (by
      split_ifs
      · exact le_trans (by positivity) (lo_ge hm)
      · exact le_rfl) (le_max_right _ _))

section
variable (hF : BigChar F) (htd : 0 < td) (hT1 : 1 ≤ #T) (hT : #T ≤ 64)
include hF htd hT1 hT
theorem d_step (s : T → Bool) (X : ℕ → ℝ) (hX : ∀ m ≤ #T, 0 ≤ X m) (K : Submodule F (σ → F)) (hK : ∃ x ∈ K, Full x) :
    (avg fun c : T → Bool => idle u (labF F s c ∘ₗ res T) K * Phi td T X (K ⊓ LinearMap.ker (labF F s c ∘ₗ res T))) ≤ Phi td T (Dop #T td u X) K := by
  rw [avg_congr fun c => idle_eq _ X K, avg_add, avg_const]
  have := bit_step (u := u) hF htd hT1 hT s X X (fun m hm => hX m hm.le) K hK
  unfold Phi Dop
  linarith
theorem t_step (X : ℕ → ℝ) (hX : ∀ m ≤ #T, 0 ≤ X m) (K : Submodule F (σ → F)) :
    (avg fun s : T → Bool => idle u (totF F s ∘ₗ res T) K * Phi td T X (K ⊓ LinearMap.ker (totF F s ∘ₗ res T))) ≤ Phi td T (Top #T td u X) K := by
  have : Nonempty σ := let ⟨j, _⟩ := card_pos.1 (show 0 < #T by omega); ⟨j⟩
  by_cases hK : ∃ x ∈ K, Full x
  · rw [avg_congr fun c => idle_eq _ X K, avg_add, avg_const]
    have := tot_step (u := u) hF htd hT1 hT X X (fun m hm => hX m hm.le) K hK
    obtain ⟨m, hm⟩ : ∃ m, Module.finrank F (K.map (res (F := F) T)) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (finrank_res_bounds hT1 hK).1).symm⟩
    unfold Phi
    rw [hm] at this ⊢
    rw [totStep] at this
    rw [Top]
    linarith
  · rw [avg_congr (g := fun _ => 0) fun s => by rw [Phi, pot_dead fun ⟨x, hx, hf⟩ => hK ⟨x, hx.1, hf⟩, zero_mul, mul_zero], avg_zero, Phi, pot_dead hK, zero_mul]
end

theorem four_terms (hu : 0 ≤ u) (hu1 : u ≤ 1) (a b : (σ → F) →ₗ[F] F) (A Y : Submodule F (σ → F) → ℝ) (h : ∀ K, Y K ≤ A K) (K : Submodule F (σ → F)) :
    (if K ≤ LinearMap.ker a then 0 else u * ((if K ≤ LinearMap.ker b then 0 else u * A K) + A (K ⊓ LinearMap.ker b))) +
      ((if K ⊓ LinearMap.ker a ≤ LinearMap.ker b then 0 else u * A (K ⊓ LinearMap.ker a)) + Y (K ⊓ LinearMap.ker a ⊓ LinearMap.ker b)) ≤
    u ^ 2 * A K + (u * (idle u b K * A (K ⊓ LinearMap.ker b)) + (u * (idle u a K * A (K ⊓ LinearMap.ker a)) +
      idle u a K * idle u b (K ⊓ LinearMap.ker a) * Y (K ⊓ LinearMap.ker a ⊓ LinearMap.ker b))) := by
  have k := fun K => mul_nonneg hu (sub_nonneg.2 (h K))
  unfold idle
  by_cases ha : K ≤ LinearMap.ker a
  · rw [inf_eq_left.2 ha]
    by_cases hb : K ≤ LinearMap.ker b
    · rw [inf_eq_left.2 hb]; simp only [if_pos ha, if_pos hb]
      nlinarith [k K, mul_nonneg (sub_nonneg.2 hu1) (k K)]
    · simp only [if_pos ha, if_neg hb]; nlinarith [k (K ⊓ LinearMap.ker b)]
  · by_cases hab : K ⊓ LinearMap.ker a ≤ LinearMap.ker b
    · rw [inf_eq_left.2 hab]
      by_cases hb : K ≤ LinearMap.ker b
      · rw [inf_eq_left.2 hb]; simp only [if_neg ha, if_pos hb, if_pos hab]; nlinarith [k (K ⊓ LinearMap.ker a)]
      · simp only [if_neg ha, if_neg hb, if_pos hab]; nlinarith [k (K ⊓ LinearMap.ker a)]
    · have hb : ¬ K ≤ LinearMap.ker b := fun hb => hab (inf_le_left.trans hb)
      simp only [if_neg ha, if_neg hb, if_neg hab]; nlinarith

/-- Halves 0 and k span two forms of signs. -/
theorem two_signs [Nonempty σ] (hF : BigChar F) (s c : T → Bool) (K : Submodule F (σ → F)) :
    K ⊓ LinearMap.ker (labF F s (fun j => !c j) ∘ₗ res T) ⊓ LinearMap.ker (labF F s c ∘ₗ res T) =
      K ⊓ LinearMap.ker (totF F s ∘ₗ res T) ⊓ LinearMap.ker (totF F (fun j => xor (s j) (c j)) ∘ₗ res T) := by
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast hF 2 (by norm_num) (by norm_num)
  ext x
  have e1 : totF F s (res T x) = labF F s (fun j => !c j) (res T x) + labF F s c (res T x) := by
    rw [totF_apply, labF_apply, labF_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by cases c j <;> simp
  have e2 : totF F (fun j => xor (s j) (c j)) (res T x) = labF F s (fun j => !c j) (res T x) - labF F s c (res T x) := by
    rw [totF_apply, labF_apply, labF_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by cases c j <;> cases s j <;> simp [sgn]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply, e1, e2, and_assoc]
  refine and_congr_right fun _ => ⟨fun h => by simp [h.1, h.2], fun h => ⟨mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_⟩⟩
  · linear_combination h.1 + h.2
  · linear_combination h.1 - h.2

theorem hForm_eq [Nonempty σ] (ω : σ → Bool × Lab (r + 1)) (ρ : Row (r + 1)) :
    hForm (F := F) T ω ρ = labF F (fun j : T => (ω j).1) (fun j : T => inH (ω j).2 ρ) ∘ₗ res T :=
  rowForm_some T (fun j => ((ω j).1, fun _ : Fin 1 => inH (ω j).2 ρ)) 0

theorem sumZ_true {I : Type} [Fintype I] [DecidableEq I] (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) (g : Bool) (lam : I → (σ → F) →ₗ[F] F) (K : Submodule F (σ → F)) :
    sumZ td tm u T g lam K ≤ sumZ td tm u T true lam K := sum_le_sum fun c _ => by
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨Or.inl rfl, h1.2⟩ h2
  · exact mul_nonneg (wtu_nonneg hu c) (val_nonneg htd htm _ _)
  · exact le_rfl

theorem walk_gen [Nonempty σ] (hF : BigChar F) (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) (hu1 : u ≤ 1) (g : Bool) (K : Submodule F (σ → F)) {A Y D Y1 Y2 : ℕ → ℝ}
    (hS : ∀ s K, (avg fun C : Fin r → T → Bool => sumZ td tm u T true (fun i => labF F s (C i) ∘ₗ res (F := F) T) K) ≤ Phi td T A K)
    (hG : ∀ s K, (avg fun C : Fin r → T → Bool => sumZ td tm u T g (fun i => labF F s (C i) ∘ₗ res (F := F) T) K) ≤ Phi td T Y K)
    (hYA : ∀ K : Submodule F (σ → F), Phi td T Y K ≤ Phi td T A K)
    (hD : ∀ s, (avg fun c : T → Bool => idle u (labF F s c ∘ₗ res T) K * Phi td T A (K ⊓ LinearMap.ker (labF F s c ∘ₗ res T))) ≤ Phi td T D K)
    (h1 : ∀ K, (avg fun s : T → Bool => idle u (totF F s ∘ₗ res T) K * Phi td T Y (K ⊓ LinearMap.ker (totF F s ∘ₗ res T))) ≤ Phi td T Y1 K)
    (h2 : (avg fun s : T → Bool => idle u (totF F s ∘ₗ res T) K * Phi td T Y1 (K ⊓ LinearMap.ker (totF F s ∘ₗ res T))) ≤ Phi td T Y2 K) :
    (avg fun ω : σ → Bool × Lab (r + 1) => sumZ td tm u T g (hForm (F := F) T ω) K) ≤ u ^ 2 * Phi td T A K + 2 * u * Phi td T D K + Phi td T Y2 K := by
  rw [avg_congr fun ω => congrArg (sumZ td tm u T g · K) (funext fun ρ => hForm_eq ω ρ)]
  refine ((avg_comp (Subtype.val : T → σ) Subtype.val_injective fun w : T → Bool × Lab (r + 1) =>
    sumZ td tm u T g (fun ρ => labF F (splitE T _ w).1 (fun j : T => inH ((splitE T _ w).2 j) ρ) ∘ₗ res T) K).trans
    ((avg_equiv (splitE T (r + 1)) fun w => sumZ td tm u T g (fun ρ => labF F w.1 (fun j : T => inH (w.2 j) ρ) ∘ₗ res T) K).trans (avg_prod _))).trans_le ?_
  have ite : ∀ (P : Prop) (f : (Fin r → T → Bool) → ℝ) (b : ℝ), avg f ≤ b → (avg fun C => if P then 0 else u * f C) ≤ if P then 0 else u * b := fun P f b h => by
    split_ifs
    · exact avg_zero.le
    · rw [← avg_mul_left]; exact mul_le_mul_of_nonneg_left h hu
  refine (avg_mono (g := fun s => u ^ 2 * Phi td T A K + (u * Phi td T D K + (u * Phi td T D K +
    idle u (totF F s ∘ₗ res T) K * Phi td T Y1 (K ⊓ LinearMap.ker (totF F s ∘ₗ res T))))) fun s => ?_).trans ?_
  · refine (avg_equiv (swapE T (r + 1)) _).symm.trans_le ((avg_cons (X := T → Bool) r _).trans_le ?_)
    have ft := fun c : T → Bool => four_terms hu hu1 (labF F s (fun j => !c j) ∘ₗ res T) (labF F s c ∘ₗ res T) (Phi td T A) (Phi td T Y)
      hYA K
    refine le_trans (avg_mono fun c => ?_) (le_trans (avg_mono ft) ?_)
    · refine (avg_mono fun C => sumZ_option htd htm hu T g _ K).trans ?_
      rw [avg_add]
      simp only [swapE, inH, Equiv.coe_fn_mk, Fin.cons_zero]
      refine add_le_add (ite _ _ _ ?_) ?_
      all_goals
        refine (avg_mono fun C => sumZ_succ htd htm hu T _ _ _).trans ?_
        rw [avg_add]
        simp only [Fin.cons_zero, Fin.cons_succ]
      · exact add_le_add (ite _ _ _ (hS s _)) (hS s _)
      · exact add_le_add (ite _ _ _ (hS s _)) (hG s _)
    · rw [avg_add, avg_add, avg_add, avg_const, ← avg_mul_left, ← avg_mul_left]
      have hD := hD s
      refine add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hD hu) (add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hD) hu) ?_))
      · exact avg_equiv (Function.Involutive.toPerm (fun (c : T → Bool) j => !c j) fun c => by simp) fun c =>
          idle u (labF F s c ∘ₗ res T) K * Phi td T A (K ⊓ LinearMap.ker (labF F s c ∘ₗ res T))
      · rw [avg_congr fun c => by rw [idle_two, two_signs hF, ← idle_two, mul_assoc], ← avg_mul_left]
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (h1 _)) (by unfold idle; split_ifs <;> linarith)
        exact avg_equiv (Function.Involutive.toPerm (fun (c : T → Bool) j => xor (s j) (c j)) fun c => by funext j; cases s j <;> simp) fun c =>
          idle u (totF F c ∘ₗ res T) (K ⊓ LinearMap.ker (totF F s ∘ₗ res T)) * Phi td T Y (K ⊓ LinearMap.ker (totF F s ∘ₗ res T) ⊓ LinearMap.ker (totF F c ∘ₗ res T))
  · rw [avg_add, avg_add, avg_add, avg_const, avg_const]
    linarith

/-- **The walk of a cube.** -/
theorem cube_walkH (hF : BigChar F) (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hT1 : 1 ≤ #T) (hT : #T ≤ 64)
    (g : Bool) (K : Submodule F (σ → F)) (hK : ∃ x ∈ K, Full x) :
    (avg fun ω : σ → Bool × Lab (r + 1) => sumZ td tm u T g (hForm (F := F) T ω) K) ≤ Phi td T (cubeW g r #T td tm u) K := by
  have : Nonempty σ := let ⟨j, _⟩ := card_pos.1 (show 0 < #T by omega); ⟨j⟩
  set A := bitsA #T td tm u r
  set Y := inner g r #T td tm u
  have hA : ∀ m ≤ #T, 0 ≤ A m := bitsA_nonneg htd.le htm hu r
  have hY : ∀ m ≤ #T, 0 ≤ Y m := fun m hm => le_min (bits_nonneg g htd.le htm hu r m hm) (hA m hm)
  have hS : ∀ s K, (avg fun C : Fin r → T → Bool => sumZ td tm u T true (fun i => labF F s (C i) ∘ₗ res (F := F) T) K) ≤ Phi td T A K :=
    fun s K => bits_le hF htd htm hu hT1 hT s r true K
  have hG : ∀ s K, (avg fun C : Fin r → T → Bool => sumZ td tm u T g (fun i => labF F s (C i) ∘ₗ res (F := F) T) K) ≤ Phi td T Y K := fun s K => by
    rw [Phi, show Y _ = min _ _ from rfl, mul_min_of_nonneg _ _ (pot_nonneg htd _ _)]
    exact le_min (bits_le hF htd htm hu hT1 hT s r g K) ((avg_mono fun C => sumZ_true htd htm hu g _ K).trans (hS s K))
  have hYA : ∀ K : Submodule F (σ → F), Phi td T Y K ≤ Phi td T A K := fun K => by
    unfold Phi
    exact mul_le_mul_of_nonneg_left (min_le_right (bits g #T td tm u r _) _) (pot_nonneg htd _ _)
  refine (walk_gen hF htd htm hu hu1 g K hS hG hYA (fun s => d_step hF htd hT1 hT s A hA K hK) (t_step hF htd hT1 hT Y hY)
    (t_step hF htd hT1 hT _ (Top_nonneg htd.le hY) K)).trans_eq ?_
  unfold Phi cubeW
  ring

/-! ## Crowded cubes -/

theorem lo_wide (hF : BigChar F) {n : ℕ} (hn : n ≤ 64) (hT : n ≤ #T) (φ : T → Bool → F) (hφ : ∀ j, φ j true ≠ φ j false) :
    share (fun c : T → Bool => ∑ j, φ j (c j) = 0) ≤ n.choose (n / 2) / 2 ^ n := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset T)) (n := n) (by simpa using hT)
  rw [share, ← avg_equiv (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => Bool).symm, avg_prod, avg_swap]
  refine (avg_mono fun b => ?_).trans (avg_const _).le
  have := (Nat.cast_le (α := ℝ)).2 (offord hF (J := S) (by simp [hS, hn]) (fun j => φ j true - φ j false) (fun j => sub_ne_zero.2 (hφ j))
    (-(∑ j : {j // j ∉ S}, φ j (b j)) - ∑ j : S, φ j false))
  refine (share_mono (E' := fun a : S → Bool => ∑ j, (if a j then φ j true - φ j false else 0) = -(∑ j : {j // j ∉ S}, φ j (b j)) - ∑ j : S, φ j false) fun a h => ?_).trans ?_
  · rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S)] at h
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, eq_neg_iff_add_eq_zero]
    refine Eq.trans (congrArg₂ _ (sum_congr (by congr!) fun j _ => ?_) (sum_congr rfl fun j _ => ?_)) h
    · rw [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos j.2]; cases h : a j <;> simp [h]
    · rw [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg j.2]
  · rw [share_eq, Fintype.card_fun, Fintype.card_bool]
    rw [Fintype.card_coe, hS] at *
    push_cast
    exact div_le_div_of_nonneg_right (le_trans (le_of_eq (by congr!)) this) (by positivity)
theorem lo_anti (n : ℕ) : Antitone (lo n) := fun _ _ h => min_le_min (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) le_rfl
theorem lo_nonneg (n m : ℕ) : 0 ≤ lo n m := le_min (by positivity) (by positivity)
theorem c_step [Nonempty σ] (hF : BigChar F) (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) {n : ℕ} (hn : n ≤ 64) (hT : n ≤ #T) (φ : T → Bool → F) (hφ : ∀ j, φ j true ≠ φ j false)
    (f : (T → Bool) → (T → F) →ₗ[F] F) (hf : ∀ c y, f c y = ∑ j, φ j (c j) * y j) {ψ : ℕ → ℝ} (h0 : ∀ m, 0 ≤ ψ m) (ha : Antitone ψ) (K : Submodule F (σ → F)) :
    (avg fun c => idle u (f c ∘ₗ res T) K * Phi td T (fun m => tm⁻¹ ^ m * ψ m) (K ⊓ LinearMap.ker (f c ∘ₗ res T))) ≤
      Phi td T (fun m => tm⁻¹ ^ m * (ψ (m - 1) * (td * tm + lo n (m - 1)))) K := by
  by_cases hK : ∃ x ∈ K, Full x
  swap
  · rw [avg_congr (g := fun _ => 0) fun s => by rw [Phi, pot_dead fun ⟨x, hx, hf⟩ => hK ⟨x, hx.1, hf⟩, zero_mul, mul_zero], avg_zero, Phi, pot_dead hK, zero_mul]
  obtain ⟨x, hx, hfx⟩ := hK
  have p0 := pot_nonneg htd (Full : (σ → F) → Prop) K
  have hs : share (fun c => K ≤ LinearMap.ker (f c ∘ₗ res T)) ≤ lo n (Module.finrank F (K.map (res (F := F) T)) - 1) := le_trans (le_min
    ((share_mono fun c hc => by rintro _ ⟨y, hy, rfl⟩; exact (hf _ _).symm.trans (hc hy)).trans (few φ (q := 1 / 2) (by norm_num) (fun j => card_bool_le (hφ j)) _))
    ((share_mono fun c hc => (hf _ _).symm.trans (hc hx)).trans (lo_wide hF hn hT (fun j b => φ j b * x j) fun j e => hφ j (mul_right_cancel₀ (hfx j) e))))
    (lo_anti n (Nat.sub_le _ 1))
  unfold Phi
  generalize hm : Module.finrank F (K.map (res (F := F) T)) = m at *
  have q0 : 0 ≤ pot td Full K * (tm⁻¹ ^ m * ψ (m - 1)) := mul_nonneg p0 (mul_nonneg (by positivity) (h0 _))
  refine (avg_mono (g := fun c => (if K ≤ LinearMap.ker (f c ∘ₗ res T) then (1 : ℝ) else 0) * (pot td Full K * (tm⁻¹ ^ m * ψ (m - 1))) +
    td * tm * (pot td Full K * (tm⁻¹ ^ m * ψ (m - 1)))) fun c => ?_).trans ?_
  · unfold idle
    split_ifs with h
    · rw [inf_eq_left.2 h, hm]
      refine le_add_of_le_of_nonneg (mul_le_mul (by linarith) (by beta_reduce; gcongr; exact ha (Nat.sub_le _ 1)) (mul_nonneg p0 (mul_nonneg (by positivity) (h0 _))) zero_le_one) (by positivity)
    · have e := (drop_one (res (F := F) T) (f c) K h).2
      rw [hm] at e
      rw [← e, Nat.add_sub_cancel, one_mul]
      refine (mul_le_mul_of_nonneg_right (pot_drop htd _ h) (mul_nonneg (by positivity) (h0 _))).trans_eq ?_
      rw [pow_succ]; field_simp; ring
  · rw [avg_add, avg_const, ← avg_mul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_right hs q0) le_rfl).trans_eq (by ring)
/-- **A crowded cube.** -/
theorem crowd [Nonempty σ] (hF : BigChar F) (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) (hu1 : u ≤ 1) {n : ℕ} (hn : n ≤ 64) (hT : n ≤ #T) (K : Submodule F (σ → F)) :
    (avg fun ω : σ → Bool × Lab (r + 1) => sumZ td tm u T true (hForm (F := F) T ω) K) ≤ Phi td T (fun m => tm⁻¹ ^ m * (u + (td * tm + lo n (m - (r + 2)))) ^ (r + 2)) K := by
  have d0 : ∀ m, 0 ≤ td * tm + lo n m := fun m => add_nonneg (by positivity) (lo_nonneg _ _)
  have g0 : ∀ i m, 0 ≤ (u + (td * tm + lo n (m - i))) ^ i := fun i m => pow_nonneg (add_nonneg hu (d0 _)) _
  have gm : ∀ i {a b}, a ≤ b → (u + (td * tm + lo n b)) ^ i ≤ (u + (td * tm + lo n a)) ^ i := fun i a b h =>
    pow_le_pow_left₀ (add_nonneg hu (d0 _)) (by linarith [lo_anti n h]) _
  have ga : ∀ i, Antitone fun m => (u + (td * tm + lo n (m - i))) ^ i := fun i a b h => gm i (Nat.sub_le_sub_right h i)
  have lab := fun s i => c_step (u := u) hF htd htm hu hn hT (fun j b => if b = true then sgn F (s j) else 0) (fun j => by simpa using sgn_ne_zero (F := F) (s j)) (labF F s) (labF_apply s) (g0 i) (ga i)
  have tot := fun ψ => c_step (u := u) (ψ := ψ) hF htd htm hu hn hT (fun _ b => sgn F b) (fun _ => sgn_true_ne hF) (totF F) totF_apply
  have hS : ∀ s i K, (avg fun C : Fin i → T → Bool => sumZ td tm u T true (fun i => labF F s (C i) ∘ₗ res (F := F) T) K) ≤
      Phi td T (fun m => tm⁻¹ ^ m * (u + (td * tm + lo n (m - i))) ^ i) K := fun s i => by
    induction i with
    | zero => intro K; rw [avg_unique, sumZ, Fintype.sum_unique, kept, inf_iInf_fin0]; simp [wtu, Live, Phi, Cube2.val]
    | succ i ih =>
      intro K
      refine (avg_cons (X := T → Bool) i _).trans_le ((avg_mono (g := fun c => idle u (labF F s c ∘ₗ res T) K * Phi td T (fun m => tm⁻¹ ^ m * (u + (td * tm + lo n (m - i))) ^ i)
        (K ⊓ LinearMap.ker (labF F s c ∘ₗ res T)) + u * Phi td T (fun m => tm⁻¹ ^ m * (u + (td * tm + lo n (m - i))) ^ i) K) fun c => ?_).trans ?_)
      · refine (avg_mono fun C => sumZ_succ htd htm hu T _ _ _).trans ?_
        rw [avg_add, idle_eq, neg_add_cancel_right]
        simp only [Fin.cons_zero, Fin.cons_succ]
        refine add_le_add ?_ (ih _)
        split_ifs
        · exact avg_zero.le
        · rw [← avg_mul_left]; exact mul_le_mul_of_nonneg_left (ih _) hu
      · rw [avg_add, avg_const]
        refine (add_le_add (lab s i K) le_rfl).trans ?_
        unfold Phi
        generalize Module.finrank F (K.map (res (F := F) T)) = m
        beta_reduce
        rw [mul_left_comm u, mul_left_comm u, ← mul_add, ← mul_add, Nat.sub_sub, add_comm 1, pow_succ _ i]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (pot_nonneg htd _ _)
        have a1 := mul_le_mul_of_nonneg_left (gm i (show m - (i + 1) ≤ m - i by omega)) hu
        have a2 := mul_le_mul_of_nonneg_left (lo_anti n (show m - (i + 1) ≤ m - 1 by omega)) (pow_nonneg (add_nonneg hu (d0 (m - (i + 1)))) i)
        linarith
  refine (walk_gen hF htd htm hu hu1 true K (hS · r) (hS · r) (fun _ => le_rfl) (lab · r K) (tot _ (g0 r) (ga r)) (tot _ (fun m => mul_nonneg (g0 _ _) (d0 _))
    (fun a b h => mul_le_mul (ga r (Nat.sub_le_sub_right h 1)) (by linarith [lo_anti n (Nat.sub_le_sub_right h 1)]) (d0 _) (g0 _ _)) K)).trans ?_
  unfold Phi
  generalize Module.finrank F (K.map (res (F := F) T)) = m
  have p0 := pot_nonneg htd (Full : (σ → F) → Prop) K
  have a1 := gm r (show m - (r + 2) ≤ m - r by omega)
  have a2 := gm r (show m - (r + 2) ≤ m - 1 - r by omega)
  have a3 := gm r (show m - (r + 2) ≤ m - 1 - 1 - r by omega)
  have b1 : td * tm + lo n (m - 1) ≤ td * tm + lo n (m - (r + 2)) := by linarith [lo_anti n (show m - (r + 2) ≤ m - 1 by omega)]
  have b2 : td * tm + lo n (m - 1 - 1) ≤ td * tm + lo n (m - (r + 2)) := by linarith [lo_anti n (show m - (r + 2) ≤ m - 1 - 1 by omega)]
  have c1 := d0 (m - 1); have c2 := d0 (m - 1 - 1); have c3 := d0 (m - (r + 2))
  beta_reduce
  generalize td * tm + lo n (m - (r + 2)) = δ at *
  calc _ ≤ u ^ 2 * (pot td Full K * (tm⁻¹ ^ m * (u + δ) ^ r)) + 2 * u * (pot td Full K * (tm⁻¹ ^ m * ((u + δ) ^ r * δ))) +
      pot td Full K * (tm⁻¹ ^ m * ((u + δ) ^ r * δ * δ)) := by gcongr
    _ = _ := by ring

/-- The term with all halves imposed. -/
noncomputable def allH (td tm : ℝ) (T : Finset σ) (K : Submodule F (σ → F)) (ω : σ → Bool × Lab (r + 1)) : ℝ :=
  if Inj T ω then val td tm T (kept (hForm (F := F) T ω) (fun _ => false) K) else 0
noncomputable def para (r : ℕ) (td tm : ℝ) (m : ℕ) : ℝ := 3 * (3 / 8) ^ (r + 1) * (1 / 2) ^ (4 - m) * td ^ (m - 1) * tm⁻¹
variable (F σ) in
/-- Four places carry a full word only on a parallelogram. -/
def Para (r : ℕ) (td tm : ℝ) : Prop := ∀ (T : Finset σ) (K : Submodule F (σ → F)), #T = 4 →
  (avg fun ω : σ → Bool × Lab (r + 1) => allH td tm T K ω) ≤ Phi td T (para r td tm) K
noncomputable def cubeK (pa : Bool) (r k : ℕ) (td tm u : ℝ) (m : ℕ) : ℝ :=
  cubeW (decide (4 < k ∨ k = 4 ∧ pa = false)) r k td tm u m + if k = 4 ∧ pa = true then para r td tm m else 0
/-- w is a weight of cubes; pa: with the exact case of four places. -/
structure WeighH (pa : Bool) (r : ℕ) (td tm u : ℝ) (first : Bool) (w : ℕ → ℝ) : Prop where
  zero : w 0 = 1
  nonneg : ∀ k, 0 ≤ w k
  pays : ∀ k, 1 ≤ k → (max 1 (u + td) ^ (r + 2) * tm⁻¹ ^ k ≤ w k) ∨
    (k ≤ 64 ∧ ∀ m, 1 ≤ m → m ≤ k → (first = true → m = k) → cubeK pa r k td tm u m ≤ w k) ∨
    ∃ n ≤ 64, n ≤ k ∧ ∀ m ≤ k, (first = true → m = k) → tm⁻¹ ^ m * (u + (td * tm + lo n (m - (r + 2)))) ^ (r + 2) ≤ w k

theorem cubeH_true (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) (K : Submodule F (σ → F)) (ω : σ → Bool × Lab (r + 1)) :
    cubeH td tm u T K ω ≤ sumZ td tm u T true (hForm (F := F) T ω) K := sum_le_sum fun c _ => by
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨Or.inl rfl, h1.2⟩ h2
  · exact mul_nonneg (wtu_nonneg hu c) (val_nonneg htd htm _ _)
  · exact le_rfl
theorem cubeH_false (htd : 0 < td) (htm : 0 < tm) (hu : 0 ≤ u) (K : Submodule F (σ → F)) (ω : σ → Bool × Lab (r + 1)) :
    cubeH td tm u T K ω ≤ sumZ td tm u T false (hForm (F := F) T ω) K + allH td tm T K ω := by
  have : allH td tm T K ω = ∑ c : Row (r + 1) → Bool, if c = fun _ => false then allH td tm T K ω else 0 := by simp
  rw [this, sumZ, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have nn := mul_nonneg (wtu_nonneg hu c) (val_nonneg htd htm T (kept (hForm (F := F) T ω) c K))
  by_cases hc : c = fun _ => false
  · subst hc
    have hw : wtu u (fun _ : Row (r + 1) => false) = 1 := by simp [wtu]
    rw [if_pos rfl, if_neg (c := (_ ∨ _) ∧ _) (by simp), zero_add, allH, hw, one_mul]
    rw [hw, one_mul] at nn
    split_ifs with h1 h2 h2
    exacts [le_rfl, absurd h1.1 h2, nn, le_rfl]
  · rw [if_neg hc, add_zero]
    split_ifs with h1 h2 h2
    exacts [le_rfl, absurd ⟨Or.inr (by simpa [funext_iff] using hc), h1.2⟩ h2, nn, le_rfl]
/-- If all halves vanish, so does the total. -/
theorem rows_of_halves [Nonempty σ] {ω : σ → Bool × Lab (r + 1)} {x : σ → F} (h : ∀ ρ, hForm T ω ρ x = 0) (ρ : Row (r + 1)) :
    ∑ j ∈ T, (if inRow (ω j).2 ρ = true then sgn F (ω j).1 * x j else 0) = 0 := by
  have e : ∀ ρ, hForm T ω ρ x = ∑ j ∈ T, if inH (ω j).2 ρ = true then sgn F (ω j).1 * x j else 0 := fun ρ =>
    Cube.rowForm_apply T (fun j => ((ω j).1, fun _ : Fin 1 => inH (ω j).2 ρ)) (some 0) x
  cases ρ with
  | some q => exact (e (some q)).symm.trans (h _)
  | none =>
    have := congrArg₂ (· + ·) (h none) (h (some 0))
    simp only [e, ← sum_add_distrib, add_zero] at this
    exact (sum_congr rfl fun j _ => by cases hj : (ω j).2 0 <;> simp [inH, inRow, hj]).trans this
theorem allH_small (hT : 1 ≤ #T) (h3 : #T ≤ 3) (K : Submodule F (σ → F)) (ω : σ → Bool × Lab (r + 1)) : allH td tm T K ω = 0 := by
  obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #T)
  have : Nonempty σ := ⟨j⟩
  unfold allH
  split_ifs with h
  · rw [Cube2.val, pot_dead, zero_mul]
    rintro ⟨x, hx, hf⟩
    exact mul_ne_zero (sgn_ne_zero _) (hf j)
      (three T h3 (fun j => (ω j).2) h (fun j => sgn F (ω j).1 * x j) (rows_of_halves fun ρ => ((mem_kept _ _ _ _).1 hx).2 ρ rfl) j hj)
  · rfl

/-- **One cube.** -/
theorem paid (hF : BigChar F) (htd : 0 < td) (htm : 0 < tm) (htm1 : tm ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1) {pa : Bool} (hP : pa = true → Para F σ r td tm) {first : Bool} {w : ℕ → ℝ}
    (hw : WeighH pa r td tm u first w) : Paid F σ r td tm u first w := by
  refine ⟨hw.nonneg, fun T K hfirst => ?_⟩
  have hp0 : 0 ≤ pot td Full K := pot_nonneg htd _ _
  by_cases hK : ∃ x ∈ K, Full x
  swap
  · have h0 : ∀ ω : σ → Bool × Lab (r + 1), cubeH td tm u T K ω = 0 := fun ω => sum_eq_zero fun c _ => by
      have : val td tm T (kept (hForm (F := F) T ω) c K) = 0 := by
        unfold Cube2.val
        rw [pot_dead fun ⟨x, hx, hf⟩ => hK ⟨x, kept_le _ _ _ hx, hf⟩, zero_mul]
      rw [this, mul_zero, ite_self]
    rw [avg_congr h0, avg_zero]
    exact mul_nonneg hp0 (hw.nonneg _)
  rcases Nat.eq_zero_or_pos #T with h0 | hT1
  · -- no place
    have hT : T = ∅ := card_eq_zero.1 h0
    rw [h0, hw.zero, mul_one]
    refine (avg_mono (g := fun _ => pot td Full K) fun ω => ?_).trans (le_of_eq (avg_const _))
    have hrow : ∀ ρ, hForm (F := F) T ω ρ = 0 := fun ρ => by rw [hT]; simp [hForm]
    unfold cubeH
    rw [sum_eq_single (fun _ => false)]
    · have hk : kept (hForm (F := F) T ω) (fun _ => false) K = K := by
        ext x
        rw [mem_kept]
        exact ⟨fun h => h.1, fun h => ⟨h, fun i _ => by rw [hrow]; rfl⟩⟩
      have hv : val td tm T K = pot td Full K := by
        unfold Cube2.val
        have : Module.finrank F (K.map (res (F := F) T)) = 0 := by
          have h1 := Submodule.finrank_le (K.map (res (F := F) T))
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, h0] at h1
          omega
        rw [this, pow_zero, mul_one]
      have hwt : wtu u (fun _ : Row (r + 1) => false) = 1 := by simp [wtu]
      rw [hk, hwt, hv, one_mul]
      split_ifs
      · exact le_rfl
      · exact hp0
    · intro c _ hc
      refine if_neg fun h => hc (funext fun i => ?_)
      by_contra hi
      refine h.2 i (by simpa using hi) ?_
      rw [hrow, LinearMap.ker_zero]
      exact le_top
    · simp
  rcases hw.pays #T hT1 with htail | ⟨hT, hG⟩ | ⟨n, hn, hT, hG⟩
  · refine (avg_mono (g := fun _ => pot td Full K * w #T) fun ω => ?_).trans (le_of_eq (avg_const _))
    refine (cubeH_true htd htm hu K ω).trans ?_
    rw [← sumZ_equiv (finSuccEquiv (r + 1)) T true (hForm (F := F) T ω) K]
    refine (sumZ_tail htd htm htm1 hu T (r + 2) true _ K).trans ?_
    rw [mul_comm (pot td Full K)]
    exact mul_le_mul_of_nonneg_right htail hp0
  · have : Nonempty σ := let ⟨j, _⟩ := card_pos.1 (show 0 < #T by omega); ⟨j⟩
    obtain ⟨hm1, hmk⟩ := finrank_res_bounds hT1 hK
    have hfull : first = true → Module.finrank F (K.map (res (F := F) T)) = #T := fun h => by
      rw [hfirst h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hG' := hG _ hm1 hmk hfull
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hG' hp0)
    rw [cubeK, mul_add]
    by_cases h4 : 4 < #T ∨ #T = 4 ∧ pa = false
    · rw [if_neg (by grind), mul_zero, add_zero, decide_eq_true h4]
      exact (avg_mono fun ω => cubeH_true htd htm hu K ω).trans (cube_walkH hF htd htm hu hu1 hT1 hT true K hK)
    · refine (avg_mono fun ω => cubeH_false htd htm hu K ω).trans ?_
      rw [avg_add, decide_eq_false h4]
      refine add_le_add (cube_walkH hF htd htm hu hu1 hT1 hT false K hK) ?_
      split_ifs with h
      · exact hP h.2 T K h.1
      · rw [avg_congr fun ω => allH_small hT1 (by grind) K ω, avg_zero, mul_zero]
  · have : Nonempty σ := let ⟨j, _⟩ := card_pos.1 (show 0 < #T by omega); ⟨j⟩
    refine (avg_mono fun ω => cubeH_true htd htm hu K ω).trans ((crowd hF htd htm hu hu1 hn hT K).trans (mul_le_mul_of_nonneg_left (hG _ (rk_le K) fun h => ?_) hp0))
    rw [hfirst h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
end KL.Dist
