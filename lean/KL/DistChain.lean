-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistChain.lean: the cubes of one dealing in turn (MATRIX.md; after Theory/Cube2/Chain.lean, with halves and a weight for each cube). -/
import Theory.Cube2.Chain
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {td tm : ℝ} {r : ℕ}

/-- The halves of a cube: bit q set, or (none) bit 0 clear. -/
def inH (l : Lab (r + 1)) : Row (r + 1) → Bool
  | none => !l 0
  | some q => l q
def hForm (T : Finset σ) (ω : σ → Bool × Lab (r + 1)) (ρ : Row (r + 1)) : (σ → F) →ₗ[F] F :=
  ∑ j ∈ T, (if inH (ω j).2 ρ = true then sgn F (ω j).1 else 0) • LinearMap.proj j
/-- The worth of a cube: the sum over the live halves, for addresses that differ. -/
noncomputable def cubeH (td tm u : ℝ) (T : Finset σ) (K : Submodule F (σ → F)) (ω : σ → Bool × Lab (r + 1)) : ℝ :=
  ∑ c : Row (r + 1) → Bool, if Set.InjOn (fun j => (ω j).2) (T : Set σ) ∧ Live (hForm (F := F) T ω) c (kept (hForm T ω) c K)
    then wtu u c * val td tm T (kept (hForm T ω) c K) else 0
variable (F σ) in
/-- w pays a cube by its number of places. -/
def Paid (r : ℕ) (td tm u : ℝ) (first : Bool) (w : ℕ → ℝ) : Prop := (∀ k, 0 ≤ w k) ∧
  ∀ (T : Finset σ) (K : Submodule F (σ → F)), (first = true → K.map (res (F := F) T) = ⊤) →
    (avg fun ω : σ → Bool × Lab (r + 1) => cubeH td tm u T K ω) ≤ pot td Full K * w #T

/-- The words whose sums outside Z vanish on one cube; c tells the sums in Z. -/
noncomputable def cutH (T : Finset σ) (ω : σ → Bool × Lab (r + 1)) (c : Row (r + 1) → Bool) : Submodule F (σ → F) :=
  ⨅ ρ, if c ρ = true then ⊤ else LinearMap.ker (hForm T ω ρ)

theorem free_cut {T T' : Finset σ} (hd : Disjoint T' T) {K : Submodule F (σ → F)} (h : Free T' K) (ω : σ → Bool × Lab (r + 1))
    (c : Row (r + 1) → Bool) : Free T' (K ⊓ cutH (F := F) T ω c) := fun y hy => by
  refine Submodule.mem_inf.2 ⟨h y hy, (Submodule.mem_iInf _).2 fun ρ => ?_⟩
  split_ifs
  · exact Submodule.mem_top
  · rw [LinearMap.mem_ker]
    simp only [hForm, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    refine sum_eq_zero fun j hj => ?_
    rw [hy j fun hj' => (disjoint_left.1 hd hj') hj, mul_zero]

/-- The sum over Z on all cubes, with the weight tm^-m of each cube at the end. -/
noncomputable def chainH {I : Type} [Fintype I] [DecidableEq I] (td tm : ℝ) (u : I → ℝ) (T : I → Finset σ) (K : Submodule F (σ → F))
    (ω : I → σ → Bool × Lab (r + 1)) : ℝ :=
  ∑ c : I → Row (r + 1) → Bool, if (∀ i, Inj (T i) (ω i)) ∧ ∀ i, Live (hForm (F := F) (T i) (ω i)) (c i) (K ⊓ ⨅ i, cutH (T i) (ω i) (c i))
    then (∏ i, wtu (u i) (c i)) * (pot td Full (K ⊓ ⨅ i, cutH (F := F) (T i) (ω i) (c i)) *
      ∏ i, tm⁻¹ ^ Module.finrank F ((K ⊓ ⨅ i, cutH (F := F) (T i) (ω i) (c i)).map (res (F := F) (T i)))) else 0

theorem chainH_term_nonneg {I : Type} [Fintype I] [DecidableEq I] (htd : 0 < td) (htm : 0 < tm) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (T : I → Finset σ)
    (c : I → Row (r + 1) → Bool) (K' : Submodule F (σ → F)) :
    0 ≤ (∏ i, wtu (u i) (c i)) * (pot td Full K' * ∏ i, tm⁻¹ ^ Module.finrank F (K'.map (res (F := F) (T i)))) :=
  mul_nonneg (prod_nonneg fun _ _ => wtu_nonneg (hu _) _) (mul_nonneg (pot_nonneg htd _ _)
    (prod_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 htm.le) _))

theorem chain_stepH (htd : 0 < td) (htm : 0 < tm) (htm1 : tm ≤ 1) {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (T : Fin (n + 1) → Finset σ)
    (K : Submodule F (σ → F)) (x : σ → Bool × Lab (r + 1)) (w : Fin n → σ → Bool × Lab (r + 1)) :
    chainH td tm u T K (Fin.cons x w : Fin (n + 1) → σ → Bool × Lab (r + 1)) ≤
      ∑ c : Row (r + 1) → Bool, if Inj (T 0) x ∧ Live (hForm (F := F) (T 0) x) c (K ⊓ cutH (T 0) x c) then
        wtu (u 0) c * tm⁻¹ ^ Module.finrank F ((K ⊓ cutH (T 0) x c).map (res (F := F) (T 0))) *
          chainH td tm (fun i : Fin n => u i.succ) (fun i : Fin n => T i.succ) (K ⊓ cutH (F := F) (T 0) x c) w else 0 := by
  have hi1 : 1 ≤ tm⁻¹ := (one_le_inv₀ htm).2 htm1
  unfold chainH
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Row (r + 1) → Bool).sum_comp, Fintype.sum_prod_type]
  refine sum_le_sum fun c _ => ?_
  have e : ∀ c' : Fin n → Row (r + 1) → Bool, K ⊓ ⨅ i, cutH (F := F) (T i) ((Fin.cons x w : Fin (n + 1) → σ → Bool × Lab (r + 1)) i)
      ((Fin.consEquiv fun _ : Fin (n + 1) => Row (r + 1) → Bool) (c, c') i) =
      (K ⊓ cutH (T 0) x c) ⊓ ⨅ i : Fin n, cutH (T i.succ) (w i) (c' i) := fun c' => by
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Fin.forall_fin_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    tauto
  by_cases h0 : Inj (T 0) x ∧ Live (hForm (F := F) (T 0) x) c (K ⊓ cutH (T 0) x c)
  · rw [if_pos h0, mul_sum]
    refine sum_le_sum fun c' _ => ?_
    rw [e c']
    set K' := (K ⊓ cutH (F := F) (T 0) x c) ⊓ ⨅ i : Fin n, cutH (T i.succ) (w i) (c' i) with hK'
    have hle : K' ≤ K ⊓ cutH (F := F) (T 0) x c := inf_le_left
    have hm : Module.finrank F (K'.map (res (F := F) (T 0))) ≤ Module.finrank F ((K ⊓ cutH (F := F) (T 0) x c).map (res (F := F) (T 0))) :=
      Submodule.finrank_mono (Submodule.map_mono hle)
    have hnn := chainH_term_nonneg htd htm (fun i : Fin n => hu i.succ) (fun i : Fin n => T i.succ) c' K'
    by_cases h1 : (∀ i : Fin n, Inj (T i.succ) (w i)) ∧ ∀ i : Fin n, Live (hForm (F := F) (T i.succ) (w i)) (c' i) K'
    · rw [if_pos h1]
      have hle2 : (∏ i, wtu (u i) ((Fin.consEquiv fun _ : Fin (n + 1) => Row (r + 1) → Bool) (c, c') i)) * (pot td Full K' *
          ∏ i, tm⁻¹ ^ Module.finrank F (K'.map (res (F := F) (T i)))) ≤
          wtu (u 0) c * tm⁻¹ ^ Module.finrank F ((K ⊓ cutH (T 0) x c).map (res (F := F) (T 0))) *
          ((∏ i : Fin n, wtu (u i.succ) (c' i)) * (pot td Full K' * ∏ i : Fin n, tm⁻¹ ^ Module.finrank F (K'.map (res (F := F) (T i.succ))))) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        calc _ = wtu (u 0) c * tm⁻¹ ^ Module.finrank F (K'.map (res (F := F) (T 0))) *
            ((∏ i : Fin n, wtu (u i.succ) (c' i)) * (pot td Full K' * ∏ i : Fin n, tm⁻¹ ^ Module.finrank F (K'.map (res (F := F) (T i.succ))))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi1 hm) (wtu_nonneg (hu 0) c)) hnn
      split_ifs
      · exact hle2
      · exact mul_nonneg (mul_nonneg (wtu_nonneg (hu 0) c) (pow_nonneg (inv_nonneg.2 htm.le) _)) hnn
    · rw [if_neg h1, mul_zero]
      refine le_of_eq (if_neg fun h => h1 ⟨fun i => ?_, fun i => ?_⟩)
      · simpa using h.1 i.succ
      · simpa using h.2 i.succ
  · rw [if_neg h0]
    refine le_of_eq (sum_eq_zero fun c' _ => if_neg fun h => h0 ⟨?_, fun ρ hρ hle => ?_⟩)
    · simpa using h.1 0
    · have h2 := h.2 0 ρ (by simpa using hρ)
      refine h2 ?_
      rw [e c']
      exact (inf_le_left.trans (by simpa using hle))

theorem chain_finH (htd : 0 < td) (htm : 0 < tm) (htm1 : tm ≤ 1) {first : Bool} (n : ℕ) :
    ∀ (u : Fin n → ℝ) (w : Fin n → ℕ → ℝ) (_ : ∀ i, 0 ≤ u i) (_ : ∀ i, Paid F σ r td tm (u i) first (w i)) (T : Fin n → Finset σ), (∀ i j, i ≠ j → Disjoint (T i) (T j)) →
      ∀ K : Submodule F (σ → F), (first = true → ∀ i, Free (T i) K) →
      (avg fun ω : Fin n → σ → Bool × Lab (r + 1) => chainH td tm u T K ω) ≤ pot td Full K * ∏ i, w i #(T i) := by
  induction n with
  | zero =>
    intro u w _ _ T _ K _
    rw [avg_unique, Fin.prod_univ_zero, mul_one]
    unfold chainH
    rw [Fintype.sum_unique]
    simp only [Fin.prod_univ_zero, one_mul, mul_one]
    have hk : ∀ f : Fin 0 → Submodule F (σ → F), K ⊓ ⨅ i, f i = K := fun f => inf_iInf_fin0 K f
    rw [hk]
    split_ifs
    · exact le_rfl
    · exact pot_nonneg htd _ _
  | succ n ih =>
    intro u w hu hw T hT K hfree
    rw [avg_cons, Fin.prod_univ_succ]
    have hP : 0 ≤ ∏ i : Fin n, w i.succ #(T i.succ) := prod_nonneg fun i _ => (hw _).1 _
    have h1 : ∀ x : σ → Bool × Lab (r + 1), (avg fun ω : Fin n → σ → Bool × Lab (r + 1) => chainH td tm u T K (Fin.cons x ω)) ≤
        cubeH td tm (u 0) (T 0) K x * ∏ i : Fin n, w i.succ #(T i.succ) := fun x => by
      refine (avg_mono fun ω => chain_stepH htd htm htm1 hu T K x ω).trans ?_
      rw [avg_sum]
      unfold cubeH
      rw [sum_mul]
      refine sum_le_sum fun c _ => ?_
      by_cases h0 : Inj (T 0) x ∧ Live (hForm (F := F) (T 0) x) c (K ⊓ cutH (T 0) x c)
      · rw [avg_congr fun ω => if_pos h0, ← avg_mul_left]
        have hif : (if Set.InjOn (fun j => (x j).2) (T 0 : Set σ) ∧ Live (hForm (F := F) (T 0) x) c (kept (hForm (T 0) x) c K)
            then wtu (u 0) c * val td tm (T 0) (kept (hForm (T 0) x) c K) else 0) = wtu (u 0) c * val td tm (T 0) (K ⊓ cutH (F := F) (T 0) x c) :=
          if_pos h0
        rw [hif]
        have h2 := ih _ _ (fun i => hu i.succ) (fun i => hw i.succ) (fun i => T i.succ) (fun i j hij => hT _ _ fun h => hij (Fin.succ_injective _ h)) (K ⊓ cutH (F := F) (T 0) x c)
          (fun hf i => free_cut (hT _ _ (Fin.succ_ne_zero i)) (hfree hf i.succ) x c)
        refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (wtu_nonneg (hu 0) c) (pow_nonneg (inv_nonneg.2 htm.le) _))).trans (le_of_eq ?_)
        unfold Cube2.val
        ring
      · rw [avg_congr fun ω => if_neg h0, avg_zero]
        refine mul_nonneg ?_ hP
        split_ifs
        · exact mul_nonneg (wtu_nonneg (hu 0) c) (val_nonneg htd htm _ _)
        · exact le_rfl
    refine (avg_mono h1).trans ?_
    rw [← avg_mul_right, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hw 0).2 (T 0) K fun hf => (hfree hf 0).map) hP

/-! ## One part -/

/-- The cut of a part: β gives the cubes. -/
noncomputable def cutQ {M : ℕ} (β : σ → Fin M) (ω : σ → Bool × Lab (r + 1)) (c : Fin M → Row (r + 1) → Bool) : Submodule F (σ → F) :=
  ⨅ b, cutH (F := F) ({j | β j = b} : Finset σ) ω (c b)

/-- Labels differ in each cube, and no sum of Z vanishes on K. -/
def LiveQ {M : ℕ} (β : σ → Fin M) (ω : σ → Bool × Lab (r + 1)) (c : Fin M → Row (r + 1) → Bool) (K : Submodule F (σ → F)) : Prop :=
  (∀ b, Inj ({j | β j = b} : Finset σ) ω) ∧ ∀ b, Live (hForm (F := F) ({j | β j = b} : Finset σ) ω) (c b) K

theorem hForm_congr {T : Finset σ} {ω ω' : σ → Bool × Lab (r + 1)} (h : ∀ j ∈ T, ω j = ω' j) :
    (hForm T ω : Row (r + 1) → (σ → F) →ₗ[F] F) = hForm T ω' := funext fun ρ => by
  unfold hForm
  exact sum_congr rfl fun j hj => by rw [h j hj]

/-- **One part.** -/
theorem part_paidH (htd : 0 < td) (htm : 0 < tm) (htm1 : tm ≤ 1) {first : Bool} {M : ℕ} {u : Fin M → ℝ} {w : Fin M → ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, Paid F σ r td tm (u i) first (w i)) (β : σ → Fin M) (K : Submodule F (σ → F)) (hfirst : first = true → K = ⊤) :
    (avg fun ω : σ → Bool × Lab (r + 1) => ∑ c : Fin M → Row (r + 1) → Bool, if LiveQ β ω c (K ⊓ cutQ β ω c) then
      (∏ b, wtu (u b) (c b)) * pot (td * tm) Full (K ⊓ cutQ (F := F) β ω c) else 0) ≤
      pot td Full K * ∏ b, w b #{j | β j = b} := by
  set T : Fin M → Finset σ := fun b => {j | β j = b} with hT
  have hmem : ∀ b j, j ∈ T b ↔ β j = b := fun b j => by simp [hT]
  have hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j) := fun i j hij => by
    rw [disjoint_left]
    intro x hx hx'
    exact hij (((hmem _ _).1 hx).symm.trans ((hmem _ _).1 hx'))
  let g : σ → Fin M × σ := fun j => (β j, j)
  have hg : Function.Injective g := fun a b h => congrArg Prod.snd h
  -- one draw, or a draw for each cube
  have hspread : (avg fun ω : σ → Bool × Lab (r + 1) => chainH td tm u T K fun _ => ω) =
      avg fun W : Fin M → σ → Bool × Lab (r + 1) => chainH td tm u T K W := by
    rw [← avg_comp g hg, ← avg_equiv (Equiv.curry (Fin M) σ (Bool × Lab (r + 1))).symm]
    refine avg_congr fun W => ?_
    have hcut : ∀ b c, cutH (F := F) (T b) (((Equiv.curry (Fin M) σ (Bool × Lab (r + 1))).symm W) ∘ g) c = cutH (T b) (W b) c := fun b c => by
      unfold cutH
      rw [hForm_congr (T := T b) (ω' := W b) fun j hj => by
        show W (β j) j = W b j
        rw [(hmem _ _).1 hj]]
    have hrow : ∀ b, (hForm (T b) (((Equiv.curry (Fin M) σ (Bool × Lab (r + 1))).symm W) ∘ g) : Row (r + 1) → (σ → F) →ₗ[F] F) = hForm (T b) (W b) :=
      fun b => hForm_congr fun j hj => by
        show W (β j) j = W b j
        rw [(hmem _ _).1 hj]
    have hinj : ∀ b, Inj (T b) (((Equiv.curry (Fin M) σ (Bool × Lab (r + 1))).symm W) ∘ g) ↔ Inj (T b) (W b) := fun b => by
      have he : ∀ j ∈ T b, (((Equiv.curry (Fin M) σ (Bool × Lab (r + 1))).symm W) ∘ g) j = W b j := fun j hj => by
        show W (β j) j = W b j
        rw [(hmem _ _).1 hj]
      exact Set.EqOn.injOn_iff fun j hj => congrArg Prod.snd (he j hj)
    have hK' : ∀ c : Fin M → Row (r + 1) → Bool, K ⊓ ⨅ i, cutH (F := F) (T i) (((Equiv.curry (Fin M) σ (Bool × Lab (r + 1))).symm W) ∘ g) (c i) =
        K ⊓ ⨅ i, cutH (T i) (W i) (c i) := fun c => by simp only [hcut]
    unfold chainH
    beta_reduce
    refine sum_congr rfl fun c _ => ?_
    rw [hK' c]
    simp only [hrow, hinj]
    congr!
  have hmain := chain_finH (r := r) htd htm htm1 M u w hu hw T hdis K (fun hf i => by rw [hfirst hf]; exact free_top _)
  rw [← hspread] at hmain
  refine (avg_mono fun ω => ?_).trans hmain
  unfold chainH
  refine sum_le_sum fun c _ => ?_
  by_cases h : LiveQ β ω c (K ⊓ cutQ β ω c)
  · rw [if_pos h]
    have h' : (∀ i, Inj (T i) ω) ∧ ∀ i, Live (hForm (F := F) (T i) ω) (c i) (K ⊓ ⨅ i, cutH (T i) ω (c i)) := h
    rw [if_pos h']
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => wtu_nonneg (hu _) _)
    exact pot_split htd htm htm1 T (fun j => ⟨β j, (hmem _ _).2 rfl⟩) _
  · rw [if_neg h]
    split_ifs
    · exact chainH_term_nonneg htd htm hu T c _
    · exact le_rfl

end KL.Dist
