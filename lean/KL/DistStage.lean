-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistStage.lean: dealings in turn, the mixes last (MATRIX.md), for any first sums and blocks. -/
import Theory.Cube2.Block
import Theory.Cube2.Rows
import Theory.Cube.TkmMoment
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

variable {F σ Λ J B Ω Μ Ω' : Type} [Field F] [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Λ] [Nonempty Λ] [Fintype J] [DecidableEq J] [DecidableEq B]
  [Fintype Ω] [Fintype Μ] [Fintype Ω'] {v : ℕ} {θ q t t' C C' : ℝ} {ρ h : ℕ → ℝ} {first : Bool} {φ : Λ → F}

noncomputable def live (lam : J → (σ → F) →ₗ[F] F) (x : σ → F) (o : J) : Bool := decide (lam o x ≠ 0)
def zs (c : J → Bool) : Finset J := {o | c o = true}
/-- A dealing (first sums, blocks, letters) lets x pass, and its live first sums are in the range R. -/
def Ev (φ : Λ → F) (lam : Ω → J → (σ → F) →ₗ[F] F) (blk : Μ → J → B) (R : Μ → (J → Bool) → Prop) (z : Ω × Μ × (J → Fin v → Λ)) (x : σ → F) : Prop :=
  R z.2.1 (live (lam z.1) x) ∧ ∀ b k, ∑ o, (if blk z.2.1 o = b then lam z.1 o x * φ (z.2.2 o k) else 0) = 0
/-- What the mix leaves of a set of live first sums. -/
noncomputable def mixW (h : ℕ → ℝ) (blk : Μ → J → B) (R : Μ → (J → Bool) → Prop) (c : J → Bool) : ℝ :=
  avg fun μ => if R μ c then ∏ b ∈ (zs c).image (blk μ), h #{o ∈ zs c | blk μ o = b} else 0
/-- The first sums take the potential at t to that at t' for C, each live set weighed by g. -/
def Stage (lam : Ω → J → (σ → F) →ₗ[F] F) (g : (J → Bool) → ℝ) (t t' : ℝ) (first : Bool) (C : ℝ) : Prop :=
  ∀ K : Submodule F (σ → F), (first = true → K = ⊤) →
    (avg fun ω => ∑ c, if Live (lam ω) c (kept (lam ω) c K) then g c * pot t' Full (kept (lam ω) c K) else 0) ≤ pot t Full K * C
/-- Whatever mixes W wait from before, E has a full word with chance C times the potential. -/
def Bound (θ : ℝ) (E : Ω' → (σ → F) → Prop) (t : ℝ) (first : Bool) (C : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] (W : X → Submodule F (σ → F)) (good : (σ → F) → Prop) (A : ℝ), 0 ≤ A → (∀ x, good x → Full x) →
    (∀ good' : (σ → F) → Prop, (∀ x, good' x → good x) → ∀ K, (avg fun ξ => pot θ good' (K ⊓ W ξ)) ≤ pot θ good' K * A) →
    ∀ K : Submodule F (σ → F), (first = true → K = ⊤) →
      (avg fun z => avg fun ξ => if ∃ x ∈ K ⊓ W ξ, good x ∧ E z x then (1 : ℝ) else 0) ≤ pot t Full K * (A * C)

theorem not_full : ¬ Full (0 : σ → F) := fun h => h (Classical.arbitrary σ) rfl

theorem Bound.base (hθ : 0 < θ) (hθ1 : θ ≤ 1) : Bound θ (fun (_ : Unit) (_ : σ → F) => True) θ false θ := by
  intro X _ W good A hA hg hW K _
  rw [avg_unique]
  refine (avg_mono (g := fun ξ => θ * pot θ good (K ⊓ W ξ)) fun ξ => ?_).trans ?_
  · split_ifs with hE
    · obtain ⟨x, hx, h1, -⟩ := hE
      exact one_le_pot hθ hθ1 (fun h0 => not_full (hg _ h0)) ⟨x, hx, h1⟩
    · exact mul_nonneg hθ.le (pot_nonneg hθ _ _)
  · rw [← avg_mul_left]
    refine (mul_le_mul_of_nonneg_left ((hW good (fun _ h => h) K).trans (mul_le_mul_of_nonneg_right (pot_mono hθ hg K) hA)) hθ.le).trans_eq (by ring)

theorem one_le_blk (c : J → Bool) (blk : J → B) {b : B} (hb : b ∈ (zs c).image blk) : 1 ≤ #{o ∈ zs c | blk o = b} := by
  obtain ⟨o, ho, rfl⟩ := mem_image.1 hb
  exact card_pos.2 ⟨o, mem_filter.2 ⟨ho, rfl⟩⟩

noncomputable def cutM (φ : Λ → F) (lam : J → (σ → F) →ₗ[F] F) (blk : Μ → J → B) (R : Μ → (J → Bool) → Prop) (c : J → Bool) (m : Μ × (J → Fin v → Λ)) :
    Submodule F (σ → F) := if R m.1 c then ⨅ b : ↥((zs c).image (blk m.1)), cutB φ (LinearMap.pi lam) (blk m.1) m.2 b.1 else ⊥

variable (hθ : 0 < θ) (hq : 0 ≤ q) (hφ : ∀ a, (#{l | φ l = a} : ℝ) ≤ q * Fintype.card Λ) (hρ : Rho φ ρ) (hh : Pays θ q ρ v (Fintype.card σ) h)
include hh in
theorem mixW_nonneg (blk : Μ → J → B) (R : Μ → (J → Bool) → Prop) (c : J → Bool) : 0 ≤ mixW h blk R c := avg_nonneg fun μ => by
  split_ifs
  · exact prod_nonneg fun b hb => (hh _ (one_le_blk c _ hb)).1
  · exact le_rfl
include hθ hq hφ hρ hh
/-- **The mix** (section 2). -/
theorem mix_pot (lam : J → (σ → F) →ₗ[F] F) (blk : Μ → J → B) (R : Μ → (J → Bool) → Prop) (c : J → Bool) (good : (σ → F) → Prop)
    (hg : ∀ x, good x → Full x ∧ live lam x = c) (K : Submodule F (σ → F)) :
    (avg fun m : Μ × (J → Fin v → Λ) => pot θ good (K ⊓ cutM φ lam blk R c m)) ≤ pot θ good K * mixW h blk R c := by
  rw [avg_prod, mixW, avg_mul_left]
  refine avg_mono fun μ => ?_
  by_cases hR : R μ c
  · simp only [cutM, if_pos hR]
    refine le_trans (le_of_eq (spread φ (LinearMap.pi lam) (blk μ) _ v (fun c => pot θ good (K ⊓ ⨅ b, c b)))) ?_
    refine le_trans (chain hθ good (fun (b : ↥((zs c).image (blk μ))) (ω : J → Fin v → Λ) => cutB φ (LinearMap.pi lam) (blk μ) ω b.1)
      (fun b => h #{o ∈ zs c | blk μ o = b.1}) (fun b => (hh _ (one_le_blk c _ b.2)).1)
      (fun b K' => block_bound2 hθ good φ hq hφ hρ v (hh _ (one_le_blk c _ b.2)).1 _ (blk μ) b.1 (zs c) (one_le_blk c _ b.2)
        (by rw [Module.finrank_fintype_fun_eq_card]; exact (hh _ (one_le_blk c _ b.2)).2)
        (fun x hx => by rw [← (hg x hx).2]; simp [zs, live]) K') K) ?_
    rw [Finset.prod_coe_sort _ (fun b => h #{o ∈ zs c | blk μ o = b})]
  · simp only [cutM, if_neg hR, inf_bot_eq, mul_zero]
    rw [pot, if_neg, avg_zero]
    rintro ⟨x, hx, h1⟩
    exact not_full ((Submodule.mem_bot F).1 hx ▸ (hg x h1).1)

/-- **One dealing more**, before the others. -/
theorem Bound.step {lam : Ω → J → (σ → F) →ₗ[F] F} {blk : Μ → J → B} {R : Μ → (J → Bool) → Prop} {E : Ω' → (σ → F) → Prop} (hC' : 0 ≤ C')
    (hS : Stage lam (mixW h blk R) t t' first C) (hE : Bound θ E t' false C') :
    Bound θ (fun (z : (Ω × Μ × (J → Fin v → Λ)) × Ω') x => Ev φ lam blk R z.1 x ∧ E z.2 x) t first (C * C') := by
  intro X _ W good A hA hg hW K hK
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hS K hK) (mul_nonneg hA hC')).trans_eq (by ring))
  rw [avg_prod, avg_prod, avg_mul_right]
  refine avg_mono fun ω => ?_
  rw [avg_swap, sum_mul]
  refine (avg_mono (g := fun z => ∑ c, if Live (lam ω) c (kept (lam ω) c K) then avg fun ξ : X × Μ × (J → Fin v → Λ) =>
    if ∃ x ∈ kept (lam ω) c K ⊓ (W ξ.1 ⊓ cutM φ (lam ω) blk R c ξ.2), (good x ∧ live (lam ω) x = c) ∧ E z x then (1 : ℝ) else 0 else 0) fun z => ?_).trans ?_
  · rw [avg_swap]
    refine le_trans (b := avg fun ξ : X × Μ × (J → Fin v → Λ) => ∑ c, if Live (lam ω) c (kept (lam ω) c K) then
      (if ∃ x ∈ kept (lam ω) c K ⊓ (W ξ.1 ⊓ cutM φ (lam ω) blk R c ξ.2), (good x ∧ live (lam ω) x = c) ∧ E z x then (1 : ℝ) else 0) else 0) ?_ ?_
    · rw [avg_prod]
      refine avg_mono fun ξ => avg_mono fun m => ?_
      have nn : ∀ (P Q : Prop) [Decidable P] [Decidable Q], 0 ≤ (if P then (if Q then (1 : ℝ) else 0) else 0) := fun P Q _ _ => by split_ifs <;> norm_num
      split_ifs with hx
      · obtain ⟨x, hx, h1, ⟨h2, h3⟩, h4⟩ := hx
        have hk : x ∈ kept (lam ω) (live (lam ω) x) K := (mem_kept _ _ _ _).2 ⟨hx.1, fun i hi => by simpa [live] using hi⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (fun c _ => nn _ _) (mem_univ (live (lam ω) x)))
        have hl : Live (lam ω) (live (lam ω) x) (kept (lam ω) (live (lam ω) x) K) := fun i hi hle => by
          have := hle hk; simp [live] at hi this; exact hi this
        rw [if_pos hl, if_pos]
        refine ⟨x, ⟨hk, hx.2, ?_⟩, ⟨h1, rfl⟩, h4⟩
        show x ∈ cutM φ (lam ω) blk R _ m
        rw [cutM, if_pos h2]
        exact (Submodule.mem_iInf _).2 fun b => (mem_cutB _ _ _ _ _ _).2 fun k => h3 b k
      · exact sum_nonneg fun c _ => nn _ _
    · rw [avg_sum]
      refine sum_le_sum fun c _ => ?_
      split_ifs
      · exact le_rfl
      · exact avg_zero.le
  · rw [avg_sum]
    refine sum_le_sum fun c _ => ?_
    split_ifs
    · have g0 := mixW_nonneg hh blk R c
      refine le_trans (le_of_eq ?_) ((hE (X × Μ × (J → Fin v → Λ)) (fun ξ => W ξ.1 ⊓ cutM φ (lam ω) blk R c ξ.2) (fun x => good x ∧ live (lam ω) x = c)
        (A * mixW h blk R c) (mul_nonneg hA g0) (fun x hx => hg x hx.1) (fun good' hg' K' => ?_) (kept (lam ω) c K) (by simp)).trans_eq (by ring))
      · congr!
      · rw [avg_prod, ← mul_assoc]
        refine le_trans (avg_mono fun ξ => ?_) (le_trans (avg_mul_right _ _).ge (mul_le_mul_of_nonneg_right (hW good' (fun x hx => (hg' x hx).1) K') g0))
        simp only [← inf_assoc]
        exact mix_pot hθ hq hφ hρ hh _ blk R c good' (fun x hx => ⟨hg x (hg' x hx).1, (hg' x hx).2⟩) _
    · rw [avg_zero, zero_mul]

/-- The first v of 16 letters. -/
def front (v : Fin 17) (z : Ω × Μ × (J → Fin 16 → Λ)) : Ω × Μ × (J → Fin v → Λ) := (z.1, z.2.1, fun o k => z.2.2 o (k.castLE (Nat.le_of_lt_succ v.2)))
omit hθ hq hφ hρ hh in
theorem avg_front (v : Fin 17) (f : Ω × Μ × (J → Fin v → Λ) → ℝ) : (avg fun z => f (front v z)) = avg f := by
  simp only [avg_prod]
  exact avg_congr fun ω => avg_congr fun μ => Tkm.avg_comp_pi _ (Fin.castLE_injective _) fun l => f (ω, μ, l)
omit hθ hq hφ hρ hh in
theorem Bound.share_le {E : Ω' → (σ → F) → Prop} (hE : Bound θ E t first C) : share (fun z => ∃ x, Full x ∧ E z x) ≤ t⁻¹ ^ Fintype.card σ * C := by
  have := hE Unit (fun _ => ⊤) Full 1 zero_le_one (fun _ h => h) (fun _ _ K => by simp [avg_unique]) ⊤ fun _ => rfl
  rw [pot, if_pos ⟨fun _ => 1, trivial, fun _ => one_ne_zero⟩, finrank_top, Module.finrank_fintype_fun_eq_card, one_mul] at this
  refine le_trans (le_of_eq (avg_congr fun z => ?_)) this
  rw [avg_unique]; simp
end KL.Dist
