-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistCell.lean: three dealings in any order on one support (MATRIX.md). -/
import KL.DistDeal
import KL.DistMix
import KL.DistCube
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 2000
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

/-- A dealing: M cubes of 2^(r+1) slots, B blocks of c first sums. -/
structure Dl where
  (M r B c : ℕ)
  room : M * (r + 1 + 1) ≤ B * c
/-- The number of a first sum: cube (k + 1) + q. -/
def Dl.emb (P : Dl) : Fst P.M P.r ↪ Fin (P.B * P.c) :=
  (((Equiv.refl _).prodCongr finSuccEquivLast.symm).trans finProdFinEquiv).toEmbedding.trans (Fin.castLEEmb P.room)
/-- What a dealing draws: slots and flips, the mix, the letters. -/
abbrev Dr (ι Λ : Type) (P : Dl) := Sd ι P.M P.r × (Fin (P.B * P.c) ≃ Fin P.B × Fin P.c) × (Fst P.M P.r → Fin 16 → Λ)

/-- A run of numbers a..b of live inputs costs at most C. -/
def Run (pa : Bool) (S : ℕ) (P : Dl) (h : ℕ → ℝ) (s s' : ℕ) (td tm : ℝ) (first : Bool) (a b : ℕ) (C : ℝ) : Prop :=
  ∃ (η η' G : ℝ) (w w' : ℕ → ℝ), 0 ≤ η ∧ η' ≤ 1 ∧ η ≤ 1 ∧ (1 - η) * (b / (P.B * P.c : ℕ)) + η ≤ η' ∧ 0 ≤ G ∧
    (∀ n ∈ Icc a b, ∃ z, 0 < z ∧ mix P.B P.c h z n ≤ G * η ^ n) ∧ WeighH pa P.r td tm η first w ∧ WeighH pa P.r td tm η' first w' ∧
    G * (cf S P.M P.r s w * cf S P.M P.r s' w') ≤ C
/-- So does a range that runs cover. -/
def Dealt (pa : Bool) (S : ℕ) (P : Dl) (h : ℕ → ℝ) (s s' : ℕ) (td tm : ℝ) (first : Bool) (R : ℕ × ℕ) (C : ℝ) : Prop :=
  0 < tm ∧ tm ≤ 1 ∧ 0 ≤ C ∧ ∃ (n : ℕ) (a b : ℕ → ℕ) (U : ℕ → ℝ), (∀ m ∈ Icc R.1 R.2, ∃ i < n, m ∈ Icc (a i) (b i)) ∧
    (∀ i < n, Run pa S P h s s' td tm first (a i) (b i) (U i)) ∧ ∑ i ∈ range n, U i ≤ C
/-- The dealings in this order. -/
def Turn (v : ℕ) (pa : Bool) (S : ℕ) (q : ℝ) (ρ : ℕ → ℝ) (s s' : ℕ) (U : ℝ) (P Q R : Dl × ℕ × ℕ) : Prop :=
  ∃ (t0 t1 t2 C0 C1 C2 : ℝ) (h : ℕ → ℝ), Pays (1 * t0 * t1 * t2) q ρ v (s + s') h ∧ (∀ j, 0 ≤ h j) ∧ Antitone h ∧ 0 < t0 ∧ t0 ≤ 1 ∧
    Dealt pa S P.1 h s s' (1 * t0) 1 true P.2 C0 ∧ Dealt pa S Q.1 h s s' (1 * t0 * 1) t1 false Q.2 C1 ∧ Dealt pa S R.1 h s s' (1 * t0 * 1 * t1) t2 false R.2 C2 ∧
    t0⁻¹ ^ (s + s') * (C0 * (C1 * (C2 * (t0 * t1 * t2)))) ≤ U
def Cov (v : ℕ) (pa : Bool) (S : ℕ) (q : ℝ) (ρ : ℕ → ℝ) (s s' : ℕ) (U : ℝ) (P Q R : Dl × ℕ × ℕ) : Prop :=
  let T := Turn v pa S q ρ s s' U; T P Q R ∨ T P R Q ∨ T Q P R ∨ T Q R P ∨ T R P Q ∨ T R Q P

variable {F ι Λ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype Λ] [Nonempty Λ] {s s' : ℕ} {φ : Λ → F} {q : ℝ} {ρ : ℕ → ℝ} {pa : Bool} {v : Fin 17}

def pairE (P : Dl) : Dr ι Λ P × Dr ι Λ P ≃ (Sd ι P.M P.r × Sd ι P.M P.r) × ((Fin (P.B * P.c) ≃ Fin P.B × Fin P.c) × (Fin (P.B * P.c) ≃ Fin P.B × Fin P.c)) ×
    (Fst P.M P.r ⊕ Fst P.M P.r → Fin 16 → Λ) where
  toFun z := ((z.1.1, z.2.1), (z.1.2.1, z.2.2.1), Sum.elim z.1.2.2 z.2.2.2)
  invFun y := ((y.1.1, y.2.1.1, fun o => y.2.2 (.inl o)), y.1.2, y.2.1.2, fun o => y.2.2 (.inr o))
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Prod.ext rfl (funext fun o => by cases o <;> rfl))
/-- x passes the dealing, and the number of its live inputs lies in the range. -/
def Pass (v : Fin 17) (φ : Λ → F) (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι) (P : Dl × ℕ × ℕ) (z : Dr ι Λ P.1 × Dr ι Λ P.1) : (Fin s ⊕ Fin s' → F) → Prop :=
  Ev φ (lam2 uu uu') (fun μ o => (spot P.1.emb μ o).1) (Rng P.1.emb P.2.1 P.2.2) (front v (pairE P.1 z))

noncomputable def T3 {A B C V : Type} [Fintype A] [Fintype B] [Fintype C] (g : V → Prop) (a : A → V → Prop) (b : B → V → Prop) (c : C → V → Prop) : ℝ :=
  avg fun x => avg fun y => share fun z => ∃ v, g v ∧ a x v ∧ b y v ∧ c z v
section
variable {A B C V : Type} [Fintype A] [Fintype B] [Fintype C] (g : V → Prop) (a : A → V → Prop) (b : B → V → Prop) (c : C → V → Prop)
theorem T3_left : T3 g a b c = T3 g b a c := (avg_swap _).trans (avg_congr fun _ => avg_congr fun _ => congrArg share (funext fun _ => by grind))
theorem T3_right : T3 g a b c = T3 g a c b := avg_congr fun _ => (avg_swap _).trans (avg_congr fun _ => congrArg share (funext fun _ => by grind))
end

variable [Nonempty (Fin s ⊕ Fin s')] (hF : BigChar F) (hq : 0 ≤ q) (hφ : ∀ a, (#{l | φ l = a} : ℝ) ≤ q * Fintype.card Λ) (hρ : Rho φ ρ)
  (hP : pa = true → ∀ r td tm, 0 < td → td ≤ 1 → 0 < tm → Para F (Fin s ⊕ Fin s') r td tm) (uu : Fin s ↪ ι) (uu' : Fin s' ↪ ι)
include hF hP in
theorem Dealt.stage {P : Dl} {h : ℕ → ℝ} {td tm C : ℝ} {first : Bool} {R : ℕ × ℕ} (hne : Nonempty (ι ≃ Fin P.M × Lab (P.r + 1))) (htd : 0 < td) (htd1 : td ≤ 1)
    (h0 : ∀ j, 0 ≤ h j) (ha : Antitone h) (hD : Dealt pa (Fintype.card ι) P h s s' td tm first R C) :
    Stage (lam2 (F := F) (M := P.M) (r := P.r) uu uu') (mixW h (fun (μ : (Fin (P.B * P.c) ≃ Fin P.B × Fin P.c) × (Fin (P.B * P.c) ≃ Fin P.B × Fin P.c)) o =>
      (spot P.emb μ o).1) (Rng P.emb R.1 R.2)) td (td * tm) first C := by
  obtain ⟨htm, htm1, -, n, a, b, U, hc, hr, hU⟩ := hD
  choose! η η' G w w' h1 h2 h3 h4 h5 h6 h7 h8 h9 using hr
  have p1 : ∀ i < n, 0 ≤ η' i := fun i hi => le_trans (add_nonneg (mul_nonneg (sub_nonneg.2 (h3 i hi)) (by positivity)) (h1 i hi)) (h4 i hi)
  intro K hK
  refine (Stage.sum (mul_pos htd htm) (range n) (G := G) (fun i hi => h5 i (mem_range.1 hi)) (fun c => ?_) (fun i hi => have hi := mem_range.1 hi
    stage_eta hne htd htm htm1 uu uu' (h1 i hi) (p1 i hi) (paid hF htd htm htm1 (h1 i hi) (h3 i hi) (fun e => hP e _ _ _ htd htd1 htm) (h7 i hi))
      (paid hF htd htm htm1 (p1 i hi) (h2 i hi) (fun e => hP e _ _ _ htd htd1 htm) (h8 i hi))) K hK).trans
    (mul_le_mul_of_nonneg_left ((sum_le_sum fun i hi => h9 i (mem_range.1 hi)).trans hU) (pot_nonneg htd _ _))
  refine le_trans ?_ (sum_le_sum fun i hi => have hi := mem_range.1 hi
    mixW_le (Fintype.card_fin _) h0 ha P.emb (h1 i hi) (h3 i hi) (h4 i hi) (h5 i hi) (h6 i hi) c)
  unfold mixW
  rw [← avg_sum]
  refine avg_mono fun μ => ?_
  have X0 : 0 ≤ ∏ b ∈ (zs c).image fun o => (spot P.emb μ o).1, h #{o ∈ zs c | (spot P.emb μ o).1 = b} := prod_nonneg fun _ _ => h0 _
  generalize ∏ b ∈ (zs c).image fun o => (spot P.emb μ o).1, h #{o ∈ zs c | (spot P.emb μ o).1 = b} = X at *
  have nn : ∀ i ∈ range n, 0 ≤ if Rng P.emb (a i) (b i) μ c then X else 0 := fun i _ => by split_ifs; exacts [X0, le_rfl]
  split_ifs with hR
  · obtain ⟨i, hi, hm⟩ := hc _ hR
    exact le_trans (if_pos hm).ge (single_le_sum nn (mem_range.2 hi))
  · exact sum_nonneg nn

variable {P Q R : Dl × ℕ × ℕ} {U : ℝ} (nP : Nonempty (ι ≃ Fin P.1.M × Lab (P.1.r + 1))) (nQ : Nonempty (ι ≃ Fin Q.1.M × Lab (Q.1.r + 1)))
  (nR : Nonempty (ι ≃ Fin R.1.M × Lab (R.1.r + 1)))
include hF hq hφ hρ hP nP nQ nR
theorem Turn.le (hT : Turn v pa (Fintype.card ι) q ρ s s' U P Q R) : T3 Full (Pass v φ uu uu' P) (Pass v φ uu uu' Q) (Pass v φ uu uu' R) ≤ U := by
  obtain ⟨t0, t1, t2, C0, C1, C2, h, hh, h0, ha, p0, p1, d0, d1, d2, hU⟩ := hT
  have a1 := d1.1; have a2 := d2.1; have b1 := d1.2.1; have b2 := d2.2.1
  have c01 : t0 * t1 ≤ 1 := mul_le_one₀ p1 a1.le b1
  have hθ : 0 < 1 * t0 * 1 * t1 * t2 := by positivity
  have hθ1 : 1 * t0 * 1 * t1 * t2 ≤ 1 := by simpa using mul_le_one₀ c01 a2.le b2
  have hh : Pays (1 * t0 * 1 * t1 * t2) q ρ v (Fintype.card (Fin s ⊕ Fin s')) h := by simpa using hh
  have := (Bound.step hθ hq hφ hρ hh (mul_nonneg d1.2.2.1 (mul_nonneg d2.2.2.1 hθ.le)) (d0.stage hF hP uu uu' nP (by positivity) (by linarith) h0 ha)
    (Bound.step hθ hq hφ hρ hh (mul_nonneg d2.2.2.1 hθ.le) (d1.stage hF hP uu uu' nQ (by positivity) (by linarith) h0 ha)
      (Bound.step hθ hq hφ hρ hh hθ.le (d2.stage hF hP uu uu' nR (by positivity) (by linarith) h0 ha) (Bound.base hθ hθ1)))).share_le
  refine le_trans (ge_of_eq ?_) (this.trans (by simpa using hU))
  rw [share, avg_prod, ← avg_front, ← avg_equiv (pairE P.1)]
  refine avg_congr fun x => ?_
  rw [avg_prod, ← avg_front, ← avg_equiv (pairE Q.1)]
  refine avg_congr fun y => ?_
  rw [avg_prod, ← avg_front, ← avg_equiv (pairE R.1)]
  refine avg_congr fun z => ?_
  rw [avg_unique]
  simp only [Pass, and_true]
  congr!

/-- **One support, one triple of ranges.** -/
theorem Cov.le (hT : Cov v pa (Fintype.card ι) q ρ s s' U P Q R) : T3 Full (Pass v φ uu uu' P) (Pass v φ uu uu' Q) (Pass v φ uu uu' R) ≤ U := by
  rcases hT with h | h | h | h | h | h
  · exact h.le hF hq hφ hρ hP uu uu' nP nQ nR
  · rw [T3_right]; exact h.le hF hq hφ hρ hP uu uu' nP nR nQ
  · rw [T3_left]; exact h.le hF hq hφ hρ hP uu uu' nQ nP nR
  · rw [T3_left, T3_right]; exact h.le hF hq hφ hρ hP uu uu' nQ nR nP
  · rw [T3_right, T3_left]; exact h.le hF hq hφ hρ hP uu uu' nR nP nQ
  · rw [T3_right, T3_left, T3_right]; exact h.le hF hq hφ hρ hP uu uu' nR nQ nP
end KL.Dist
