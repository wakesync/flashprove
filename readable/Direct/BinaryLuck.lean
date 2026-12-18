-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Fresh coins in E catch a polynomial that isn't 0. -/
import KL.BinLaw
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Bin Finset Function
variable {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {counts : List ℕ} {n d : ℕ}

/-- Element i of n, and column i of n columns of bits, as made of these strings. -/
abbrev element (n : ℕ) (s : ℕ → ℕ) (i : ℕ) : E := Bin.ext ((Made.ext n).val gen s) [i]
abbrev column (n : ℕ) (s : ℕ → ℕ) (i : ℕ) : E := ∑ k ∈ range 128, ((Made.lanes n).val gen s [k, i]).valMinAbs * (y ^ (k / 64) * x ^ (k % 64))

theorem poly_catch {w : ℕ} (hw : w ≤ 128) (place : Fin n × Fin w → ℕ × ℕ) (inj : Injective place)
    (inside : ∀ i, (place i).2 < 256 * counts.getD (place i).1 0) {f : (Fin n → E) → E} (deg : Deg d f) :
    Pr counts (fun raw => ¬ (f (fun i => coinE w fun b => (raw (place (i, b)).1 ((place (i, b)).2 / 256)).testBit ((place (i, b)).2 % 256)) = 0 →
      ∀ c, f c = 0)) ≤ up (d / 2 ^ w) := by
  classical
  simp only [Classical.not_imp]
  refine Pr_unless fun no => (law_coins hw place inj inside (f · = 0)).trans_le (up_mono ?_)
  obtain ⟨P, hP, hv⟩ := deg
  have := MvPolynomial.schwartz_zippel_totalDegree (p := P) (by rintro rfl; exact no fun c => by simp [hv]) (univ.image (coinE w))
  rw [card_image_of_injective _ (coinE_inj hw), card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  rw [Fintype.card_fin]
  push_cast at this
  refine le_trans ?_ (this.trans (by gcongr))
  simp only [hv]; convert le_rfl
theorem elements_catch {f : (Fin n → E) → E} (deg : Deg d f) :
    Pr [n] (fun raw => ¬ (f (element gen n (raw 0) ·) = 0 → ∀ c, f c = 0)) ≤ up (d / 2 ^ 127) := by
  have small (b : Fin coinBits) : b.1 < 127 := b.2
  simp only [element, fun (i : Fin n) => ext_val gen i.2]
  refine poly_catch (w := coinBits) (by decide) (fun q => (0, 256 * q.1 + q.2)) (fun a b e => ?_) (fun a => ?_) deg
  · have := small a.2; have := small b.2; have := congrArg Prod.snd e
    exact Prod.ext (Fin.ext (by dsimp only at this; omega)) (Fin.ext (by dsimp only at this; omega))
  · have := small a.2; have := a.1.2; simp only [List.getD_cons_zero]; omega
/-- One element from each of n runs. -/
theorem runs_catch {f : (Fin n → E) → E} (deg : Deg d f) :
    Pr (List.replicate n 1) (fun raw => ¬ (f (fun i => element gen 1 (raw i) 0) = 0 → ∀ c, f c = 0)) ≤ up (d / 2 ^ 127) := by
  simp only [element, ext_val gen one_pos]
  refine poly_catch (w := coinBits) (by decide) (fun q => (q.1, 256 * 0 + q.2)) (fun a b e => ?_) (fun a => ?_) deg
  · exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (by simpa using congrArg Prod.snd e))
  · have : a.2.1 < 127 := a.2.2
    simp; omega
theorem columns_catch {count : ℕ} (fit : n ≤ 32 * (count / 16)) {f : (Fin n → E) → E} (deg : Deg d f) :
    Pr [count] (fun raw => ¬ (f (column gen n (raw 0) ·) = 0 → ∀ c, f c = 0)) ≤ up (d / 2 ^ 128) := by
  simp only [column, fun (i : Fin n) => column_val gen i.2]
  refine poly_catch le_rfl (fun q => (0, lane q.2 q.1)) (fun a b e => ?_) (fun a => ?_) deg
  · have := a.2.2; have := b.2.2; have := congrArg Prod.snd e
    exact Prod.ext (Fin.ext (by dsimp only [lane] at this; omega)) (Fin.ext (by dsimp only [lane] at this; omega))
  · have := a.2.2; have := a.1.2; simp only [List.getD_cons_zero, lane]; omega

/-- A family of affine forms in the first m coins costs as one form. -/
theorem affine_of {coin : Raw → ℕ → E} {q} (h : ∀ {f : (Fin n → E) → E}, Deg 1 f → Pr counts (fun raw => ¬ (f (coin raw ·) = 0 → ∀ c, f c = 0)) ≤ q)
    {J : Type} {m : ℕ} (le : m ≤ n) (c : J → E) (a : J → ℕ → E) :
    Pr counts (fun raw => ¬ ((∀ j, c j + ∑ i ∈ range m, coin raw i * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < m, a j i = 0)) ≤ q := by
  simp only [Classical.not_imp] at *
  refine Pr_unless fun no => ?_
  obtain ⟨j, no⟩ := not_forall.1 no
  let at' (v : Fin n → E) (i : ℕ) : E := if h : i < n then v ⟨i, h⟩ else 0
  refine (Pr_mono fun raw g => ⟨?_, fun all => no ?_⟩).trans (h (f := fun v => c j + ∑ i ∈ range m, at' v i * a j i) ((Deg.const _).add
    (.sum (fun i => Deg.mul (d := 1) (d' := 0) (by by_cases e : i < n <;> simp only [at', e, dif_pos, dif_neg, not_false_eq_true]; exacts [.var _, .const _]) (.const _)) m)))
  · exact Eq.trans (congrArg _ (sum_congr rfl fun i hi => by simp only [at', dif_pos ((mem_range.1 hi).trans_le le)])) (g j)
  · have zero : c j = 0 := by simpa [at'] using all 0
    refine ⟨zero, fun i hi => ?_⟩
    have := all fun u => if u = i then 1 else 0
    rw [zero, zero_add, sum_eq_single i (fun u _ ne => by simp [at', ne]) (by simp [hi])] at this
    simpa [at', hi.trans_le le] using this
theorem affine_elements {J : Type} {m : ℕ} (le : m ≤ n) (c : J → E) (a : J → ℕ → E) : Pr [n] (fun raw =>
    ¬ ((∀ j, c j + ∑ i ∈ range m, element gen n (raw 0) i * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < m, a j i = 0)) ≤ up (1 / 2 ^ 127) :=
  affine_of (coin := fun raw => element gen n (raw 0)) (fun h => by simpa using elements_catch gen h) le c a
theorem affine_element (c a : E) : Pr [1] (fun raw => ¬ (c + element gen 1 (raw 0) 0 * a = 0 → c = 0 ∧ a = 0)) ≤ up (1 / 2 ^ 127) := by
  simpa using affine_elements gen (J := Unit) (le_refl 1) (fun _ => c) fun _ _ => a
theorem linear_columns {count : ℕ} (fit : n ≤ 32 * (count / 16)) {J : Type} {m : ℕ} (le : m ≤ n) (a : J → ℕ → E) : Pr [count] (fun raw =>
    ¬ ((∀ j, ∑ i ∈ range m, column gen n (raw 0) i * a j i = 0) → ∀ j, ∀ i < m, a j i = 0)) ≤ up (1 / 2 ^ 128) := by
  simpa only [Pi.zero_apply, zero_add, true_and] using
    affine_of (coin := fun raw => column gen n (raw 0)) (fun h => by simpa using columns_catch gen fit h) le 0 a
theorem element_ne {i : ℕ} (h : i < n) (s) : element gen n s i ≠ 0 := (ext_unit gen h s).1
end Readable.Direct
