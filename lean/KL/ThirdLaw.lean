-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdLaw.lean: the laws of coins in G and of exponents. -/
import KL.Zero
namespace KL
open Finset Function
open scoped ENNReal NNRat
variable {counts : List ℕ} {X Y : Type} [DecidableEq X] [DecidableEq Y]
/-- The error of a degree under coins in G or exponents. -/
def errThird (d : ℕ) : ℚ≥0 := slack * d / (2 ^ 127 - 2 : ℕ)
/-- Strings are read into a set of 2 ^ 127 - 2 values, nearly evenly. -/
def Fair (read : ℕ → X) (S : Finset X) : Prop := #S = 2 ^ 127 - 2 ∧ (∀ x, read x ∈ S) ∧ ∀ v, #{x ∈ range (2 ^ 256) | read x = v} ≤ 2 ^ 129 + 24
theorem Fair.map {read : ℕ → X} {S : Finset X} (h : Fair read S) {g : X → Y} {S' : Finset Y} (inj : Set.InjOn g S) (into : ∀ v ∈ S, g v ∈ S') (size : #S' = 2 ^ 127 - 2) : Fair (fun x => g (read x)) S' := by
  refine ⟨size, fun x => into _ (h.2.1 x), fun v => ?_⟩
  rcases eq_empty_or_nonempty {x ∈ range (2 ^ 256) | g (read x) = v} with e | ⟨x, m⟩
  · rw [e]; exact Nat.zero_le _
  · exact (card_le_card fun y m' => mem_filter.2 ⟨(mem_filter.1 m').1, inj (h.2.1 y) (h.2.1 x) ((mem_filter.1 m').2.trans (mem_filter.1 m).2.symm)⟩).trans (h.2.2 (read x))
/-- What is neither 0 nor 1 in G, and what is not 0 in Z_l. -/
noncomputable def unitsG : Finset Gf := (univ.erase 0).erase 1
noncomputable def unitsZ : Finset (ZMod ell) := univ.erase 0
theorem mem_unitsG {a : Gf} : a ∈ unitsG ↔ a ≠ 0 ∧ a ≠ 1 := by simp [unitsG, and_comm]
theorem mem_unitsZ {a : ZMod ell} : a ∈ unitsZ ↔ a ≠ 0 := by simp [unitsZ]
theorem card_unitsG : #unitsG = 2 ^ 127 - 2 := by rw [unitsG, card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ, Gf.card_eq]; rfl
theorem card_unitsZ : #unitsZ = 2 ^ 127 - 2 := by rw [unitsZ, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; rfl
theorem coinG_fibre (n : ℕ) : #{x ∈ range (2 ^ 256) | coinG x = n} ≤ 2 ^ 129 + 24 := by
  have one : #{x ∈ range (2 ^ 256) | x % 2 ^ 127 = n} ≤ #(range (2 ^ 129)) := card_le_card_of_injOn (· / 2 ^ 127)
    (fun x h => by simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at h ⊢; omega)
    fun x h y h' e => by simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at h h' e; omega
  have two : #{x ∈ range (2 ^ 256) | x % 2 ^ 127 < 2 ∧ x / 2 ^ 128 % 2 ^ 127 ∈ ({n, 0, 1} : Finset ℕ)} ≤ #(range 2 ×ˢ range 2 ×ˢ ({n, 0, 1} : Finset ℕ) ×ˢ range 2) :=
    card_le_card_of_injOn (fun x => (x % 2 ^ 127, x / 2 ^ 127 % 2, x / 2 ^ 128 % 2 ^ 127, x / 2 ^ 255))
    (fun x h => by simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_coe, mem_product] at h ⊢; exact ⟨h.2.1, by omega, h.2.2, by omega⟩)
    fun x h y h' e => by simp only [Prod.mk.injEq] at e; omega
  have three : #({n, 0, 1} : Finset ℕ) ≤ 3 := card_le_three
  simp only [card_product, card_range] at one two
  refine (card_le_card (fun x h => ?_)).trans ((card_union_le _ _).trans (add_le_add one (two.trans (by omega))))
  simp only [mem_filter, mem_union, mem_insert, mem_singleton, coinG] at h ⊢
  obtain ⟨a, h⟩ := h
  simp only [a, true_and]
  split_ifs at h <;> omega
theorem fair_coin : Fair (fun x => Gf.ofNat (coinG x)) unitsG := by
  refine ⟨card_unitsG, fun x => mem_unitsG.2 (coinG_unit x), fun v => (card_le_card fun x h => mem_filter.2 ⟨(mem_filter.1 h).1, ?_⟩).trans (coinG_fibre v.toNat)⟩
  rw [← (mem_filter.1 h).2, Gf.toNat_ofNat, Nat.mod_eq_of_lt (coinG_range x).2]
theorem fair_expo : Fair (fun x => (expoOf x : ZMod ell)) unitsZ := by
  refine ⟨card_unitsZ, fun x => mem_unitsZ.2 (expoOf_ne x), fun v => (card_le_card fun x h => mem_filter.2 ⟨(mem_filter.1 h).1, ?_⟩).trans ((fiber_le _ (2 ^ 127 - 2) (v.val - 1)).trans (by decide +kernel))⟩
  rw [← (mem_filter.1 h).2, ZMod.val_natCast, Nat.mod_eq_of_lt (expoOf_range x).2, expoOf, Nat.add_sub_cancel_left]
theorem fair_power : Fair (fun x => Gf.exp (expoOf x)) unitsG :=
  fair_expo.map Gf.exp_inj.injOn (fun v h => mem_unitsG.2 ⟨Gf.exp_ne v, fun e => mem_unitsZ.1 h (Gf.exp_inj (e.trans Gf.exp_zero.symm))⟩) card_unitsG
variable {ι : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0) (few : counts.sum ≤ 2 ^ 60)
include inj inside few
open Classical in
theorem law_fair {read : ι → ℕ → X} {S : Finset X} (h : ∀ i, Fair (read i) S) (E : (ι → X) → Prop) :
    Pr counts (fun raw => E fun i => read i (raw (place i).1 (place i).2)) ≤ up (slack * #{v ∈ Fintype.piFinset fun _ : ι => S | E v} / (2 ^ 127 - 2 : ℕ) ^ Fintype.card ι) := by
  refine (law_raw place inj inside fun x => E fun i => read i (x i)).trans_le ?_
  refine (ratio_le (c := 1) (M := 2 ^ 129 + 24) (q := 2 ^ 127 - 2) (by decide) (by decide +kernel) ((Law.few_places place inj inside).trans few) #{v ∈ Fintype.piFinset fun _ : ι => S | E v}
    (Nat.mul_le_mul_right _ ?_)).trans_eq (congrArg up (by rw [Nat.cast_one, one_div, inv_pow, div_eq_mul_inv]))
  rw [mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := fun (x : ι → ℕ) i => read i (x i)) (fun x m => mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => (h i).2.1 _, (mem_filter.1 m).2⟩) _ fun y _ => ?_
  refine (card_le_card (t := Fintype.piFinset fun i => {x ∈ range (2 ^ 256) | read i x = y i}) fun x m => ?_).trans ?_
  · exact Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨Fintype.mem_piFinset.1 (mem_filter.1 (mem_filter.1 m).1).1 i, congrFun (mem_filter.1 m).2 i⟩
  · rw [Fintype.card_piFinset, ← card_univ]; exact prod_le_pow_card _ _ _ fun i _ => (h i).2.2 _
end KL
namespace KL
open Finset Function
open scoped ENNReal NNRat
variable {counts : List ℕ} {F : Type} [Field F] [DecidableEq F]
/-- Schwartz-Zippel: the law that settle_core asks for. -/
theorem law_fair_deg {n d : ℕ} (place : Fin n → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0) (few : counts.sum ≤ 2 ^ 60)
    {read : Fin n → ℕ → F} {S : Finset F} (h : ∀ i, Fair (read i) S) (size : #S = 2 ^ 127 - 2) {P : MvPolynomial (Fin n) F} (h0 : P ≠ 0) (hd : P.totalDegree ≤ d) :
    Pr counts (fun raw => MvPolynomial.eval (fun i => read i (raw (place i).1 (place i).2)) P = 0) ≤ up (errThird d) := by
  classical
  refine (law_fair place inj inside few h fun v => MvPolynomial.eval v P = 0).trans (up_mono ?_)
  have := MvPolynomial.schwartz_zippel_totalDegree h0 S
  rw [size] at this
  rw [errThird, mul_div_assoc, mul_div_assoc, Fintype.card_fin]
  refine mul_le_mul_right (le_trans ?_ (this.trans (by gcongr))) _
  convert le_rfl
/-- A round: a table that isn't 0 seldom vanishes at T ^ t and T ^ t'. With one class there is no t'. -/
theorem round_catch (l nc nx : ℕ) (hi : min nc 1 < counts.getD l 0) (few : counts.sum ≤ 2 ^ 60) (D : ℕ → ℕ → Gf) :
    Pr counts (fun raw => ¬ (∑ c ∈ range (nc + 1), ∑ x ∈ range (nx + 1), D c x * (Gf.exp (expoOf (raw l 0)) ^ x * Gf.exp (expoOf (raw l (min nc 1))) ^ c) = 0 →
      ∀ c ≤ nc, ∀ x ≤ nx, D c x = 0)) ≤ up (errThird (nc + nx)) := by
  by_cases all : ∀ c ≤ nc, ∀ x ≤ nx, D c x = 0
  · exact (Pr_mono fun _ bad => bad fun _ => all).trans (Pr_false.trans_le zero_le)
  let m (c x : ℕ) : Fin (min nc 1 + 1) →₀ ℕ := Finsupp.single 0 x + Finsupp.single (.last _) c
  have apart {c x c' x'} (hc : c ≤ nc) (hc' : c' ≤ nc) (e : m c x = m c' x') : c = c' ∧ x = x' := by
    by_cases one : Fin.last (min nc 1) = 0
    · have : min nc 1 = 0 := congrArg Fin.val one
      obtain ⟨rfl, rfl⟩ : c = 0 ∧ c' = 0 := by omega
      exact ⟨rfl, by simpa [m] using DFunLike.congr_fun e 0⟩
    · exact ⟨by simpa [m, one] using DFunLike.congr_fun e (.last _), by simpa [m, Ne.symm one] using DFunLike.congr_fun e 0⟩
  let P : MvPolynomial (Fin (min nc 1 + 1)) Gf := ∑ c ∈ range (nc + 1), ∑ x ∈ range (nx + 1), MvPolynomial.monomial (m c x) (D c x)
  have P0 : P ≠ 0 := fun e => all fun c hc x hx => by
    have := congrArg (MvPolynomial.coeff (m c x)) e
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at this
    rwa [sum_eq_single_of_mem c (mem_range_succ_iff.2 hc) fun c' h n => sum_eq_zero fun _ _ => if_neg fun e => n (apart (mem_range_succ_iff.1 h) hc e).1,
      sum_eq_single_of_mem x (mem_range_succ_iff.2 hx) fun x' _ n => if_neg fun e => n (apart hc hc e).2, if_pos rfl] at this
  have deg : P.totalDegree ≤ nc + nx := MvPolynomial.totalDegree_finsetSum_le fun c hc => MvPolynomial.totalDegree_finsetSum_le fun x hx =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]; have := mem_range.1 hc; have := mem_range.1 hx; simp; omega)
  refine (Pr_mono fun raw bad => ?_).trans (law_fair_deg (fun a => (l, a.1)) (fun a b e => Fin.ext (congrArg Prod.snd e)) (fun a => a.is_le.trans_lt hi) few
    (fun _ => fair_power) card_unitsG P0 deg)
  simpa [P, m, MvPolynomial.eval_monomial, Finsupp.prod_add_index', pow_add] using (Classical.not_imp.1 bad).1
end KL
