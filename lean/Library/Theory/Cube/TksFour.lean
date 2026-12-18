-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/TksFour.lean: the chance that one uniform partition puts four given places into one cube.
Uses Moment.inj_law.
-/
import Theory.Cube.TksSeed
import Theory.Cube.Moment

set_option autoImplicit false

namespace Cube
open Finset HZ
open scoped Classical

theorem desc_mul (M L : ℕ) (hM : 0 < M) : M ^ 4 * L.descFactorial 4 ≤ (M * L).descFactorial 4 := by
  have f : ∀ i, M * (L - i) ≤ M * L - i := fun i => by
    rcases le_or_gt i L with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      have e : M * (i + t) = M * i + M * t := by ring
      have : i ≤ M * i := by nlinarith
      rw [Nat.add_sub_cancel_left, e]
      omega
    · rw [Nat.sub_eq_zero_of_le h.le, mul_zero]
      exact Nat.zero_le _
  rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
  calc M ^ (0 + 1 + 1 + 1 + 1) * ((L - (0 + 1 + 1 + 1)) * ((L - (0 + 1 + 1)) * ((L - (0 + 1)) * ((L - 0) * 1)))) =
        (M * (L - (0 + 1 + 1 + 1))) * ((M * (L - (0 + 1 + 1))) * ((M * (L - (0 + 1))) * ((M * (L - 0)) * 1))) := by ring
    _ ≤ _ := Nat.mul_le_mul (f _) (Nat.mul_le_mul (f _) (Nat.mul_le_mul (f _) (Nat.mul_le_mul (f _) le_rfl)))

theorem share_or_le {α : Type*} [Fintype α] (E E' : α → Prop) : share (fun a => E a ∨ E' a) ≤ share E + share E' := by
  unfold share
  rw [← avg_add]
  refine avg_mono fun a => ?_
  by_cases h : E a <;> by_cases h' : E' a <;> simp [h, h']

theorem share_fst_le {α β : Type*} [Fintype α] [Fintype β] (E : α → Prop) :
    share (fun z : α × β => E z.1) ≤ share E := by
  unfold share
  rw [avg_prod]
  refine avg_mono fun a => ?_
  rcases isEmpty_or_nonempty β with hb | hb
  · simp only [avg, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    split_ifs <;> norm_num
  · exact le_of_eq ((avg_congr (g := fun _ => if E a then (1 : ℝ) else 0) fun b => rfl).trans (avg_const _))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M r : ℕ}

/-- One uniform partition puts four given places into one cube with chance at most M (2^r)_4 / (n)_4. -/
theorem share_cube4 (e₀ : ι ≃ Fin M × Lab r) (S : Finset ι) (hS : #S = 4) :
    share (fun e : ι ≃ Fin M × Lab r => ∀ i ∈ S, ∀ j ∈ S, (e i).1 = (e j).1) * (Fintype.card ι).descFactorial 4 ≤
      M * (2 ^ r).descFactorial 4 := by
  set u : Fin 4 → ι := fun k => (S.equivFin.symm (Fin.cast hS.symm k) : ι) with hu
  have hu_inj : Function.Injective u := fun a b h => by
    have := S.equivFin.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  have hu_mem : ∀ k, u k ∈ S := fun k => (S.equivFin.symm _).2
  have hu_all : ∀ i ∈ S, ∃ k, u k = i := fun i hi =>
    ⟨Fin.cast hS (S.equivFin ⟨i, hi⟩), by simp [hu]⟩
  have hiff : ∀ e : ι ≃ Fin M × Lab r, (∀ i ∈ S, ∀ j ∈ S, (e i).1 = (e j).1) ↔ ∀ a b : Fin 4, (e (u a)).1 = (e (u b)).1 :=
    fun e => ⟨fun h a b => h _ (hu_mem a) _ (hu_mem b), fun h i hi j hj => by
      obtain ⟨a, rfl⟩ := hu_all i hi
      obtain ⟨b, rfl⟩ := hu_all j hj
      exact h a b⟩
  have hlaw := inj_law ⟨e₀⟩ u hu_inj (fun a : Fin 4 → Fin M × Lab r => if ∀ x y, (a x).1 = (a y).1 then (1 : ℝ) else 0)
  have h1 : share (fun e : ι ≃ Fin M × Lab r => ∀ i ∈ S, ∀ j ∈ S, (e i).1 = (e j).1) =
      avg fun e : ι ≃ Fin M × Lab r => (fun a : Fin 4 → Fin M × Lab r => if ∀ x y, (a x).1 = (a y).1 then (1 : ℝ) else 0)
        fun j => e (u j) := by
    unfold share
    exact avg_congr fun e => by simp only [hiff]
  rw [h1, hlaw]
  -- count the injective tuples with one cube
  set T := (univ : Finset (Fin 4 → Fin M × Lab r)).filter fun a => Function.Injective a ∧ ∀ x y, (a x).1 = (a y).1
  have h2 : (∑ a : Fin 4 → Fin M × Lab r, if Function.Injective a then
      (if ∀ x y, (a x).1 = (a y).1 then (1 : ℝ) else 0) else 0) = #T := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : Function.Injective a <;> by_cases hb : ∀ x y, (a x).1 = (a y).1 <;> simp [ha, hb]
  rw [h2]
  have h3 : #T ≤ M * (2 ^ r).descFactorial 4 := by
    set V := (univ : Finset (Fin 4 → Lab r)).filter fun b => Function.Injective b
    have hV : #V = (2 ^ r).descFactorial 4 := by
      have h4 : #V = Fintype.card {b : Fin 4 → Lab r // Function.Injective b} := by
        rw [Fintype.card_subtype]
      rw [h4, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq]
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc #T ≤ #((univ : Finset (Fin M)) ×ˢ V) := by
          refine card_le_card_of_injOn (fun a => ((a 0).1, fun i => (a i).2)) (fun a ha => ?_) (fun a ha b hb hab => ?_)
          · have ha' := (mem_filter.1 ha).2
            refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun x y hxy => ha'.1 ?_⟩⟩
            exact Prod.ext ((ha'.2 x 0).trans ((ha'.2 y 0).symm)) hxy
          · have ha' := (mem_filter.1 ha).2
            have hb' := (mem_filter.1 hb).2
            simp only [Prod.mk.injEq] at hab
            funext i
            exact Prod.ext ((ha'.2 i 0).trans (hab.1.trans (hb'.2 i 0).symm)) (congrFun hab.2 i)
      _ ≤ M * (2 ^ r).descFactorial 4 := by rw [card_product, card_univ, Fintype.card_fin, hV]
    all_goals exact le_rfl
  exact_mod_cast h3

end

end Cube
