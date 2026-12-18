-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/TkmMoment.lean: helpers for Moment.lean. A uniform bijection read on s places; averages over coordinates
that are not read.
-/
import Theory.Cube.Stage
import Theory.Cube.TkpPat
import Mathlib.Data.Fintype.CardEmbedding

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cube
namespace Tkm
open Finset HZ
open scoped Classical

/-! ## Uniform bijections read on s places -/

section inj
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]

/-- The share of bijections that read a on the places u. -/
noncomputable def injShare {s : ℕ} (u : Fin s → ι) (a : Fin s → C) : ℝ :=
  avg fun e : ι ≃ C => if (fun j => e (u j)) = a then (1 : ℝ) else 0

theorem inj_law_aux (hne : Nonempty (ι ≃ C)) {s : ℕ} (u : Fin s → ι) (hu : Function.Injective u) (g : (Fin s → C) → ℝ) :
    (avg fun e : ι ≃ C => g fun j => e (u j)) * (Fintype.card ι).descFactorial s =
      ∑ a : Fin s → C, if Function.Injective a then g a else 0 := by
  obtain ⟨e0⟩ := hne
  haveI : Nonempty (ι ≃ C) := ⟨e0⟩
  have hinj : ∀ e : ι ≃ C, Function.Injective fun j => e (u j) := fun e => e.injective.comp hu
  have h0 : ∀ a : Fin s → C, ¬ Function.Injective a → injShare u a = 0 := by
    intro a ha
    have hno : ∀ e : ι ≃ C, ¬ (fun j => e (u j)) = a := fun e he => ha (by rw [← he]; exact hinj e)
    simp [injShare, hno, avg]
  have hsym : ∀ a a' : Fin s → C, Function.Injective a → Function.Injective a' → injShare u a = injShare u a' := by
    intro a a' ha ha'
    let e1 : {c // c ∈ Set.range a} ≃ {c // c ∈ Set.range a'} := (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective a' ha')
    let σ : Equiv.Perm C := e1.extendSubtype
    have hσ : ∀ j, σ (a j) = a' j := by
      intro j
      have h1 : σ (a j) = e1 ⟨a j, j, rfl⟩ := e1.extendSubtype_apply_of_mem (a j) ⟨j, rfl⟩
      rw [h1]
      simp [e1]
    let Φ : (ι ≃ C) ≃ (ι ≃ C) := ⟨fun e => e.trans σ, fun e => e.trans σ.symm,
      fun e => Equiv.ext fun x => σ.symm_apply_apply (e x), fun e => Equiv.ext fun x => σ.apply_symm_apply (e x)⟩
    unfold injShare
    refine (avg_congr fun e => ?_).trans (avg_equiv Φ _)
    refine if_congr ⟨fun h => funext fun j => ?_, fun h => funext fun j => σ.injective ?_⟩ rfl rfl
    · rw [← hσ]; exact congrArg σ (congrFun h j)
    · rw [hσ]; exact congrFun h j
  have hsum : ∑ a : Fin s → C, injShare u a = 1 := by
    have h2 : ∀ e : ι ≃ C, (∑ a, if (fun j => e (u j)) = a then (1 : ℝ) else 0) = 1 := fun e => by simp
    calc ∑ a : Fin s → C, injShare u a = avg fun e : ι ≃ C => ∑ a, if (fun j => e (u j)) = a then (1 : ℝ) else 0 :=
        (avg_sum (univ : Finset (Fin s → C)) fun a (e : ι ≃ C) => if (fun j => e (u j)) = a then (1 : ℝ) else 0).symm
      _ = 1 := (avg_congr h2).trans (avg_const 1)
  have hcard : #({a | Function.Injective a} : Finset (Fin s → C)) = (Fintype.card ι).descFactorial s := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin s) C), Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_congr e0]
  have hc : ∀ a : Fin s → C, Function.Injective a → injShare u a * (Fintype.card ι).descFactorial s = 1 := by
    intro a ha
    have h1 : ∑ b : Fin s → C, injShare u b = ∑ b ∈ ({b | Function.Injective b} : Finset (Fin s → C)), injShare u a := by
      rw [sum_filter]
      refine sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · exact hsym b a hb ha
      · exact h0 b hb
    rw [hsum, sum_const, nsmul_eq_mul, hcard] at h1
    rw [mul_comm]; exact h1.symm
  have hmain : (avg fun e : ι ≃ C => g fun j => e (u j)) = ∑ a, g a * injShare u a := by
    have h1 : ∀ e : ι ≃ C, g (fun j => e (u j)) = ∑ a, g a * (if (fun j => e (u j)) = a then (1 : ℝ) else 0) := by
      intro e; simp
    rw [avg_congr h1, avg_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← avg_mul_left]; rfl
  rw [hmain, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [mul_assoc, hc a ha, mul_one]
  · rw [h0 a ha, mul_zero, zero_mul]

end inj

/-! ## Averages over signs and labels -/

/-- Coordinates that are not read don't matter, for families. -/
theorem avg_comp_pi {X A B Λ : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq A] [DecidableEq B]
    [Fintype Λ] [Nonempty Λ] (u : A → B) (hu : Function.Injective u) (f : (X → A → Λ) → ℝ) :
    (avg fun S : X → B → Λ => f fun p j => S p (u j)) = avg f := by
  have hpu : Function.Injective (Prod.map id u : X × A → X × B) := fun p q h => by
    simp only [Prod.map, Prod.mk.injEq, id] at h
    exact Prod.ext h.1 (hu h.2)
  have h1 := avg_comp (Λ := Λ) (Prod.map id u) hpu fun R : X × A → Λ => f (Function.curry R)
  rw [← avg_equiv (Equiv.curry X B Λ) (fun S => f fun p j => S p (u j)), ← avg_equiv (Equiv.curry X A Λ) f]
  exact h1

end Tkm
end Cube
