-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Prob.Count
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.InformationTheory.Hamming

/-! The distance of Reed-Solomon codes. -/

open Polynomial Finset

namespace HashCore.RS
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {ω : Fin n → F} {k : ℕ}

/-- Two different polynomials of degree below k agree at fewer than k of the points. -/
theorem card_eq_lt (hω : Function.Injective ω) {P Q : F[X]} (hP : P.degree < k) (hQ : Q.degree < k)
    (h : P ≠ Q) : (univ.filter fun t => P.eval (ω t) = Q.eval (ω t)).card < k := by
  by_contra hc
  apply h
  refine eq_of_degree_sub_lt_of_eval_finset_eq
    ((univ.filter fun t => P.eval (ω t) = Q.eval (ω t)).image ω) ?_ fun x hx => ?_
  · rw [card_image_of_injective _ hω]
    exact ((degree_sub_le _ _).trans_lt (max_lt hP hQ)).trans_le (by exact_mod_cast not_lt.1 hc)
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 ht).2

end HashCore.RS
