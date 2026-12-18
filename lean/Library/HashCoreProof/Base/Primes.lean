-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Base/Primes.lean: the modulus p is prime, by Pratt certificates.
-/
import Std.Data.HashSet
import Std.Data.TreeMap
import Std.Data.String.ToNat
import Std.Internal.UV.System
import Batteries
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.NatPowAssoc
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Slice
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.FinEnum.Option
import Mathlib.Data.List.Sigma
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.List.Sections
import Mathlib.Data.List.SplitBy
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.String.Basic
import Mathlib.Data.UInt
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.InformationTheory.Hamming
import Mathlib.Lean.Thunk
import Mathlib.RingTheory.Radical.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Infsep
import HashCore.Fast.Defs

namespace HashCore.Primes

/-- `a ^ e mod m` by repeated squaring, for `e < 2 ^ fuel`. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, e => (if e % 2 = 1 then a else 1) * powMod m fuel (a * a % m) (e / 2) % m

theorem powMod_cast (m : ℕ) : ∀ fuel a e, e < 2 ^ fuel →
    ((powMod m fuel a e : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, a, e, h => by
    obtain rfl : e = 0 := by omega
    simp [powMod]
  | fuel + 1, a, e, h => by
    have ih := powMod_cast m fuel (a * a % m) (e / 2) (by omega)
    rw [powMod, ZMod.natCast_mod, Nat.cast_mul, ih, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
    conv_rhs => rw [← Nat.mod_add_div e 2, pow_add]
    rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]

theorem pratt (p a : ℕ) (l : List ℕ) (hl : ∀ r ∈ l, r.Prime) (hprod : l.prod = p - 1)
    (hp : p < 2 ^ 160) (h1 : powMod p 160 a (p - 1) % p = 1 % p)
    (h2 : ∀ r ∈ l, powMod p 160 a ((p - 1) / r) % p ≠ 1 % p) : p.Prime := by
  have key : ∀ e, e ≤ p - 1 → ((a : ZMod p) ^ e = 1 ↔ powMod p 160 a e % p = 1 % p) := fun e he => by
    rw [← powMod_cast p 160 a e (by omega), ← ZMod.natCast_eq_natCast_iff', Nat.cast_one]
  refine lucas_primality p a ((key _ le_rfl).2 h1) fun r hr hd h => ?_
  rw [← hprod, Prime.dvd_prod_iff hr.prime] at hd
  obtain ⟨r', hr', hd⟩ := hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (hl _ hr')).1 hd
  exact h2 r hr' ((key _ (Nat.div_le_self _ _)).1 h)

theorem prime_16392853 : Nat.Prime 16392853 :=
  pratt _ 2 [2, 2, 3, 3, 7, 7, 9293]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_13490341 : Nat.Prime 13490341 :=
  pratt _ 6 [2, 2, 3, 5, 151, 1489]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_1702184246699 : Nat.Prime 1702184246699 :=
  pratt _ 2 [2, 13, 23, 211, 13490341]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, prime_13490341]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_135326000492927 : Nat.Prime 135326000492927 :=
  pratt _ 5 [2, 191, 937, 1571, 240659]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_1461501637330902918203684832716283019565738229761 : Nat.Prime 1461501637330902918203684832716283019565738229761 :=
  pratt _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 67, 269, 16392853, 1702184246699, 135326000492927]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, prime_16392853, prime_1702184246699, prime_135326000492927]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end HashCore.Primes

namespace HashCore
theorem p_eq : p = 1461501637330902918203684832716283019565738229761 := by decide +kernel
theorem p_prime : p.Prime := p_eq ▸ Primes.prime_1461501637330902918203684832716283019565738229761
instance : Fact p.Prime := ⟨p_prime⟩

end HashCore
