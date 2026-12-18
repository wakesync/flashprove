-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Chain/Chance.lean: the chance of a set of digests.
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
open Finset Polynomial Function
open scoped ENNReal
namespace Chain

section chance
variable {Ω Ω' : Type} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']

/-- The chance of a set under the uniform law. -/
noncomputable def chance (S : Set Ω) : ℝ≥0∞ := (PMF.uniformOfFintype Ω).toOuterMeasure S

theorem chance_eq_card (S : Set Ω) [DecidablePred (· ∈ S)] :
    chance S = (#{x | x ∈ S} : ℝ≥0∞) / Fintype.card Ω := by
  classical
  unfold chance
  rw [PMF.toOuterMeasure_uniformOfFintype_apply,
    Fintype.card_of_subtype ({x | x ∈ S} : Finset _) (by simp)]
end chance
end Chain
