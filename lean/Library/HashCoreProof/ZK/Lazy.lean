-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2026 Devon Tuma; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part.
HashCoreProof/ZK/Lazy.lean: the hash function sampled as it is asked. Shared with VCV-io (the plan: a partial table, an overlay, resampling, after Rom/EagerLazy.lean of FlashProve 0.16.0): CREDITS.md, section 4.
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
import Prob.Count
import VerifiableInference.AtEveryRequest

noncomputable section
open scoped ENNReal
namespace HashCore.ZK
open Prob VerifiableInference MeasureTheory

abbrev ROA := RandomizedOracleAlgorithm
/-- The answers given so far. -/
abbrev Ans := BitString → Option Digest

/-- One query against a table: its answer if it has one, else a uniform one, which it keeps. -/
def askL (T : Ans) (x : BitString) : PMF (Digest × Ans) :=
  match T x with
  | some d => PMF.pure (d, T)
  | none => (unif Digest).map fun d => (d, Function.update T x (some d))

/-- A run that samples the hash as it is asked. -/
def lrun {α : Type} : ROA α → Ans → PMF α
  | .done a, _ => PMF.pure a
  | .query x k, T => (askL T x).bind fun z => lrun (k z.1) z.2
  | .sample b k, T => (unif (Fin (b + 1))).bind fun i => lrun (k i) T

/-- The hash h, but for the table's answers. -/
def ovr (T : Ans) (h : Hash) : Hash := fun x => (T x).getD (h x)

theorem measurable_ovr (T : Ans) : Measurable (ovr T) :=
  measurable_pi_lambda _ fun x => by
    unfold ovr
    cases T x
    · exact measurable_pi_apply x
    · exact measurable_const

theorem measurable_run {α : Type} (f : α → ℝ≥0∞) : ∀ a : ROA α,
    Measurable fun h => expect (a.run h) f
  | .done _ => by simp [RandomizedOracleAlgorithm.run]
  | .query x next => by
    have : (fun h : Hash => expect ((RandomizedOracleAlgorithm.query x next).run h) f)
        = fun h => ∑ d, if h x = d then expect ((next d).run h) f else 0 := by
      funext h; simp [RandomizedOracleAlgorithm.run]
    rw [this]
    exact Finset.measurable_sum _ fun d _ => Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply x) measurable_const) (measurable_run f _)
      measurable_const
  | .sample _ next => by
    simp only [RandomizedOracleAlgorithm.run, expect_bind]
    simp only [expect_fintype (PMF.uniformOfFintype _)]
    exact Finset.measurable_sum _ fun d _ => (measurable_run f _).const_mul _

instance : IsProbabilityMeasure uniformRandomOracle := by
  unfold uniformRandomOracle; infer_instance

theorem map_update (x : BitString) :
    ((unif Digest).toMeasure.prod uniformRandomOracle).map
      (fun z => Function.update z.2 x z.1) = uniformRandomOracle := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hx : x ∈ s
  · have : (fun z : Digest × Hash => Function.update z.2 x z.1) ⁻¹' Set.pi s t
        = t x ×ˢ Set.pi (s.erase x) t := by
      ext ⟨d, h⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · exact fun H => ⟨by simpa using H x hx, fun i hi => by simpa [hi.1] using H i hi.2⟩
      · intro H i hi
        by_cases e : i = x
        · subst e; simpa using H.1
        · simpa [e] using H.2 i ⟨e, hi⟩
    rw [this, Measure.prod_prod, uniformRandomOracle, Measure.infinitePi_pi _ fun i _ => ht i,
      ← Finset.mul_prod_erase s _ hx]
  · have : (fun z : Digest × Hash => Function.update z.2 x z.1) ⁻¹' Set.pi s t
        = Set.univ ×ˢ Set.pi s t := by
      ext ⟨d, h⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, true_and]
      exact forall₂_congr fun i hi => by
        rw [Function.update_of_ne (by rintro rfl; exact hx hi)]
    rw [this, Measure.prod_prod, uniformRandomOracle, Measure.infinitePi_pi _ fun i _ => ht i]
    simp

/-- Drawing the value at one point afresh does not change the law of the hash function. -/
theorem lintegral_resample (x : BitString) {F : Hash → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂uniformRandomOracle = expect (unif Digest) fun d =>
      ∫⁻ h, F (Function.update h x d) ∂uniformRandomOracle := by
  conv_lhs => rw [← map_update x]
  rw [lintegral_map hF (by fun_prop), lintegral_prod _ (by fun_prop), lintegral_fintype,
    expect_fintype]
  exact Finset.sum_congr rfl fun d _ => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d), mul_comm]

theorem expect_lrun {α : Type} (f : α → ℝ≥0∞) : ∀ (a : ROA α) (T : Ans),
    expect (lrun a T) f = ∫⁻ h, expect (a.run (ovr T h)) f ∂uniformRandomOracle
  | .done _, _ => by simp [RandomizedOracleAlgorithm.run, lrun, expect_pure]
  | .query x next, T => by
    rw [lrun, expect_bind]
    simp only [expect_lrun f]
    cases hx : T x with
    | none =>
      refine Eq.trans ?_ (lintegral_resample x
        ((measurable_run f _).comp (measurable_ovr _))).symm
      simp only [askL, hx, expect_map]
      congr 1; funext d; congr 1; funext h
      have e : ovr T (Function.update h x d) = ovr (Function.update T x (some d)) h := by
        funext y
        by_cases hy : y = x
        · subst hy; simp [ovr, hx]
        · simp [ovr, hy]
      have e' : ovr (Function.update T x (some d)) h x = d := by simp [ovr]
      simp only [Function.comp, RandomizedOracleAlgorithm.run, e, e']
    | some d =>
      simp only [askL, hx, expect_pure]
      congr 1; funext h
      have e' : ovr T h x = d := by simp [ovr, hx]
      simp only [RandomizedOracleAlgorithm.run, e']
  | .sample b next, T => by
    rw [lrun, expect_bind]
    simp only [expect_lrun f]
    simp only [RandomizedOracleAlgorithm.run, expect_bind]
    simp only [expect_fintype (PMF.uniformOfFintype _)]
    have hm := fun d => (measurable_run f (next d)).comp (measurable_ovr T)
    refine Eq.symm ((lintegral_finset_sum _ fun d _ => (hm d).const_mul _).trans ?_)
    exact Finset.sum_congr rfl fun d _ => lintegral_const_mul _ (hm d)

theorem prob_eq_lrun {α : Type} (a : ROA α) (E : Set α) :
    VerifiableInference.Prob a E = pr (lrun a fun _ => none) E := by
  classical
  rw [pr_eq_expect, expect_lrun]
  unfold VerifiableInference.Prob
  refine lintegral_congr fun h => ?_
  exact pr_eq_expect _ _

theorem run_bind {α β : Type} (h : Hash) (k : α → ROA β) :
    ∀ a : ROA α, (a.bind k).run h = (a.run h).bind fun x => (k x).run h
  | .done _ => by simp [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run]
  | .query x n => by
    simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, run_bind h k]
  | .sample b n => by
    simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, run_bind h k,
      PMF.bind_bind]

/-- A uniform draw from a finite type, as a step of an algorithm. -/
def draw (τ : Type) [Fintype τ] [Nonempty τ] {α : Type} (k : τ → ROA α) : ROA α :=
  .sample (Fintype.card τ - 1) fun i =>
    k ((Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm i)

theorem unif_bind_equiv {C D β : Type} [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]
    (e : C ≃ D) (g : D → PMF β) : (unif C).bind (fun c => g (e c)) = (unif D).bind g := by
  rw [← map_unif_equiv e, PMF.bind_map]; rfl

theorem run_draw (τ : Type) [Fintype τ] [Nonempty τ] {α : Type} (k : τ → ROA α) (h : Hash) :
    (draw τ k).run h = (unif τ).bind fun t => (k t).run h :=
  unif_bind_equiv _ fun t => (k t).run h

theorem lrun_draw (τ : Type) [Fintype τ] [Nonempty τ] {α : Type} (k : τ → ROA α) (T : Ans) :
    lrun (draw τ k) T = (unif τ).bind fun t => lrun (k t) T :=
  unif_bind_equiv _ fun t => lrun (k t) T

end HashCore.ZK
