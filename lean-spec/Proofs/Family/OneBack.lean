-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftTree
import Proofs.Family.One

/-! The game for a family with one member follows from the game for one prover, and games for one prover can be drawn. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Family
open Statements Proofs.Core.At Proofs.Extra.Lift MeasureTheory
variable {Keys K X Pf : Type} {index : DeterministicAlgorithm (Option Keys)}

theorem run_after {C β : Type} {n} (a : Keys → Bounded n C) (h) (f : Option (Keys × C) → RandomizedAlgorithm β) :
    (afterIndexer index a >>= f).run h = (index.evaluate h).elim ((f none).run h) fun keys => ((a keys).1.run h).bind fun c => (f (some (keys, c))).run h := by
  unfold afterIndexer
  simp only [RandomizedAlgorithm.run_bind, PMF.bind_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind]
  cases index.evaluate h
  · exact PMF.pure_bind ..
  · simp only [Option.elim_some, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind]

variable {Z : StatefulProver Keys K X Pf} {S : StatefulSimulator Keys K X Pf} {N : ℕ} {ζ : ℕ → ℕ → ℝ≥0∞}

abbrev game {n n' k} (index : DeterministicAlgorithm (Option Keys)) (a : Keys → Bounded n (Z.Session n' k)) (view : Z.Session n' k → Keys → RandomizedAlgorithm (InstanceView K X Pf)) :
    RandomizedAlgorithm (Option (Keys × Z.Session n' k × InstanceView K X Pf)) :=
  afterIndexer index a >>= fun y => y.elim (pure none) fun x => view x.2 x.1 >>= fun v => pure (some (x.1, x.2, v))

theorem hides_eq : Z.Hides index S N ζ ↔ ∀ n n' k (a : Keys → Bounded n (Z.Session n' (min k N))),
    statisticalDistance (Prob (game index a (·.real))) (Prob (game index a (ideal S))) ≤ ζ (n + n') k := by
  refine forall₄_congr fun n n' k a => iff_of_eq (congrArg₂ (fun a b => statisticalDistance (Prob a) (Prob b) ≤ _) ?_ ?_) <;>
    refine bind_congr fun | none => rfl | some (keys, session) => ?_
  · rfl
  simp only [Option.elim_some, ideal, bind_assoc]
  refine bind_congr fun x => congrArg (InstanceVerifier.steps _ · _ _ _ _ _ _ >>= _) (funext₂ fun s q => ?_)
  cases S.programmed s q <;> rfl

theorem prob_congr {α : Type} {a b : RandomizedAlgorithm α} (e : ∀ h, a.run h = b.run h) : Prob a = Prob b := funext fun _ => lintegral_congr fun h => by rw [e]

theorem one_hides (k : Z.Hides index S N ζ) : StatefulProver.ZeroKnowledge (fun _ : Unit => index) (fun _ => Z) (fun _ => S) (fun _ => N) ζ := by
  refine hides_iff.2 fun n₀ n₁ n₂ m picker => ?_
  have := hides_eq.1 k (n₀ + n₁) n₂ m fun keys => ⟨picker.1 >>= fun x => (x.2 keys).1, bound_bind picker.2 fun x => (x.2 keys).2⟩
  refine le_trans (le_of_eq ?_) ((distance_map (Option.map fun y => (⟨(), y⟩ : Σ _ : Unit, _)) _ _).trans this)
  refine congrArg₂ statisticalDistance (prob_congr fun h => ?_) (prob_congr fun h => ?_) <;>
    erw [run_picker picker _ h (Option.elim · _ _), map_bind, run_after] <;> cases index.evaluate h <;>
    simp only [Option.elim_none, Option.elim_some, PMF.bind_const, map_pure, map_bind, Option.map_none, Option.map_some, RandomizedAlgorithm.run_bind, PMF.bind_bind]

theorem prob_sample {α : Type} {m} (A : Fin (m + 1) → RandomizedAlgorithm α) (E) : Prob (.sample m A) E = ∑ i, uniform m i * Prob (A i) E := by
  simp only [Prob, RandomizedAlgorithm.run, PMF.toOuterMeasure_bind_apply, tsum_fintype]
  exact (lintegral_finsetSum _ fun i _ => (measurable_event ..).const_mul _).trans (Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (measurable_event ..))

theorem drawn_le {α : Type} {m} {A B : Fin (m + 1) → RandomizedAlgorithm α} {E ε} (le : ∀ i, Prob (A i) E - Prob (B i) E ≤ ε) : Prob (.sample m A) E - Prob (.sample m B) E ≤ ε := by
  rw [prob_sample, prob_sample, tsub_le_iff_left]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (tsub_le_iff_left.1 (le i))).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← tsum_fintype (L := .unconditional _) (uniform m), PMF.tsum_coe, one_mul]

end Proofs.Family
