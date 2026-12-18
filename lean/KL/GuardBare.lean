-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardBare.lean: with a safeguard, the parts of leaves without salt cannot be guessed. -/
import KL.GuardHides
import KL.GuardService
import KL.BareHides
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p) (H : PairPlans) (W : S.Witnesses) (T : ServiceTypes) (proof : T.Package → ProofFiles) (safeguard : T.Provider → S.safe.Weights)
  (first : S.Mode) {k : ℕ}
theorem shut_online (yes : S.passes) (plans : H.passes S.toPair) (away : S.Away) (shut : H.shut S.toPair k) (before : Iop.Before (S.honestKinds H T proof) S.Secrets)
    (branch : W.model.branch before.secrets.1 < S.batch.rules.length) (tosses : Tosses) : let honest := (S.customs H W T proof safeguard first false).honest
    Unguessable (honest.tape before.batch.mode) (fun tape => (honest.play before tape tosses).kept) (honest.view before · tosses)
      (fun tape => (honest.play before tape tosses).part (S.batchLayout false)) (fun tape => (honest.play before tape tosses).Opens) (1 / p ^ k) := by
  intro honest
  refine System.veiled_shut (S := S.toSystem) shut fun a a' => ?_
  let index i := (((honest.offline before.batch.mode before.secrets before.string before.coins before.randomness).map (·.data 1)).getD i ([], [])).1
  let table (f : ℕ) : ℕ → Bytes := ((S.copies H before.secrets before.randomness).getD (if f = given then 0 else 1) (0, ⟨0, 0⟩, fun _ => [])).2.2
  let seen := S.seenBoth before.batch.mode (index 0) (index 1)
  have fixed' := (of_decide_eq_true plans).2.2.2.2.2.1
  obtain ⟨seeds, even, core⟩ := both_view yes plans branch tosses before.batch.mode before.randomness
    (before.batch.members.map fun member => (member.1.prompt, member.1.output)) (index 0) (index 1) table
    (fun item _ => if H.roomy S.toPrograms item then {a, a'} else ∅) (fun f lo cnt T hi => by
      split
      next h => exact (Nat.add_le_add_left card_le_two _).trans (of_decide_eq_true h).1
      exact of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true fixed').2.2 _ hi)) (by exact List.forall_mem_cons.2 ⟨fun _ _ _ => rfl, List.forall_mem_singleton.2 fun _ _ _ => rfl⟩)
  refine ⟨seeds, even, S.pub true tosses seen, fun s => let σ := S.fitted H.view tosses seen table s
    (1, ([0, 0], movesOf σ (S.online false), false, σ, (S.toss true tosses).coins), honest.told before 0), fun s s' fits => ?_, fun t kept => ?_⟩
  · beta_reduce
    rw [fitted, fitted, show S.Fitting H.view tosses seen table s = S.Fitting H.view tosses seen table s' from funext fun σ => propext
      ⟨fun c => { c with items := fun j item e => (fits j item σ e).1 (c.items j item e) }, fun c => { c with items := fun j item e => (fits j item σ e).2 (c.items j item e) }⟩]
  obtain ⟨σ, c, moves, result, -, pub, sent, spare⟩ := core t kept
  refine ⟨?_, System.veiled (S := S.toSystem) shut away seen (play_sent _ _ _ _ _ rfl) moves pub sent spare⟩
  beta_reduce
  rw [show S.fitted H.view tosses _ _ _ = _ from fitted_eq fixed' c]
  exact congrArg₂ (fun m r => (1, (([0, 0] : Bytes), m, r), honest.told before 0)) moves result
theorem guess_online (yes : S.passes) (plans : H.passes S.toPair) (before : Iop.Before (S.honestKinds H T proof) S.Secrets)
    (branch : W.model.branch before.secrets.1 < S.batch.rules.length) (tosses : Tosses) : let honest := (S.customs H W T proof safeguard first false).honest
    Unguessable (honest.tape before.batch.mode) (fun tape => (honest.play before tape tosses).kept) (honest.view before · tosses)
      (fun tape => (honest.play before tape tosses).part (S.batchLayout false)) (fun tape => (honest.play before tape tosses).Opens) (S.guess H) := by
  intro honest
  have one (E) : eventProbability (honest.tape before.batch.mode) E ≤ 1 :=
    ((PMF.toOuterMeasure _).mono (Set.subset_univ E)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))
  unfold guess
  split_ifs with salted away
  · have none (tape x) : (honest.play before tape tosses).part (S.batchLayout false) x = none := Option.eq_none_iff_forall_ne_some.2 fun _ h => by
      obtain ⟨-, -, -, low, -⟩ := S.toSystem.part_eq h
      simp [Programs.parts, salted] at low
    constructor <;> intros <;> simp [none, eventProbability]
  · by_cases e : H.hidden S.toPair = 0
    · rw [e, pow_zero, div_one]; exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
    · exact S.shut_online H W T proof safeguard first yes plans away (Nat.findGreatest_of_ne_zero rfl e) before branch tosses
  · exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
end Guarded
end KL
