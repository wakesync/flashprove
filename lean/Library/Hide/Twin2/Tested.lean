-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Tested.lean: a world with further abort tests, and what two kinds of tests cost together: no more than each alone. So the aborts of a world can be bounded
kind by kind, each in a world that aborts for that kind only. About definitions, not programs.
-/
import Hide.Twin2.Ghost
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {I : Interface} {α β : Type}

/-- Tests on the results of a world's steps. -/
structure Test (W : World (OptionT PMF) I) where
  start : Commitment × I.Published × W.State → Prop := fun _ => False
  query : W.State → BitString → Digest × W.State → Prop := fun _ _ _ => False
  batch : W.State → Batch I.Mode → Shown I × W.State → Prop := fun _ _ _ => False
  part : W.State → ℕ → I.Ask → Option I.Part × W.State → Prop := fun _ _ _ _ => False

/-- Abort if the result fails. -/
def failing (bad : α → Prop) (p : PMF (Option α)) : PMF (Option α) := p.map fun o => o.bind fun a => if bad a then none else some a

/-- The world that aborts where a test says so. -/
def World.tested (W : World (OptionT PMF) I) (t : Test W) : World (OptionT PMF) I where
  State := W.State
  start := OptionT.mk (failing t.start W.start.run)
  draw := W.draw
  query s x := OptionT.mk (failing (t.query s x) (W.query s x).run)
  batch s b := OptionT.mk (failing (t.batch s b) (W.batch s b).run)
  part s n ask := OptionT.mk (failing (t.part s n ask) (W.part s n ask).run)

variable {W : World (OptionT PMF) I}

/-- Either test. -/
def Test.or (a b : Test W) : Test W where
  start x := a.start x ∨ b.start x
  query s i x := a.query s i x ∨ b.query s i x
  batch s i x := a.batch s i x ∨ b.batch s i x
  part s n i x := a.part s n i x ∨ b.part s n i x

theorem failing_none (bad : α → Prop) (p : PMF (Option α)) (f : α → PMF (Option β)) :
    obind (failing bad p) f none = p none + ∑' a, p (some a) * (if bad a then 1 else f a none) := by
  unfold obind failing
  rw [PMF.bind_map, PMF.bind_apply, tsum_opt]
  congr 1
  · simp
  · refine tsum_congr fun a => ?_
    simp only [Function.comp, Option.bind_some]
    split <;> simp

/-- One step: from the claim for what follows. n, a, b, c: no test, the first, the second, either. -/
theorem split_step {p : PMF (Option α)} (bada badb badc : α → Prop) (either : ∀ x, badc x ↔ bada x ∨ badb x) {n a b c : α → ℝ≥0∞} (na : ∀ x, n x ≤ a x)
    (nb : ∀ x, n x ≤ b x) (one : ∀ x, n x ≤ 1) (ih : ∀ x, c x + n x ≤ a x + b x) :
    (p none + ∑' x, p (some x) * (if badc x then 1 else c x)) + (p none + ∑' x, p (some x) * n x) ≤
      (p none + ∑' x, p (some x) * (if bada x then 1 else a x)) + (p none + ∑' x, p (some x) * (if badb x then 1 else b x)) := by
  have key : (∑' x, p (some x) * (if badc x then 1 else c x)) + (∑' x, p (some x) * n x) ≤
      (∑' x, p (some x) * (if bada x then 1 else a x)) + ∑' x, p (some x) * (if badb x then 1 else b x) := by
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul' le_rfl ?_
    by_cases ha : bada x <;> by_cases hb : badb x <;> simp only [either x, ha, hb, if_true, if_false, or_true, true_or, or_self]
    · exact add_le_add le_rfl (one x)
    · exact add_le_add le_rfl (nb x)
    · rw [add_comm]; exact add_le_add (na x) le_rfl
    · exact ih x
  calc _ = p none + p none + ((∑' x, p (some x) * (if badc x then 1 else c x)) + ∑' x, p (some x) * n x) := by ring
    _ ≤ p none + p none + ((∑' x, p (some x) * (if bada x then 1 else a x)) + ∑' x, p (some x) * (if badb x then 1 else b x)) := add_le_add le_rfl key
    _ = _ := by ring

theorem le_step {p : PMF (Option α)} {bad : α → Prop} {n a : α → ℝ≥0∞} (na : ∀ x, n x ≤ a x) (one : ∀ x, n x ≤ 1) :
    p none + ∑' x, p (some x) * n x ≤ p none + ∑' x, p (some x) * (if bad x then 1 else a x) := by
  gcongr with x
  split <;> [exact one x; exact na x]

variable {scheduler : ServiceView I → Option (Batch I.Mode)}

/-- A test never helps. -/
theorem tested_steps_le (t : Test W) (adversary : Adversary I) : ∀ (n : ℕ) (view : ServiceView I) (s : W.State),
    (W.steps scheduler adversary n view s).run none ≤ ((World.tested W t).steps scheduler adversary n view s).run none := by
  induction adversary with
  | stop => intro n view s; exact le_rfl
  | query x next ih =>
    intro n view s
    simp only [World.steps, run_bind]
    rw [obind_none]
    refine le_trans (le_step (fun a => ih a.1 n _ a.2) fun a => PMF.coe_le_one _ _) (le_of_eq (failing_none _ _ _).symm)
  | sample b next ih =>
    intro n view s
    simp only [World.steps, run_bind]
    show obind (W.draw b).run _ none ≤ obind (W.draw b).run _ none
    rw [obind_none, obind_none]
    gcongr with a
    exact ih a n _ s
  | askPart i ask next ih =>
    intro n view s
    simp only [World.steps, run_bind]
    rw [obind_none]
    refine le_trans (le_step (fun a => ih a.1 n _ a.2) fun a => PMF.coe_le_one _ _) (le_of_eq (failing_none _ _ _).symm)
  | nextBatch next ih =>
    intro n view s
    cases n with
    | zero => exact le_rfl
    | succ n =>
      simp only [World.steps]
      cases scheduler view with
      | none => exact le_rfl
      | some b =>
        simp only [run_bind]
        rw [obind_none]
        refine le_trans (le_step (fun a => ih a.1 n _ a.2) fun a => PMF.coe_le_one _ _) (le_of_eq (failing_none _ _ _).symm)

/-- **Two kinds of tests together cost no more than each alone**, after any state. -/
theorem split_steps (a b : Test W) (adversary : Adversary I) : ∀ (n : ℕ) (view : ServiceView I) (s : W.State),
    ((World.tested W (a.or b)).steps scheduler adversary n view s).run none + (W.steps scheduler adversary n view s).run none ≤
      ((World.tested W a).steps scheduler adversary n view s).run none + ((World.tested W b).steps scheduler adversary n view s).run none := by
  induction adversary with
  | stop => intro n view s; exact le_rfl
  | query x next ih =>
    intro n view s
    simp only [World.steps, run_bind]
    show obind (failing ((a.or b).query s x) (W.query s x).run) _ none + obind (W.query s x).run _ none ≤
      obind (failing (a.query s x) (W.query s x).run) _ none + obind (failing (b.query s x) (W.query s x).run) _ none
    rw [failing_none, failing_none, failing_none, obind_none]
    exact split_step (a.query s x) (b.query s x) ((a.or b).query s x) (fun _ => Iff.rfl) (fun y => tested_steps_le a (next y.1) n _ y.2)
      (fun y => tested_steps_le b (next y.1) n _ y.2) (fun y => PMF.coe_le_one _ _) fun y => ih y.1 n _ y.2
  | sample bound next ih =>
    intro n view s
    simp only [World.steps, run_bind]
    show obind (W.draw bound).run _ none + obind (W.draw bound).run _ none ≤ obind (W.draw bound).run _ none + obind (W.draw bound).run _ none
    rw [obind_none, obind_none, obind_none, obind_none]
    have := split_step (p := (W.draw bound).run) (fun _ => False) (fun _ => False) (fun _ => False) (by simp) (fun y => tested_steps_le a (next y) n _ s)
      (fun y => tested_steps_le b (next y) n _ s) (fun y => PMF.coe_le_one _ _) fun y => ih y n { view with randomSamples := view.randomSamples ++ [y.val] } s
    simpa only [if_false] using this
  | askPart i ask next ih =>
    intro n view s
    simp only [World.steps, run_bind]
    show obind (failing ((a.or b).part s i ask) (W.part s i ask).run) _ none + obind (W.part s i ask).run _ none ≤
      obind (failing (a.part s i ask) (W.part s i ask).run) _ none + obind (failing (b.part s i ask) (W.part s i ask).run) _ none
    rw [failing_none, failing_none, failing_none, obind_none]
    exact split_step (a.part s i ask) (b.part s i ask) ((a.or b).part s i ask) (fun _ => Iff.rfl) (fun y => tested_steps_le a (next y.1) n _ y.2)
      (fun y => tested_steps_le b (next y.1) n _ y.2) (fun y => PMF.coe_le_one _ _) fun y => ih y.1 n _ y.2
  | nextBatch next ih =>
    intro n view s
    cases n with
    | zero => exact le_rfl
    | succ n =>
      simp only [World.steps]
      cases scheduler view with
      | none => exact le_rfl
      | some bt =>
        simp only [run_bind]
        show obind (failing ((a.or b).batch s bt) (W.batch s bt).run) _ none + obind (W.batch s bt).run _ none ≤
          obind (failing (a.batch s bt) (W.batch s bt).run) _ none + obind (failing (b.batch s bt) (W.batch s bt).run) _ none
        rw [failing_none, failing_none, failing_none, obind_none]
        exact split_step (a.batch s bt) (b.batch s bt) ((a.or b).batch s bt) (fun _ => Iff.rfl) (fun y => tested_steps_le a (next y.1) n _ y.2)
          (fun y => tested_steps_le b (next y.1) n _ y.2) (fun y => PMF.coe_le_one _ _) fun y => ih y.1 n _ y.2

variable {adversary : Commitment → I.Published → Adversary I}

/-- **The same for experiments.** -/
theorem split (a b : Test W) (n : ℕ) : ((World.tested W (a.or b)).experiment scheduler adversary n).run none + (W.experiment scheduler adversary n).run none ≤
    ((World.tested W a).experiment scheduler adversary n).run none + ((World.tested W b).experiment scheduler adversary n).run none := by
  simp only [World.experiment, run_bind]
  show obind (failing (a.or b).start W.start.run) _ none + obind W.start.run _ none ≤ obind (failing a.start W.start.run) _ none + obind (failing b.start W.start.run) _ none
  rw [failing_none, failing_none, failing_none, obind_none]
  exact split_step a.start b.start (a.or b).start (fun _ => Iff.rfl) (fun y => tested_steps_le a _ n _ y.2.2) (fun y => tested_steps_le b _ n _ y.2.2)
    (fun y => PMF.coe_le_one _ _) fun y => split_steps a b _ n _ y.2.2

end FlashProve.Compiler.Twin
