-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.Conditions

/-! The page's recipes and instructions are the kernel's prover, for plans that pass the test. -/

noncomputable section
open Statements
open scoped Classical
namespace Proofs.Plans
open Check

variable [KL.Big modulus] {slots size : ℕ} (t : KL.Tape modulus slots size)

theorem follow_eq {α : Type} (cfg) (G : KL.Ground modulus) (pt : G.pt = codePoint) (ω) (result : _ → _ → α) (keeps)
    (ours : Held → Prop) (owed plan) (last : KL.Mind) (same : ∀ σ κ, ours (σ, κ) ↔ keeps last.z σ κ) (acts : List KL.Act) :
    ∀ (h : KL.Mind) σ κ, acts.foldlM (fun h a => h.step cfg owed plan slots size a) h = some last →
    follow ω (tapeOf t) ours (instructionsOf G.gen G.Format size acts h.left) h.z.now (σ, κ) =
      strategyOf (KL.prover cfg G ω (KL.tapeLeaf t) result keeps acts h.left h.z σ κ) := by
  induction acts with
  | nil => rintro h σ κ ⟨⟩; simp only [instructionsOf, follow, KL.prover, strategyOf]; exact congrArg _ (@decide_eq_decide _ _ (_) (_) |>.2 (same σ κ))
  | cons a acts ih =>
    intro h σ κ run
    rw [List.foldlM_cons] at run
    obtain ⟨h', one, run⟩ := Option.bind_eq_some_iff.1 run
    replace ih := fun σ κ => ih h' σ κ run
    cases a with
    | own i how =>
      obtain ⟨d, -, k⟩ := Option.bind_eq_some_iff.1 one
      obtain ⟨⟨-, ok⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
      rw [instructionsOf, follow, KL.prover, recipe_eq t ω σ κ how (.inl ok)]; exact ih _ _
    | know mine why =>
      obtain ⟨d, -, k⟩ := Option.bind_eq_some_iff.1 one
      obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
      simp only [instructionsOf, KL.prover]; cases mine <;> exact ih _ _
    | hope d => obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 one; simp only [instructionsOf, KL.prover]; exact ih _ _
    | drop P => cases one; simp only [instructionsOf, KL.prover]; exact ih _ _
    | next made n =>
      obtain ⟨m, left, step⟩ : ∃ m, h.left = m :: h'.left ∧ KL.step cfg h.z m = some h'.z := by
        cases made <;> obtain ⟨m, a, k⟩ := Option.bind_eq_some_iff.1 one <;> obtain ⟨z, b, k⟩ := Option.bind_eq_some_iff.1 k
        · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; exact ⟨m, (List.cons_head?_tail a).symm, b⟩
        · obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k; obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k
          obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; exact ⟨m, (List.cons_head?_tail a).symm, b⟩
      rw [left]
      rw [now_eq step] at ih
      have easy (how) (ok : how.ok 0 slots size) := recipe_eq t ω σ κ how (.inl ok)
      cases m
      case draw w counts arrays _ =>
        simp only [instructionsOf, KL.prover, strategyOf, List.singleton_append, follow]
        exact congrArg _ (funext fun coins => (congrArg _ (draw_eq G ..)).trans (by rw [step]; exact ih _ _))
      case send => simp only [instructionsOf, KL.prover, strategyOf, List.singleton_append, follow, step, bytes_eq]; exact congrArg _ (ih _ _)
      case commit => simp only [instructionsOf, KL.prover, strategyOf, List.singleton_append, follow, step, bytes_eq]; exact congrArg _ (ih _ _)
      case query =>
        simp only [instructionsOf, KL.prover, strategyOf, List.singleton_append, follow, step]
        rw [within_clip fun _ _ => rfl]; exact ih _ _
      case define i v ts =>
        cases made <;> simp only [instructionsOf, KL.prover, List.singleton_append, List.nil_append, follow, step]
        · rw [show recipeOf _ _ (tapeOf t) _ = _ from recipe_eq t ω σ κ (.body v [] ts) (now := 0) (.inr ⟨_, _, rfl⟩)]; exact ih _ _
        · exact ih _ _
      case ghost f =>
        cases made
        · cases f <;> simp only [instructionsOf, KL.prover, KL.ghostLeaf, Option.toList, List.map, List.singleton_append, List.nil_append, follow, step]
          case is i g => rw [show recipeOf _ _ (tapeOf t) _ = _ from easy (.ghost g) rfl]; exact ih _ _
          case isBinary => rw [show recipeOf _ _ (tapeOf t) _ = _ from easy (.binary ..) rfl]; exact ih _ _
          case isRef => rw [solved_eq]; exact ih _ _
          case isNear => rw [near_eq]; exact ih _ _
          case isValue => rw [rows_eq, ← pt]; exact ih _ _
          case forced => rw [forced_eq G pt]; exact ih _ _
          all_goals exact ih _ _
        · simp only [instructionsOf, KL.prover, List.nil_append, step]; exact ih _ _
      all_goals cases made <;> simp only [instructionsOf, KL.prover, List.nil_append, step] <;> exact ih _ _

omit [KL.Big modulus] in
/-- A plan that passes the test runs through the moves. -/
theorem run_of {cfg owed plan} {last : KL.Mind} (done : last.left = []) (acts : List KL.Act) : ∀ h : KL.Mind,
    acts.foldlM (fun h a => h.step cfg owed plan slots size a) h = some last → KL.run cfg h.left h.z = some last.z := by
  induction acts with
  | nil => rintro h ⟨⟩; rw [done]; rfl
  | cons a acts ih =>
    intro h run
    rw [List.foldlM_cons] at run
    obtain ⟨h', one, run⟩ := Option.bind_eq_some_iff.1 run
    replace ih := ih h' run
    cases a with
    | own i how =>
      obtain ⟨d, -, k⟩ := Option.bind_eq_some_iff.1 one
      obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; exact ih
    | know mine why =>
      obtain ⟨d, -, k⟩ := Option.bind_eq_some_iff.1 one
      obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; cases mine <;> exact ih
    | hope d => obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 one; exact ih
    | drop P => cases one; exact ih
    | next made n =>
      obtain ⟨m, left, step⟩ : ∃ m, h.left = m :: h'.left ∧ KL.step cfg h.z m = some h'.z := by
        cases made <;> obtain ⟨m, a, k⟩ := Option.bind_eq_some_iff.1 one <;> obtain ⟨z, b, k⟩ := Option.bind_eq_some_iff.1 k
        · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; exact ⟨m, (List.cons_head?_tail a).symm, b⟩
        · obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k; obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k
          obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; exact ⟨m, (List.cons_head?_tail a).symm, b⟩
      rw [left, KL.run, List.foldlM_cons, step]; exact ih

end Proofs.Plans
