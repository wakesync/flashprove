-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.ReadingEq
import Proofs.Plans.Recipes
import Proofs.Plans.Tape

/-! The page's prover, on a listed plan that passes the test, is the kernel's prover. -/

noncomputable section
open Statements HashCore.F128
namespace Proofs.Plans
open Top (tapeOf)
open Check (strategyOf)

/-- The implementation's plan for an attempt of a listed plan. `h` is where its test starts. -/
abbrev planAt (P : ListedProgram) (cfg : KL.Config) (h : KL.Mind) (second : Bool) : KL.Plan :=
  ((KL.Klv.Tries.at P.data second).drafts.map fun D : KL.Draft => D.plan cfg h).getD 0 ⟨[], [], []⟩

theorem instructions_eq (P : ListedProgram) (cfg z₀ C) (h : KL.Mind) (M tapes R second string)
    (left : KL.Klv.Tries.at P.moves second = h.left) (z : z₀ = ScriptsEq.of h.z) (runs : (KL.run cfg h.left h.z).isSome) :
    (proverProgramOf M P z₀ C tapes R).instructions second string =
      instructionsOf M (C string) (proverProgramOf M P z₀ C tapes R).cells (planAt P cfg h second).acts h.left := by
  rw [planAt, Top.unpack_eq]; dsimp only [proverProgramOf]
  rw [Top.attempt_eq, left, z, Top.acts_eq cfg _ _ _ runs]; rfl

/-- These instructions are those of the implementation's acts on these moves, which run from `z`. -/
def Instructs (instructions : List Instruction) (cfg : KL.Config) (G : KL.Ground p128) (slots size : ℕ)
    (acts : List KL.Act) (moves : List KL.Move) (z : KL.State) : Prop :=
  ∃ last, KL.run cfg moves z = some last ∧
    ∀ (α : Type) (t : KL.Tape p128 slots size) ω (result : _ → _ → α) keeps (ours : Held → Prop),
      (∀ σ κ, ours (σ, κ) ↔ keeps last σ κ) → ∀ σ κ, follow ω (tapeOf t) ours instructions z.now (σ, κ) =
        strategyOf (KL.prover cfg G ω (KL.tapeLeaf t) result keeps acts moves z σ κ)

theorem Instructs.follow_eq {instructions cfg G slots size acts moves z} (h : Instructs instructions cfg G slots size acts moves z)
    {α : Type} (t : KL.Tape p128 slots size) (ω) (result : _ → _ → α) {keeps} {ours : Held → Prop}
    (same : ∀ last, KL.run cfg moves z = some last → ∀ σ κ, ours (σ, κ) ↔ keeps last σ κ) (σ κ) :
    follow ω (tapeOf t) ours instructions z.now (σ, κ) =
      strategyOf (KL.prover cfg G ω (KL.tapeLeaf t) result keeps acts moves z σ κ) :=
  let ⟨last, run, k⟩ := h; k α t ω result keeps ours (same last run) σ κ

theorem instructs_plan {P : ListedProgram} {cfg z₀} {G : KL.Ground p128} {C} {M tapes R second string} {h last : KL.Mind} {owed slots}
    (format : C string = G.Format) (gen : M = G.gen) (pt : G.pt = KL.Word.point)
    (left : KL.Klv.Tries.at P.moves second = h.left) (z : z₀ = ScriptsEq.of h.z)
    (run : (planAt P cfg h second).acts.foldlM
      (fun k a => k.step cfg owed (planAt P cfg h second) slots (proverProgramOf M P z₀ C tapes R).cells a) h = some last)
    (done : last.complete cfg) :
    Instructs ((proverProgramOf M P z₀ C tapes R).instructions second string) cfg G slots
      (proverProgramOf M P z₀ C tapes R).cells (planAt P cfg h second).acts h.left h.z := by
  have runs := run_of (List.isEmpty_iff.1 (of_decide_eq_true done).1) _ h run
  refine ⟨last.z, runs, fun α t ω result keeps ours same σ κ => ?_⟩
  rw [instructions_eq P cfg z₀ C h M tapes R second string left z (by rw [runs]; rfl), format]
  subst gen
  exact follow_eq t cfg G (pt.trans codePoint_eq.symm) ω result keeps ours owed _ last same _ h σ κ run

/-- `S` is a kernel of the files `T`, whatever its meaning and its bit checks. -/
structure KernelOf (T : KL.Klv.Papers) (S : KL.Guarded p128) : Prop where
  pair : S.toPair = T.pair := by rfl
  pt : S.pt = KL.Word.point := by rfl
  gen : S.gen = T.kinds.gen p128 := by rfl

theorem instructs_batch {F : KL.Final.PublicFiles} {X : KL.Klv.Scrolls} {S : KL.Guarded p128} (K : KernelOf F.schedules S)
    (passes : (X.plans F.schedules.pair).passes F.schedules.pair) (ruled : 0 < S.batch.rules.length) (second string) :
    let H := X.plans F.schedules.pair
    Instructs ((batchProgramOf F X S.Format).instructions second string) S.config S.toGround H.slots H.size
      (H.plan true second 0).acts (S.online second) S.begin := by
  obtain ⟨pair, pt, gen⟩ := K
  rw [← pair] at passes ⊢
  obtain ⟨last, run, k⟩ := (Option.any_eq_true ..).1 (((of_decide_eq_true passes).2.2.2.2.2.2 0 ruled).2 second).2.2
  exact instructs_plan (h := KL.PairPlans.begin S.toPair second) rfl ((MatricesEq.matrices_eq _).trans gen.symm) pt
    (congrArg (·.online second) pair.symm) ((ReadingEq.begin_eq _).trans (by rw [← pair]; rfl)) run (of_decide_eq_true k).1

end Proofs.Plans
