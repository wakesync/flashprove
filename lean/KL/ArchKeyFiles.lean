-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchKeyFiles.lean: the files of a commit program, split planners, and the runs of the scheme of one setup in the shape of KL/ArchRuns. Definitions. -/
import KL.ArchRunsCore
import KL.ArchFromKeyed
import KL.OnceSchemeSetup
import KL.FinalCommitKey
import KL.FinalOnceSetsRun
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Final FlashProve.Compiler VerifiableInference
open CommitAndProve.Architecture (Budget Extractor)
open Keyed.OneSetup (Planner PublicParameters Spec Par)
/-- The model (none) and the one committed block of constraints. -/
abbrev Part : Type := CommitAndProve.Architecture.Part 1
/-- The record of a part's commit program: code, sizes, frame, first bytes, programs with their data, kinds of matrices, format. -/
def commitFiles (files : PublicFiles) : Part → CommitKey | none => files.modelKey | some _ => files.safeguardKey
variable [Lifetime]
abbrev Passes (pp : PublicParameters) : Prop := Keyed.Once.OneSetup.Passes pp
abbrev Rule {pp : PublicParameters} (passes : Passes pp) : Type := Keyed.OneSetup.Rule passes.toPasses
/-- **A split planner**: where its files pass, those of each commit program follow from what block names. If that is all inputs, every planner is split; KL/ArchKeyMet has the block that is meant. -/
def Split (planner : Planner) {B : Type} (block : Spec → Par → Part → B) : Prop :=
  ∃ own : B → CommitKey, ∀ spec par, Passes ⟨planner spec par, spec, par⟩ → ∀ part, commitFiles (planner spec par).files part = own (block spec par part)
section
open CommitAndProve.Architecture.FromKeyed Keyed.Once.OneSetup
variable {pp : PublicParameters} {passes : Passes pp} (rule : Rule passes) (count : Budget Unit (Option Unit))
/-- The steps in the shape of KL/ArchNotion, without links and with them, for any count. -/
abbrev steps := argument (keyed rule).argument (fun _ => ()) count
abbrev linkedSteps := (links (fun _ => ()) count (keyed rule).linking.byKey).argument fun _ => ()
abbrev extracts : Extractor (steps rule count) := extractor _ count (keyed rule).extractor
end
/-- What is asked of the files of all runs together. -/
structure Apart {I : Type} (pp : I → PublicParameters) (passes : ∀ i, Passes (pp i)) : Prop where
  unlisted : ∀ i, (pp i).files.Unlisted
  /-- On each side all commit programs have an index, or none has. -/
  indexed : ∀ i j guard, (pp i).files.kernel.hasIndex guard = (pp j).files.kernel.hasIndex guard
  noCollision : Set.InjOn Bridge.hexDigest {x | ∃ i, x ∈ Bridge.Tie.digested (pp i).texts (pp i).files.schedules (pp i).files.layout ∨ x ∈ (passes i).toPasses.setup.onceDigested}
variable {I : Type} {pp : I → PublicParameters} {passes : ∀ i, Passes (pp i)} (rule : ∀ i, Rule (passes i)) (count : I → Budget Unit (Option Unit))
variable (pp) in
/-- The same part, with the same commit files. -/
def Shares (a b : Σ _ : I, Part) : Prop := a.2 = b.2 ∧ commitFiles (pp a.1).files a.2 = commitFiles (pp b.1).files b.2
/-- In queries, namings and runs. -/
def runsError (queries namings runs : ℕ) : ℝ≥0∞ :=
  queries / 2 ^ 128 + 47 / 2 ^ 125 + 3 * (runs - 32 : ℕ) / 2 ^ 140 + 2 * collisionError (queries + namings + 2 ^ 49 * runs + 2 ^ 50) + 1 / 2 ^ 250 + setupError
end KL.Arch
