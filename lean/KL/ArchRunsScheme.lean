-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsScheme.lean: the rule on commit keys, and the games over several runs of the indexer, for the schemes of one setup in KL/ArchScheme.
Limits. Those of KL/ArchTop, KL/ArchRuns and KL/ArchRunsNamed. The inputs that may run all pass the indexer's check, and their files are apart (Apart: no collision of BLAKE2b among what they hash, so the family is a list and not all admitted inputs; an index on each side in all or none; no layout file is indexed).
Runs share a vector of weights. It is one function under one ending (oneFunction), and two for short and long bf16.
That a planner is split is a premise; KL/ArchKeyMet says what the programs compare. A link renews both commitments and is checked under the run of the proof. Nothing is said here of an honest provider. -/
import KL.ArchRunsSound
import KL.ArchKeyMet
import KL.ArchScheme
import KL.ArchRequestSecure
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Final FlashProve.Compiler VerifiableInference
open CommitAndProve.Architecture (Named Claims OneCommitKey)
open Keyed.OneSetup (Planner PublicParameters Spec Par)
/-- **Binding and soundness over runs**, without links and with them, where a commitment is named by its digest. -/
def SoundOverRuns {C : Claims} (X : Named 256 C) {I : Type} (inputs : I → C.Spec × C.Par) (Shares : X.Parts inputs → X.Parts inputs → Prop) (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  (∃ name : ∀ i, (X.argument (X.derived inputs i)).Commitment → Commitment, ∀ i, name i ≍ Glue.digest) ∧
  ∀ name : ∀ i, (X.argument (X.derived inputs i)).Commitment → Commitment, (∀ i, name i ≍ Glue.digest) → (X.runsBy inputs name Shares).IsSound ε ε ∧ (X.linkedRunsBy inputs name Shares).IsSound ε ε
variable [Lifetime]
namespace Glue
section
variable {pp : PublicParameters} (passes : Passes pp)
theorem side_alone (rule : Rule passes) (placing count part) : sideOfNamed (OneSetup.keyed rule placing) count part = sideBy (commitFiles pp.files part) part :=
  (side_moved _ _ _ count count part).trans (side_ofCommitFiles rule count part).1
end
omit [Lifetime] in
theorem same {K K' : CommitKey} {part part' : Part} (e : part = part') (k : K = K') : (sideBy K part).Same (sideBy K' part') := by subst e k; exact ⟨rfl, Proof.one _ _⟩
variable {I : Type} {pp : I → PublicParameters} {passes : ∀ i, Passes (pp i)} (apart : Apart pp passes) (count : I → CommitAndProve.Architecture.Budget Unit (Option Unit))
  {Among : (Σ _ : I, Part) → (Σ _ : I, Part) → Prop} (equivalence : Equivalence Among) (files : ∀ a b, Among a b → Shares pp a b)
include apart equivalence files
theorem alone (rules placings) : let N i := OneSetup.named rules placings (pp i); let R i := OneSetup.relation OneSetup.alone (pp i)
    (∃ name : ∀ i, (N i).argument.Commitment → Commitment, ∀ i, name i ≍ digest) ∧ ∀ name : ∀ i, (N i).argument.Commitment → Commitment, (∀ i, name i ≍ digest) →
      (plainFamily (N · |>.argument) (N · |>.extractor) R count name Among).IsSound runsError runsError ∧ (linkedFamily (N · |>.argument) (N · |>.linking) (N · |>.extractor) R count name Among).IsSound runsError runsError :=
  named_isSound (B := fun i => setupBase (passes i)) (N := fun i => OneSetup.keyed (rules _ (passes i).toPasses) (placings _ (passes i).toPasses))
    (fun i => (setupPlays (passes i) _ (R := (pp i).relation) fun _ _ _ _ => id).moved _ (OneSetup.roomKeys _) (Proof.setupKeys _) fun _ _ _ _ a b => (Proof.holds_iff (allows := fun _ => (pp i).files.allows) (Valid := fun _ => (pp i).files.ValidOutput) (IsVerdict := fun _ => (pp i).files.IsVerdict)).2 ⟨a, b⟩) (fun _ => HEq.refl digest) (setupGames apart.kin).1 (setupGames apart.kin).2 count equivalence
    (fun a b e => (congrArg₂ CommitAndProve.Architecture.Side.Same (side_alone (passes _) ..) (side_alone (passes _) ..)).mpr (same (files a b e).1 (files a b e).2)) fun i => dif_pos (passes i)
end Glue
variable (planner : Planner)
/-- The public parameters of these inputs. -/
abbrev planned {I : Type} (inputs : I → Spec × Par) (i : I) : PublicParameters := ⟨planner (inputs i).1 (inputs i).2, (inputs i).1, (inputs i).2⟩
/-- Parts have blocks of their own: no block of a model is that of constraints. -/
def TellsThePart {B : Type} (block : Spec → Par → Part → B) : Prop := ∀ spec par part spec' par' part', block spec par part = block spec' par' part' → part = part'
omit [Lifetime] in
theorem block_tellsThePart (fields) : TellsThePart (block fields) := fun _ _ _ _ _ _ => block_part
section
variable {planner} {B : Type} {block : Spec → Par → Part → B} (split : Split planner block) (tells : TellsThePart block)
include split tells
/-- **The rule**, for a split planner. -/
theorem oneCommitKey (rules placings) : let X := forASetup planner rules placings
    OneCommitKey X.derive X.argument X.extractor (fun spec par => Passes (X.derive spec par)) block := by
  intro _ spec par spec' par' a b part part' e
  have k {pp} (passes : Passes pp) (count part) : Glue.sideOfNamed (OneSetup.named rules placings pp) count part = _ := (congrArg (Glue.sideOfNamed · count part) (dif_pos passes)).trans (Glue.side_alone passes _ _ count part)
  exact (congrArg₂ CommitAndProve.Architecture.Side.Same (k a _ part) (k b _ part')).mpr (Glue.same (tells _ _ _ _ _ _ e) (split.files a b e))
variable {I : Type} (inputs : I → Spec × Par) {passes : ∀ i, Passes (planned planner inputs i)} (apart : Apart (planned planner inputs) passes)
include apart
/-- **Several runs.** Where blocks are equal, a commitment is checked once and fixes one value for these runs; a yes under any run's key is right for the values so fixed. -/
theorem soundOverRuns (rules placings) : let X := forASetup planner rules placings; SoundOverRuns X inputs (X.SameBlock inputs block) runsError :=
  Glue.alone apart _ (Among := fun a b => block (inputs a.1).1 (inputs a.1).2 a.2 = block (inputs b.1).1 (inputs b.1).2 b.2) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun _ _ e => ⟨tells _ _ _ _ _ _ e, split.files (passes _) (passes _) e⟩) rules placings
end
end KL.Arch
