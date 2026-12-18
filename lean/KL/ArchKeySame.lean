-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchKeySame.lean: commit key, openings, check of the commitment and extractor of a part are those of the record of its commit program. -/
import KL.ArchKeyFiles
import KL.ArchKeyOf
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Architecture (Budget)
local notation "Side" => CommitAndProve.Architecture.Side
open Keyed.OneSetup (PublicParameters)
/-- The side of a commitment scheme under this key. No public string is drawn. -/
def sideOf {Secret : Type} (part : CommitKey.Part Secret) (key : Hash → Option (Paths.Once ℕ)) : Side 256 where
  Data := Secret
  CommitKey := Unit × Option (Paths.Once ℕ)
  Commitment := Keyed.Sealed
  CommitProof := Bytes
  keys f := {((), key (endRule.on f))}
  Opens f _ cm secret := ∃ coins, (part.commit secret coins).evaluate (endRule.on f) = cm.1
  verifyCommit f _ cm proof := .pure (Check.at (endRule.on f) (Keyed.Once.checkUnder part.committed [] (key (endRule.on f)) cm proof)).isSome
  extract _ _ cm := part.extractor cm.1
/-- **The side that a record gives**, as that of the model or of the block. -/
def sideBy (key : CommitKey) : Part → Side 256 | none => sideOf key.model key.at | some _ => sideOf key.safeguard key.at
namespace Proof
theorem side_ext {lam} {D K C P : Type} {keys keys' : CommitAndProve.Oracle lam → Set K} {a : ∀ f, keys f → C → D → Prop} {a' : ∀ f, keys' f → C → D → Prop} {b : ∀ f, keys f → C → P → PMF Bool} {b' : ∀ f, keys' f → C → P → PMF Bool}
    {c : ∀ f, keys f → C → CommitAndProve.Trace lam → Option D} {c' : ∀ f, keys' f → C → CommitAndProve.Trace lam → Option D} (e : keys = keys')
    (rest : ∀ f k (m : k ∈ keys f) (m' : k ∈ keys' f), a f ⟨k, m⟩ = a' f ⟨k, m'⟩ ∧ b f ⟨k, m⟩ = b' f ⟨k, m'⟩ ∧ c f ⟨k, m⟩ = c' f ⟨k, m'⟩) : (⟨D, K, C, P, keys, a, b, c⟩ : Side lam) = ⟨D, K, C, P, keys', a', b', c'⟩ := by
  subst e
  obtain rfl : a = a' := funext₂ fun f k => (rest f k.1 k.2 k.2).1
  obtain rfl : b = b' := funext₂ fun f k => (rest f k.1 k.2 k.2).2.1
  obtain rfl : c = c' := funext₂ fun f k => (rest f k.1 k.2 k.2).2.2
  rfl
/-- The check asks for the string and doesn't read it. -/
theorem deaf {Secret : Type} {part : CommitKey.Part Secret} (deaf : part.Deaf) (key : CommitKey) (h h' pieces cm proof) :
    Check.at h (Keyed.Once.checkUnder part.committed pieces (key.at h') cm proof) = Check.at h (Keyed.Once.checkUnder part.committed [] (key.at h') cm proof) := by
  have z : (drawString []).evaluate h = [] := rfl
  have k : ∀ x ∈ key.at h', ∀ s, x.rounds s = x.rounds [] := fun x m s => by cases (Option.ite_none_right_eq_some.1 m).2; rfl
  generalize key.at h' = K at k
  simp only [Keyed.Once.checkUnder, Paths.Once.lone, Check.at_bind, Check.at_liftM, Option.bind_some, z]
  cases K
  · simp only [Option.elim_none, Committed.first, (deaf ((drawString pieces).evaluate h)).1]
  · simp only [Option.elim_some, Paths.Once.first, Paths.firstWith, k _ rfl ((drawString pieces).evaluate h)]
variable [Lifetime] {pp : PublicParameters} {passes : Passes pp} (rule : Rule passes) (count : Budget Unit (Option Unit))
open Keyed.Once.OneSetup in
theorem indexed (f) : ∃ keys, (keyed rule).argument.index.run f = .pure (some keys) ∧ keys.1 = (((), pp.files.indexedKey false (endRule.on f)), (), pp.files.indexedKey true (endRule.on f)) := by
  refine ⟨_, Keyed.CommitKeys.index_run (names := Keyed.Indexed.Proof.keys _ _ _ _ _ _ endRule ((Keyed.Indexed.OneSetup.index passes.toPasses).evaluate (endRule.on f))) ?_, ?_⟩
  · exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.Indexed.Proof.run_reading ..)).trans (PMF.pure_bind ..))
  · exact congrArg (fun x : Option (Paths.Once ℕ) × Option (Paths.Once ℕ) => (((), x.1), (), x.2)) (through_evaluate_bind ..)
omit [Lifetime] in
theorem yes_iff {f} {step : DeterministicOracleAlgorithm Commitment} {c} : true ∈ ((Keyed.ruled (DeterministicOracleAlgorithm.asExperimentStep do pure (decide ((← step) = c)))).run f).support ↔ step.evaluate (endRule.on f) = c := by
  rw [Keyed.Proof.Sound.run_step, PMF.support_pure, Set.mem_singleton_iff, evaluate_bind, evaluate_pure, eq_comm, decide_eq_true_iff]
theorem side_eq (part : Part) : (steps rule count).side (extracts rule count) part = sideBy (commitFiles pp.files part) part := by
  let setup := passes.toPasses.setup
  have keys f : ((steps rule count).side (extracts rule count) part).keys f = {CommitAndProve.Architecture.FromKeyed.both ((), pp.files.indexedKey false (endRule.on f)) ((), pp.files.indexedKey true (endRule.on f)) part} := by
    obtain ⟨own, a, b⟩ := indexed rule f
    have e : (steps rule count).index.run f = .pure (some (CommitAndProve.Architecture.FromKeyed.keys _ (fun _ => ()) own)) := (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) a).trans (PMF.pure_bind ..))
    refine Set.ext fun ck => ?_
    show (∃ keys, some keys ∈ ((steps rule count).index.run f).support ∧ keys.1 part = ck) ↔ _
    simp only [e, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, exists_eq_left, CommitAndProve.Architecture.FromKeyed.keys, b]
    exact eq_comm
  obtain _ | b := part
  · have k := modelReadsItsKey setup
    refine side_ext (funext fun f => (keys f).trans (congrArg (fun x => {((), x)}) (indexedKey_eq setup false _))) fun f ck _ m => ⟨funext₂ fun cm w => propext (exists_congr fun r => yes_iff.trans ?_), funext₂ fun cm π => ?_, funext fun cm => (congrFun k.2.1 cm.1 :)⟩
    · have := k.2.2.1 f w r; rw [PublicFiles.commit, evaluate_underRule, evaluate_underRule] at this
      exact iff_of_eq (congrArg (· = _) this)
    · cases m
      exact (Keyed.Proof.Sound.run_decides ..).trans (congrArg (PMF.pure ·.isSome) ((congrArg (fun p : Committed ℕ _ => Check.at _ (Keyed.Once.checkUnder p _ _ cm π)) k.1.1).trans (deaf (CommitKey.model_deaf _) ..)))
  · have k := safeguardReadsItsKey setup
    refine side_ext (funext fun f => (keys f).trans (congrArg (fun x => {((), x)}) (indexedKey_eq setup true _))) fun f ck _ m => ⟨funext₂ fun cm s => propext ?_, funext₂ fun cm π => ?_, funext fun cm => (congrFun k.2.1 cm.1 :)⟩
    · have e τ r x := k.2.2.1 f s τ r x
      simp only [PublicFiles.commitSafeguard, evaluate_underRule] at e
      refine ⟨fun ⟨⟨⟨τ, r⟩, x⟩, y⟩ => ⟨_, (e τ r x).symm.trans (yes_iff.1 y)⟩, fun ⟨⟨⟨τ, r⟩, x⟩, y⟩ => ⟨((τ, fun _ => r []), x), yes_iff.2 ((e τ _ x).trans (.trans ?_ y))⟩⟩
      exact Final.Proof.commit_at rfl .rfl rfl rfl
    · cases m
      exact (Keyed.Proof.Sound.run_decides ..).trans (congrArg (PMF.pure ·.isSome) ((congrArg (fun p : Committed ℕ _ => Check.at _ (Keyed.Once.checkUnder p _ _ cm π)) k.1.1).trans (deaf (CommitKey.safeguard_deaf _) ..)))
theorem linked_eq (part : Part) : (linkedSteps rule count).side (extracts rule count) part = (steps rule count).side (extracts rule count) part := by
  refine side_ext (funext fun f => Set.ext fun ck => ?_) fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  obtain ⟨own, a, -⟩ := indexed rule f
  have e : (steps rule count).index.run f = .pure (some (CommitAndProve.Architecture.FromKeyed.keys _ (fun _ => ()) own)) := (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) a).trans (PMF.pure_bind ..))
  have e' : (linkedSteps rule count).index.run f = .pure (some _) := (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) e).trans (PMF.pure_bind ..))
  show (∃ keys, some keys ∈ ((linkedSteps rule count).index.run f).support ∧ keys.1 part = ck) ↔ ∃ keys, some keys ∈ ((steps rule count).index.run f).support ∧ keys.1 part = ck
  simp only [e, e', PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, exists_eq_left]
  rfl
omit [Lifetime] in
theorem one (key : CommitKey) (part : Part) (f : Hash) : ((sideBy key part).keys f).Subsingleton := by cases part <;> exact Set.subsingleton_singleton
end Proof
variable [Lifetime] {pp pp' : PublicParameters} {passes : Passes pp} {passes' : Passes pp'} (rule : Rule passes) (rule' : Rule passes') (count count' : Budget Unit (Option Unit)) (part : Part)
/-- **The side of a part is that of its commit files**: key, openings, check and extractor read these and the hash function alone. -/
theorem side_ofCommitFiles : (steps rule count).side (extracts rule count) part = sideBy (commitFiles pp.files part) part ∧ (linkedSteps rule count).side (extracts rule count) part = sideBy (commitFiles pp.files part) part :=
  ⟨Proof.side_eq .., (Proof.linked_eq ..).trans (Proof.side_eq ..)⟩
end KL.Arch
