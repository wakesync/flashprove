-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOncePublished.lean: KL/FinalKeyedPublished under keys for batch and one-time files. -/
import KL.FinalKeyedPublished
import KL.FinalOnceServe
import KL.FinalOnceMore
noncomputable section
namespace FlashProve.Compiler.PasteToll
open KL KL.Paths VerifiableInference Tolls
local notation "Alg" => DeterministicOracleAlgorithm
theorem once_ruled {p : ℕ} [Big p] {G : Guarded p} (F : G.FormedOnce) (yes : G.passes) (frames front frame U proof made cs files) :
    FewAlg (((G.outer frames front frame U proof).paste made cs files).underRule endRule) (G.index.pieces.length + 2 * (2 ^ 45 + 100) + (G.toPair.sizes.start + 2 ^ 42)) Any := by
  have k guard (has : G.hasIndex guard) {A} (part : Committed ℕ A) (a : part.anchor.2.Regular) t z s c f w r :
      Toll (m := Alg) (((G.stack guard).onceKey (G.stackAt guard) t z).paste part s c f w r) (effort ((G.stack guard).offline false).moves + effort ((G.stack guard).offline true).moves + 2 ^ 41) Any := by
    refine last (m := Alg) (Pays.closed (show Toll (m := Check) _ _ Any from off_whole (seq (P := fun x : _ × _ × List (ℕ × TreeShape × Bytes) => ∀ e ∈ x.2.2, e.2.1.Regular) ?_ fun x reg => last (off_recode (fun _ => ret trivial) _ ?_ _ ?_ _ _ reg) fun _ _ => ret trivial))) fun _ _ => ret trivial
    · exact seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (offLiftR (off_commitment ..)) fun _ _ => seq (offGuardR _) fun _ _ => seq (offLiftR (off_fileHashes _)) fun _ _ =>
        seq (off_unseal _ _) fun _ _ => seq (offLiftR (off_chain ..)) fun _ _ => ret (List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 (seal_regular _)⟩)
    all_goals
      show _; dsimp only [System.onceKey]; unfold System.onceRounds; split; swap; · trivial
      intro found
      obtain ⟨v, e, -, wide⟩ := (((F.at guard s has).1.tagged t).calm z (Iop.isSecond x.1.1) _).2
      dsimp only; rw [e]
    · exact wide_trees (cards := fun _ => 0) wide
    · refine ((dues_dress (fun _ => rfl) v 0 0 0).mono (dues_le ..)).mono ?_
      rw [← (Guarded.stackAt_same F guard s).1]; cases Iop.isSecond x.1.1; exacts [Nat.le_add_right .., Nat.le_add_left ..]
  have start : G.toPair.sizes.start = 41 * _ + effort (G.model.offline false).moves + effort (G.model.offline true).moves + 64 + (41 * _ + effort (G.safe.offline false).moves + effort (G.safe.offline true).moves + 64) + _ := rfl
  refine Pays.few (P := Any) (Pays.mono (fun _ => id) (show Toll (m := Alg) _ (effort (G.model.offline false).moves + effort (G.model.offline true).moves + 2 ^ 41 + (effort (G.safe.offline false).moves + effort (G.safe.offline true).moves + 2 ^ 41)) Any from
    seq (off_draw _) fun _ _ => both (P := Any) ?_ fun _ _ => last (P := Any) ?_ fun _ _ => ret trivial) (by omega)) (F.few_paste frames front frame U proof yes ..)
  · show Toll (m := Alg) (Option.elim (G.onceKey false _) _ _) _ _
    unfold Guarded.onceKey; split; exacts [k false ‹_› _ (by trivial) .., ret trivial]
  · show Toll (m := Alg) (Option.elim (Option.bind (G.onceKey true _) _) _ _) _ _
    unfold Guarded.onceKey; split; exacts [k true ‹_› _ (by trivial) .., ret trivial]
end FlashProve.Compiler.PasteToll
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
variable {Mode Tag V R G Q Ix Z W S : Type} {T : ServiceTypes} {Tape : T.Mode → Type} {protocol : Z → T.Mode → Protocol T.Weights G V} {modes : Modes (Mode × Tag) W S V} (Y : Outer modes) {W' S' : Z → Type} {modes' : ∀ x, Modes (Mode × Tag) (W' x) (S' x) V}
  (X : ∀ x, Sealing (modes' x)) (N : Z → Indexing Mode Tag) (z : Z → Stamp Mode) (named : T.Mode ≃ Mode × Tag) (first : DeterministicOracleAlgorithm Z)
/-- A prover that keeps nothing but secrets and randomness: it makes files and all seals anew for each proof. -/
def anew (honest : ∀ x, Compiler.Honest (protocol x) Q Tape R) (x : Q) (r : T.Randomness) (mode : Mode) (text : List Token × List Token) : RandomizedOracleAlgorithm Y.Proof := do
  let made ← first.asExperimentStep
  let (commitment, files) ← ((honest made).release (honest made).first x r).asExperimentStep
  let one := files.headD CodeToy.Argument.noFiles
  let index := (N made).at (← (N made).run.asExperimentStep) mode
  let own ← ((z made).paste (commitment, one.safeguardCommitment) (one.weights, one.safeguardWeights)).asExperimentStep
  let tape ← (honest made).seededTape (named.symm (mode, index.tag))
  let proved ← ((honest made).prove (named.symm (mode, index.tag)) x r tape [text] fun _ => littleEndian 32 0).asExperimentStep
  let pasted ← ((X made).paste index (commitment, one.safeguardCommitment) mode { (proved 0).1 with client := [] } (none, none)).asExperimentStep
  pure ((mode, index.tag), (z made).pack mode index.sealed, { newly own { (proved 0).1 with batch := pasted.batch, client := [] } with client := (proved 0).1.client }, none, none)
end KL.Paths.Outer
namespace KL.Final.Provider
open KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
variable {setup : Setup} (provider : Provider setup) (routines : provider.Routines)
abbrev stampedBy (tables : setup.kernel.Witnesses) (made : Stamps) := provider.taggedUnder (setup.stamped setup.own made) tables setup.kernel.forest
def onceAnew (weights : setup.Weights) (r : setup.kernel.Both provider.planned × Salts) (text : List Token × List Token) : RandomizedOracleAlgorithm setup.KeyedProof :=
  setup.outer.anew (T := Spun.dressedTypes (setup.kernel.tagged 0) provider.planned) (fun made => setup.sealingUnder (setup.stamped setup.own made)) (fun made => setup.indexingUnder (setup.stamped setup.own made)) setup.outer.stamp (.refl _) setup.outer.make
    (provider.stampedBy (routines weights).2.tables) (weights, (routines weights).1) r provider.somePlaces text
abbrev idleOnce {setup : Setup} (places : setup.Places) : ArgumentSystem := setup.onceSystem ⟨.done (fun _ => 0, fun _ => []), fun _ _ _ _ => .done (noProof places)⟩
def forOnce (r : setup.kernel.Both provider.planned × Salts) : (idleOnce provider.somePlaces).CommitmentRandomness := (setup.kernel.model.tailOf _ r.1.1 0, r.2)
/-- **The system under all keys** with the defined prover. -/
def onceSystemBy : ArgumentSystem :=
  { idleOnce provider.somePlaces with
    PublicParameters := Unit, publicParameters _ := (), CommitmentRandomness := setup.kernel.Both provider.planned × Salts
    sampleCommitmentRandomness := (provider.taggedUnder setup.own provider.tables setup.kernel.forest).sample.underRule endRule
    commit weights r := (idleOnce provider.somePlaces).commit weights (provider.forOnce r)
    prove weights r prompt output := RandomizedOracleAlgorithm.underRule endRule <| if setup.ValidOutput weights prompt output then provider.onceAnew routines weights r (prompt, output) else pure (noProof provider.somePlaces) }
end KL.Final.Provider
namespace KL.Published
open KL.Klv KL.Final FlashProve0160 FlashProve0160.Bridge FlashProve0160.AtEveryRequest
open scoped ENNReal Classical
variable {setup : Final.Setup} (scoreClass : ℕ) (head : List Token)
variable (setup) in
/-- As keyedBudget, with the one-time indexes and their openings: under 2^53, or 2^56. -/
def onceBudget : ℕ := 14 * 2 ^ 48 + 16 * tier setup.schedules.pair
theorem onceBudget_lt : onceBudget setup < 2 ^ 56 ∧ (tier setup.schedules.pair = 2 ^ 48 → onceBudget setup < 2 ^ 53) := by
  unfold onceBudget; obtain e | e := Lifetime.tiers setup.schedules.pair <;> rw [e] <;> norm_num
namespace Proof
section
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve Paths
variable {setup : Final.Setup} (formed : setup.FormedOnce) (provider : Provider setup) (routines : provider.Routines)
theorem samplesOnce (w h made) : (provider.onceSystemBy routines).sampleCommitmentRandomness.run h = (provider.stampedBy (routines w).2.tables made).sample.run (endRule.on h) := run_underRule ..
theorem commitsOnce (w h r made) : let P := provider.stampedBy (routines w).2.tables made; ((provider.onceSystemBy routines).commit w r).evaluate h = ((P.release P.first (w, (routines w).1) r).evaluate (endRule.on h)).1 :=
  (evaluate_underRule ..).trans (.symm ((congrArg Prod.fst (evaluate_bind ..)).trans release_commitments.1))
include formed
attribute [local irreducible] VerifiableInference.SoundForWith VerifiableInference.BindsWith in
theorem soundOnce : VerifiableInference.SoundForWith (provider.onceSystemBy routines) setup.extractor setup.ValidOutput keyedError ∧ VerifiableInference.BindsWith (provider.onceSystemBy routines) setup.extractor keyedError :=
  have k := Final.Once.soundness setup formed ⟨.done (fun _ => 0, fun _ => []), fun _ _ _ _ => .done (Provider.noProof provider.somePlaces)⟩
  ⟨sound_read k.1 _ _ _ _, binds_read (A := Provider.idleOnce provider.somePlaces) provider.forOnce k.2 _ _ _⟩
end
end Proof
theorem Proof.noYes (places : setup.Places) (h c p o) : (setup.onceVerify c p o (Provider.noProof places)).evaluate h = false := by
  refine (VerifiableInference.evaluate_underRule ..).trans ((some_eq ..).trans ?_)
  simp [Paths.Outer.check, Paths.Outer.batch, Paths.Outer.front, PublicFiles.outer, Guarded.outer, Guarded.sealing, Guarded.unseals, Provider.noProof]
end KL.Published
