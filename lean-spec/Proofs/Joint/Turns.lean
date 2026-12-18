-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RecastChosen
import Proofs.Masters.TurnWrapper
import Proofs.Prover.Leak

/-! Any service of the page with renewals' files against any such service of the implementation. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Masters
open FlashProve.Compiler.Joint (ownFace)
open VerifiableInference (RandomizedOracleAlgorithm)

abbrev turnFace (Mode Published : Type) : Interface :=
  ⟨Mode, Published, Option (IndexKey × Bytes ⊕ ProofStrings), Option ProofStrings, ProofStrings × List Bytes, Unit⟩
abbrev Src (Mode Files : Type) := VerifiableInference.Service (ownFace Mode Files ℕ)
abbrev SrcTurn : Type := Option (SrcBatchFile ⊕ List SrcFiles)
abbrev KeyedTurn : Type := Option (KeyedFile ⊕ List SrcFiles)
abbrev Told := Option (List Bool × List ℕ) × Option (List ℕ)

def withScore (score : ClientRequest → Option ℕ) (r : ClientRequest) : VerifiableInference.ClientRequest :=
  ⟨r.nonce, (score r).getD 0 :: r.prompt, r.output⟩

/-- What the page's turns are for the implementation. It is public. -/
structure Turns (Mode Mode' : Type) where
  mode : Mode → Mode'
  /-- None for a renewal. -/
  slots : Mode → Option ℕ

/-- What the start fixes: the one-time files, the modes with their tags, and what is added to the files. -/
structure Now (Mode Mode' : Type) where
  setup : Mode → Setups
  mode : Mode → Mode'
  file : Mode → SrcTurn → KeyedTurn

variable {Mode M Mode' A B B' : Type} (τ : Turns Mode M) (score : Mode → ClientRequest → Option ℕ)
  (Z : Service (turnFace Mode A)) (Z' : Src Mode' B) (admits : Mode → List ClientRequest → Prop) (h : Hash)

structure Sim (slots : Mode → Option ℕ) (ν : Now Mode Mode') (R : List (Mode × KeyedTurn) → Z.State → Z'.State → Prop) : Prop where
  batch : ∀ log a b m l, R log a b → admits m l →
    Coupled (fun y y' => let z := ν.file m y'.1; y.1 = pageTurnFile (ν.setup m) ((slots m).getD 0) z ∧
        (∀ digest, (∀ input ∈ turnInput z, digest = h input) →
          ∀ i < l.length, y.2.1 i = pageTurnPackage (ν.setup m) digest z (y'.2.1 i)) ∧ R (log ++ [(m, z)]) y.2.2 y'.2.2)
      ((Z.batch a m l).run h) ((Z'.batch b (ν.mode m) (l.map (withScore (score m)))).run (ruledHash h))
  bitCheck : ∀ before m z after a b, R (before ++ (m, z) :: after) a b → ∃ e : Option (SrcFiles × List Bytes × List ℕ),
    Z.ask a before.length () = .done (e.map (pageEvidence (ν.setup m) ∘ newPart z), a) ∧ Z'.part b before.length () = .done (e, b)

/-- From these first states the services agree. -/
def Sims (slots : Mode → Option ℕ) (ν : Now Mode Mode') (a : Z.State) (b : Z'.State) : Prop := ∃ R, Sim score Z Z' admits h slots ν R ∧ R [] a b

abbrev Adds (Mode' B M B' : Type) := VerifiableInference.Recast (ownFace Mode' B ℕ) M B' KeyedTurn

variable (X : Adds Mode' B M B') (read : B' → A × (Mode → Setups))

/-- It changes no package, and a bit check only in the file of its batch. -/
structure Plain : Prop where
  part : X.part = newPart
  packages : ∀ k m f h, ((X.file k m f).evaluate h).2 = id
  idle : ∀ k m h, ((X.file k m none).evaluate h).1 = none

def nowOf (k : X.Known) (setup : Mode → Setups) : Now Mode Mode' :=
  ⟨setup, fun m => X.mode k (τ.mode m), fun m f => ((X.file k (X.mode k (τ.mode m)) f).evaluate (ruledHash h)).1⟩

def Starts : Prop := Coupled (fun a b => let k := (X.start b.1 b.2.1).evaluate (ruledHash h); let y := read (X.shows b.2.1 k)
    a.1 = b.1 ∧ a.2.1 = y.1 ∧ Sims score Z Z' admits h τ.slots (nowOf τ h X k y.2) a.2.2 b.2.2)
  (Z.start.run h) (Z'.start.run (ruledHash h))

abbrev keyedFace (M B' : Type) : VerifiableInference.Interface := (ownFace Unit Unit ℕ).as M B' KeyedTurn

@[reducible] def wrapper : TurnWrapper (keyedFace M B') (turnFace Mode A) where
  State := (Mode → Setups) × List Mode
  mode := τ.mode
  ask _ := ()
  start p := ((read p).1, (read p).2, [])
  input := turnInput
  batch s m file digest := (pageTurnFile (s.1 m) ((τ.slots m).getD 0) file, pageTurnPackage (s.1 m) digest file, s.1, s.2 ++ [m])
  part s k _ := pageEvidence (s.2[k]?.elim (([], []), {}, {}) s.1)

def labels : VerifiableInference.Labels (keyedFace M B').Mode (Option ℕ) :=
  { toCarrier := classes, takes := fun _ _ _ => trivial
    label m r := Function.extend τ.mode score default m ⟨r.prompt, r.output, r.nonce⟩ }

variable {τ score Z Z' X read}

theorem label_eq (own : score.FactorsThrough τ.mode) (m r) : (labels (B' := B') τ score).label (τ.mode m) (srcRequest r) = score m r :=
  congrFun (own.extend_apply _ m) _

theorem tag_is (own : score.FactorsThrough τ.mode) (m r) : (labels (B' := B') τ score).tag (τ.mode m) (srcRequest r) = withScore (score m) r :=
  congrArg (fun s : Option ℕ => KL.withClass (s.getD 0) (srcRequest r)) (label_eq (B' := B') own m r)

theorem tags_are (own : score.FactorsThrough τ.mode) (m) (l : List ClientRequest) :
    (l.map srcRequest).map ((labels (B' := B') τ score).tag (τ.mode m)) = l.map (withScore (score m)) := by
  rw [List.map_map]; exact List.map_congr_left fun r _ => tag_is own m r

theorem sameViews {limits : Limits Mode} (plain : Plain X) (own : score.FactorsThrough τ.mode) (starts : ∀ h, Starts τ score Z Z' limits.admits h X read) :
    Proofs.Wrapper.SameViews Z ((wrapper τ read).service (VerifiableInference.Service.grading (I := keyedFace M B')
      ((Z'.recast X).underRule FlashProve.Compiler.endRule :) (labels τ score))) limits := by
  refine .of_couples fun h => ?_
  let Rel (n : ℕ) (a : Z.State) (b : (Z'.recast X).State × (wrapper τ read).State) := ∃ log : List (Mode × KeyedTurn),
    log.length = n ∧ b.2.2 = log.map (·.1) ∧ b.1.2.1 = log.map (·.2) ∧ ∃ R, Sim score Z Z' limits.admits h τ.slots (nowOf τ h X b.1.1 b.2.1) R ∧ R log a b.1.2.2
  refine ⟨Rel, ?_, ?_, ?_⟩
  · rw [TurnWrapper.run_start]
    erw [run_endRuled, run_bind']
    simp only [run_bind', Src.run_step, PMF.pure_bind, run_done, PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure (Z.start.run h)]
    exact (starts h).bind fun _ _ _ _ k => Coupled.pure ⟨k.1, k.2.1, [], rfl, rfl, rfl, k.2.2⟩
  · rintro n a ⟨⟨k, _, b⟩, setup, _⟩ m l ⟨log, rfl, ⟨⟩, ⟨⟩, R, sim, r⟩ - admits
    rw [TurnWrapper.run_batch]
    erw [run_endRuled, tags_are own, run_bind']
    simp only [run_bind', Src.run_step, PMF.pure_bind, run_done, PMF.map_bind, PMF.pure_map, plain.packages]
    rw [← PMF.bind_pure ((Z.batch a m l).run h)]
    exact (sim.batch _ _ _ m l r admits).bind fun y _ y' _ ⟨file, packages, next⟩ => Coupled.pure
      ⟨file, packages _ fun input e => congrArg (Option.elim · _ h) e, _, List.length_append, by simp, by simp [nowOf], R, sim, next⟩
  · rintro n a ⟨⟨k, _, b⟩, setup, _⟩ i ⟨⟩ ⟨log, rfl, ⟨⟩, ⟨⟩, R, sim, r⟩ lt
    dsimp only at lt r sim
    obtain ⟨e, u, v⟩ := sim.bitCheck (log.take i) log[i].1 log[i].2 (log.drop (i + 1)) a b (by simpa using r)
    rw [List.length_take, min_eq_left lt.le] at u v
    rw [TurnWrapper.run_bitCheck]
    erw [run_endRuled, u, run_bind', v]
    simp only [run_done, PMF.pure_bind, PMF.pure_map]
    refine Coupled.pure ⟨?_, log, rfl, rfl, rfl, R, sim, r⟩
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt, plain.part, Option.map_some, Option.bind_some, Option.map_map]; rfl

/-- The implementation admits this turn, and tells its leak. -/
def Tells (τ : Turns Mode M) (score : Mode → ClientRequest → Option ℕ) (takes : M → List VerifiableInference.ClientRequest → Prop)
    (tells : VerifiableInference.Batch M → Told) (leak : Batch Mode → PMF (List (Option ℕ × ℕ) × List ℕ)) (b : Batch Mode) : Prop :=
  takes (τ.mode b.mode) ((b.members.map (·.1)).map (withScore (score b.mode))) ∧
  ∃ y, leak b = PMF.pure y ∧ b.corrupted.map (score b.mode) = y.1.map (·.1) ∧
    tells ⟨τ.mode b.mode, b.members.map fun r => (withScore (score b.mode) r.1, r.2)⟩ =
      ((τ.slots b.mode).map fun _ => (y.1.map (·.1.isSome), y.1.map (·.2)), (τ.slots b.mode).map fun _ => y.2)

variable (τ X read) in
@[reducible] def simulator (sim : VerifiableInference.ServiceSimulator (ownFace Mode' B ℕ) (Option (List Bool × List ℕ)) (Option (List ℕ))) :
    ServiceSimulator (turnFace Mode A) (List (Option ℕ × ℕ)) (List ℕ) :=
  (wrapper τ read).simulator (VerifiableInference.ServiceSimulator.grading (I := keyedFace M B') (X.simulator sim :) classes)
    (fun m _ told => (told.map (·.1), (τ.slots m).map fun _ => (told.map (·.1.isSome), told.map (·.2)))) fun m verdicts => (τ.slots m).map fun _ => verdicts

/-- What the tagged modes admit and tell is what the plain ones do. -/
structure Keeps (X : Adds Mode' B M B') (takes : M → List VerifiableInference.ClientRequest → Prop) (tells : VerifiableInference.Batch M → Told)
    (takes' : Mode' → List VerifiableInference.ClientRequest → Prop) (tells' : VerifiableInference.Batch Mode' → Told) : Prop where
  takes : ∀ k m l, takes m l → takes' (X.mode k m) l
  tells : ∀ k (b : VerifiableInference.Batch M), tells' ⟨X.mode k b.mode, b.members⟩ = tells b

theorem ruled_recast {takes tells takes' tells' sim ε a t} (keeps : Keeps X takes tells takes' tells') (few : X.Asks a (5 * 2 ^ 47 + 4))
    (zk : VerifiableInference.ZeroKnowledgeBy sim Z' (fun b => PMF.pure (tells' b)) ⟨takes', t, 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + a, 2 ^ 64⟩ ε) :
    VerifiableInference.ZeroKnowledgeBy (I := keyedFace M B') (X.simulator sim :) ((Z'.recast X).underRule FlashProve.Compiler.endRule :) (fun b => PMF.pure (tells b))
      ⟨takes, t, 2 ^ 64 + t, 2 ^ 64⟩ (ε + 1 / 2 ^ 250) :=
  (VerifiableInference.Recast.hides (limits := ⟨takes', t, 2 ^ 64 + t, 2 ^ 64⟩) keeps.takes (fun k b => congrArg PMF.pure (keeps.tells k b)) few zk).underRule FlashProve.Compiler.endRule_rare

theorem fits {admits takes tells leak t} (own : score.FactorsThrough τ.mode) (told : ∀ b : Batch Mode, admits b.mode (b.members.map (·.1)) → Tells τ score takes tells leak b) :
    (wrapper τ read).Fits ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ ⟨fun m l => takes m (l.map ((labels (B' := B') τ score).tag m)), t, 2 ^ 64 + t, 2 ^ 64⟩ := by
  refine ⟨fun m l a => ?_, le_rfl, le_rfl, .inl le_rfl⟩
  have e : (l.map fun r => (r, true)).map (·.1) = l := by simp [Function.comp_def]
  have k := (told ⟨m, l.map fun r => (r, true)⟩ (by dsimp only; rwa [e])).1
  dsimp only at k
  rw [e] at k
  exact (congrArg (takes _) (tags_are own m l)).mpr k

theorem leaks {takes tells leak b} (own : score.FactorsThrough τ.mode) (told : Tells τ score takes tells leak b) :
    (labels (B' := B') τ score).leak (fun b => PMF.pure (tells b)) ((wrapper τ read).srcBatch b) = (leak b).map fun x =>
      ((x.1.map (·.1), (τ.slots b.mode).map fun _ => (x.1.map (·.1.isSome), x.1.map (·.2))), (τ.slots b.mode).map fun _ => x.2) := by
  let L := labels (B' := B') τ score
  obtain ⟨-, y, e, scores, t⟩ := told
  have members : (L.batch ((wrapper τ read).srcBatch b)) = ⟨τ.mode b.mode, b.members.map fun r => (withScore (score b.mode) r.1, r.2)⟩ :=
    congrArg (VerifiableInference.Batch.mk _) ((List.map_map ..).trans (List.map_congr_left fun r _ => Prod.ext (tag_is own _ _) rfl))
  show (PMF.pure (tells (L.batch ((wrapper τ read).srcBatch b)))).map
    (fun z => ((((wrapper τ read).srcBatch b).corrupted.map (L.label (τ.mode b.mode)), z.1), z.2)) = _
  rw [e, members, t, PMF.pure_map, PMF.pure_map, TurnWrapper.srcBatch_corrupted, List.map_map]
  exact congrArg PMF.pure (Prod.ext (Prod.ext ((List.map_congr_left fun r _ => label_eq own _ r).trans scores) rfl) rfl)

theorem hides {admits takes tells leak sim ε t} (plain : Plain X) (own : score.FactorsThrough τ.mode) (starts : ∀ h, Starts τ score Z Z' admits h X read)
    (told : ∀ b : Batch Mode, admits b.mode (b.members.map (·.1)) → Tells τ score takes tells leak b)
    (zk : VerifiableInference.ZeroKnowledgeBy (I := keyedFace M B') (X.simulator sim :) ((Z'.recast X).underRule FlashProve.Compiler.endRule :) (fun b => PMF.pure (tells b))
      ⟨takes, t, 2 ^ 64 + t, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (simulator τ X read sim) Z leak ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ ε :=
  ((sameViews (limits := ⟨admits, t, 2 ^ 64, 2 ^ 64⟩) plain own starts).zeroKnowledgeBy ..).2 (TurnWrapper.zeroKnowledgeBy _ _ _ (fits own told) (fun b a => leaks own (told b a))
    (FlashProve.Grading.zeroKnowledge (I := keyedFace M B') (labels τ score) (limits := ⟨takes, t, 2 ^ 64 + t, 2 ^ 64⟩) (zk := zk)
      (by exact ⟨rfl, rfl, rfl, fun _ _ => id⟩) (by intro _ _ _ _ _; trivial)))

end Proofs.Joint
