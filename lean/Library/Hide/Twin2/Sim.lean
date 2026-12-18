-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Sim.lean: the compiler's simulator (Face/CompilerHides) as a drafted world. One form of maker, Honest.maker, at secrets, texts and a law of
what is told, serves both sides: the simulator is the drafted world of the maker at the blank secrets, no texts, what is told drawn from the leak, and the
values "unasked" prescribed (simulator_drafted, an equality of worlds, from Honest.Small.draws alone). Nothing here bounds a distance.
-/
import Hide.Twin2.Drafted
import Hide.Twin2.Program

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference RandomizedOracleAlgorithm

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- The simulator has the form of simulatorAt. -/
theorem simulator_eq (table : Table) : honest.simulator table =
    simulatorAt honest.drafter table (fun mode => (protocol mode).slots) (protocol honest.first).slots := rfl

/-- The seal of a slot and a kind among drawn bytes. -/
def sealAt (mode : T.Mode) (drawn : ℕ → Bytes) (slot kind : ℕ) : Digest :=
  if kind = 2 ∧ (protocol mode).safeguard.isNone then default else digestIn (drawn (4 * slot + kind)) 0

/-- The release at given secrets, with the randomness. -/
def startProgram (secrets : Secrets) (randomness : T.Randomness) : DeterministicOracleAlgorithm (Commitment × List ProofFiles × T.Randomness) := do
  let (commitment, files) ← honest.release honest.first secrets randomness
  pure (commitment, files, randomness)

/-- The draft of a batch at given secrets, texts, tape and drawn seals: first attempts only. -/
def draftProgram (secrets : Secrets) (randomness : T.Randomness) (mode : T.Mode) (texts : List (List Token × List Token)) (tape : Tape mode)
    (drawn : ℕ → Bytes) : DeterministicOracleAlgorithm (Draft (Σ mode, (protocol mode).Outcome)) := do
  let prover := honest.strategy mode secrets randomness tape texts
  let leaves := (List.range (protocol mode).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (sealAt (protocol := protocol) mode drawn slot kind)
  let (files, slots, outcome) ← (protocol mode).writeBatch (honest.committers mode secrets randomness) prover leaves (retry := false)
  pure ⟨files, top slots, ⟨mode, outcome⟩, fun slot => ⟨sealAt (protocol := protocol) mode drawn slot 0, sealAt (protocol := protocol) mode drawn slot 1,
    sealAt (protocol := protocol) mode drawn slot 2, sealAt (protocol := protocol) mode drawn slot 3,
    (prover.seat slot).salt, (prover.seat slot).replySalt, neighbours slots [slot]⟩⟩

/-- **The maker of both sides**, at prescribed values, secrets, the texts of a batch and the law of what is told, given the tape. -/
def _root_.FlashProve.Compiler.Honest.maker (values : BitString → Option Digest) (secrets : Secrets)
    (texts : Batch T.Mode → List (List Token × List Token)) (told : ∀ batch : Batch T.Mode, Tape batch.mode → PMF (Told Report)) :
    Maker T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report where
  Kept := T.Randomness
  start table := (lawOf honest.sample).bind fun randomness =>
    ((startProgram honest secrets randomness).withValues values).asExperimentStep.answeredBy Table.answer table
  draft randomness batch table := (lawOf (honest.seededTape batch.mode)).bind fun tape => (told batch tape).bind fun told =>
    (lawOf (drawList (4 * (protocol batch.mode).slots) 32)).bind fun drawn =>
      (((draftProgram honest secrets randomness batch.mode (texts batch) tape drawn).withValues values).asExperimentStep.answeredBy Table.answer table).map
        fun made => ((made.1, told), made.2)

local instance : LawfulMonad RandomizedOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun {_} x => by
    show x.bind .done = x
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun {_ _ _} x f g => by
    show (x.bind f).bind g = x.bind fun a => (f a).bind g
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))

theorem quiet_bind {α β : Type} {f : α → RandomizedOracleAlgorithm β} (hf : ∀ x, (f x).QueryBound 0) :
    ∀ a : RandomizedOracleAlgorithm α, a.QueryBound 0 → (a.bind f).QueryBound 0
  | .done x, _ => hf x
  | .query _ _, h => h.elim
  | .sample _ k, h => fun d => quiet_bind hf (k d) (h d)

theorem quiet_mapM {α β : Type} {f : α → RandomizedOracleAlgorithm β} (hf : ∀ x, (f x).QueryBound 0) :
    ∀ l : List α, (l.mapM f).QueryBound 0
  | [] => by rw [List.mapM_nil]; trivial
  | x :: l => by
    rw [List.mapM_cons]
    refine quiet_bind (fun y => ?_) _ (hf x)
    refine quiet_bind (fun _ => ?_) _ (quiet_mapM hf l)
    exact trivial

theorem drawBytes_quiet (length : ℕ) : (drawBytes length).QueryBound 0 := fun _ => trivial

theorem drawList_quiet (count length : ℕ) : (drawList count length).QueryBound 0 := by
  refine quiet_bind (fun _ => ?_) _ (quiet_mapM (fun _ => drawBytes_quiet length) _)
  exact trivial

private theorem step_bind {α β : Type} (f : α → DeterministicOracleAlgorithm β) : ∀ a : DeterministicOracleAlgorithm α,
    (a.bind f).asExperimentStep = a.asExperimentStep.bind fun x => (f x).asExperimentStep
  | .done _ => rfl
  | .query x k => by
    simp only [DeterministicOracleAlgorithm.bind, DeterministicOracleAlgorithm.asExperimentStep, RandomizedOracleAlgorithm.bind, step_bind f]

/-- A quiet program, then another, over a table. -/
theorem answeredBy_quiet_bind {α β : Type} (a : RandomizedOracleAlgorithm α) (quiet : a.QueryBound 0) (f : α → RandomizedOracleAlgorithm β) (t : Table) :
    (a.bind f).answeredBy Table.answer t = (lawOf a).bind fun x => (f x).answeredBy Table.answer t := by
  rw [answeredBy_bind, answeredBy_quiet Table.answer (fun _ _ => false) a t quiet, PMF.bind_map]
  rfl

/-- **The simulator's maker is the maker at the blank secrets.** -/
theorem maker_blank (draws : honest.sample.QueryBound 0 ∧ ∀ mode, (honest.seededTape mode).QueryBound 0)
    (leak : Batch T.Mode → PMF (Told Report)) :
    makerOf honest.drafter leak = honest.maker unasked honest.blank (fun _ => []) fun batch _ => leak batch := by
  have start : (makerOf honest.drafter leak).start = (honest.maker unasked honest.blank (fun _ => []) fun batch _ => leak batch).start := by
    funext table
    have e : (honest.drafter.start : RandomizedOracleAlgorithm (Commitment × List ProofFiles × T.Randomness)) =
        (honest.sample.bind fun randomness => (startProgram honest honest.blank randomness).asExperimentStep).withValues unasked := by
      refine congrArg (RandomizedOracleAlgorithm.withValues unasked) (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun randomness => ?_))
      refine Eq.trans ?_ (step_bind _ _).symm
      exact congrArg (RandomizedOracleAlgorithm.bind _) (funext fun x => rfl)
    have key : ((honest.sample.bind fun randomness => (startProgram honest honest.blank randomness).asExperimentStep).withValues unasked).answeredBy
        Table.answer table = (lawOf honest.sample).bind fun randomness =>
          ((startProgram honest honest.blank randomness).withValues unasked).asExperimentStep.answeredBy Table.answer table := by
      rw [withValues_bind, withValues_of_quiet _ _ draws.1, answeredBy_quiet_bind _ draws.1]
      refine congrArg (PMF.bind _) (funext fun randomness => ?_)
      rw [withValues_step]
    exact (congrArg (fun p => RandomizedOracleAlgorithm.answeredBy Table.answer p table) e).trans key
  have draft : (makerOf honest.drafter leak).draft = (honest.maker unasked honest.blank (fun _ => []) fun batch _ => leak batch).draft := by
    funext randomness batch table
    have e : honest.drafter.draft randomness batch.mode =
        ((honest.seededTape batch.mode).bind fun tape => (drawList (4 * (protocol batch.mode).slots) 32).bind fun drawn =>
          (draftProgram honest honest.blank randomness batch.mode [] tape drawn).asExperimentStep).withValues unasked := by
      refine congrArg (RandomizedOracleAlgorithm.withValues unasked) (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun tape => ?_))
      refine congrArg (RandomizedOracleAlgorithm.bind _) (funext fun drawn => ?_)
      refine Eq.trans ?_ (step_bind _ _).symm
      exact congrArg (RandomizedOracleAlgorithm.bind _) (funext fun x => rfl)
    show (leak batch).bind (fun told => ((honest.drafter.draft randomness batch.mode).answeredBy Table.answer table).map _) = _
    rw [e, withValues_bind, withValues_of_quiet _ _ (draws.2 _), answeredBy_quiet_bind _ (draws.2 _)]
    simp only [withValues_bind, withValues_of_quiet _ _ (drawList_quiet _ _), answeredBy_quiet_bind _ (drawList_quiet _ _), withValues_step, PMF.map_bind]
    exact PMF.bind_comm _ _ _
  show (⟨T.Randomness, (makerOf honest.drafter leak).start, (makerOf honest.drafter leak).draft⟩ : Maker _ _ _ _) = ⟨T.Randomness, _, _⟩
  rw [start, draft]
  rfl

/-- **The simulator's ideal world is the drafted world of the maker at the blank secrets.** -/
theorem simulator_drafted (draws : honest.sample.QueryBound 0 ∧ ∀ mode, (honest.seededTape mode).QueryBound 0) (table : Table)
    (leak : Batch T.Mode → PMF (Told Report)) (count : ℕ) :
    (honest.simulator table).world leak count =
      drafted honest.drafter (honest.maker unasked honest.blank (fun _ => []) fun batch _ => leak batch) table
        (fun mode => (protocol mode).slots) (protocol honest.first).slots := by
  rw [simulator_eq, simulator_world, maker_blank honest draws]

end FlashProve.Compiler.Twin2
