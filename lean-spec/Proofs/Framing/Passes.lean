-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Catalog.Bridge
import Proofs.Executable.Lemmas
import Proofs.Existence.Tables
import Proofs.Framing.Reduction
import Proofs.Goals.FramingDigests
import Proofs.Picked.Transfer

open scoped Proofs.Conditions

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace Proofs.Framing

section
open KL KL.Final KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference

/-- The implementation's count, for the given number of rooms. -/
theorem sealing_count {kinds : ℕ → Bool} {rooms : Rooms kinds} (read : rooms.Read) : read.onceSealing.asExperimentStep.QueryBound (138 + 65 * (rooms.last + 1)) := by
  let x i : KL.Final.Picked := ⟨rooms.setup i, _, _, read.read i, [], [], [], [], [], [], [], none⟩; have few i := (Final.Proof.taken (x i)).2.1
  exact FewAlg.queryBound (Q := Any) (Counted.step (few_le (few_mapM (c := 65) fun i _ => Counted.step (Final.Proof.deepKeying_few (rooms.setup i) _) (fun _ _ => Counted.step (Final.Proof.batchUnder_few (by exact few i 2 (by decide)) _) (fun _ _ => Counted.done trivial) (by decide)) (by decide))
    (show _ ≤ 65 * (rooms.last + 1) by simp; omega)) (fun _ _ => Counted.step (Final.Once.Proof.framing_few (Final.Once.Brought.briefOf (x 0) false :)) (fun _ _ => Counted.step (Final.Once.Proof.framing_few (Final.Once.Brought.briefOf (x 0) true :))
    (fun _ _ => Counted.step (Final.Proof.modelFraming_few ..) (fun _ _ => Counted.step (Final.Proof.guardFraming_few ..) (fun _ _ => Counted.step (Final.Proof.firstUnder_few (by exact few 0 0 (by decide)) _)
    (fun _ _ => Counted.step (Final.Proof.firstUnder_few (by exact few 0 1 (by decide)) _) (fun _ _ => Counted.done trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))

theorem sealing_frame {kinds : ℕ → Bool} {rooms : Rooms kinds} (read : rooms.Read) (h) : (read.onceSealing.evaluate h).frame =
    (modelFraming (rooms.files 0).schedules (rooms.files 0).layout ((rooms.setup 0).modelPart (read.statement 0))).evaluate h := by
  simp only [Rooms.Read.onceSealing, Statements.Src.evaluate_bind, Statements.Src.evaluate_pure]

theorem framing_congr {T T' L L'} (e : reading T L false = reading T' L' false) : modelFraming T L = modelFraming T' L' := by
  funext _; simp only [modelFraming, e]
end

open Statements

/-- One set of checked files. -/
def oneComponent (files : ParsedVerifierDescription) (i : Fin (files.last + 1)) : ParsedVerifierDescription := Picked.single (files.rooms.setup i) (Formats.gives_at files i) ⟨files.formedOnce i, (files.formed i).2.1⟩

/-- The strings of a framing for one component. -/
abbrev framingAt (x : DomainSeparators) (i : ℕ) : DomainSeparators := { x with batchLabel _ := x.batchLabel i, indexLabel _ := x.indexLabel i, specDigest _ := x.specDigest i }

/-- One component with these strings, if its indices are apart. -/
def pickedAt (files : ParsedVerifierDescription) (i texts statement) (read : ∃ pin tokens, (files.rooms.setup i).Read pin texts statement tokens) (x : DomainSeparators) : PickedVerifierDescription :=
  let y := if ((oneComponent files i).iopWith (framingAt x i)).IndicesApart then x else
    let T := (files.contents i).schedules; ⟨T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, fun _ => T.describe, fun _ => T.indexFrame, fun _ => T.states, none⟩
  ⟨oneComponent files i, rfl, texts, statement, read, y.label, y.label', y.proofLabel, y.proofLabel', y.batchLabel i, y.indexLabel i, y.specDigest i, y.commitIndexLabels, by
    unfold y; split; · assumption
    exact (Picked.apart_in (oneComponent files i) rfl ⟨_, texts, statement, read, _, _, _, _, _, (files.contents i).schedules.states, _, none⟩ rfl).2 (files.formedOnce i).2.2⟩

theorem pickedAt_eq {files : ParsedVerifierDescription} {i texts statement read x} (apart : ((oneComponent files i).iopWith (framingAt x i)).IndicesApart) :
    pickedAt files i texts statement read x = ⟨oneComponent files i, rfl, texts, statement, read, x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel i, x.indexLabel i, x.specDigest i, x.commitIndexLabels, apart⟩ := by
  simp only [pickedAt, if_pos apart]

theorem toSrc_onto {α : Type} (a : VerifiableInference.DeterministicOracleAlgorithm α) : ∃ b : DeterministicAlgorithm α, b.toSrc = a := by
  induction a with
  | done x => exact ⟨.done x, rfl⟩
  | query i n ih => choose b e using ih; exact ⟨.query i b, congrArg (VerifiableInference.DeterministicOracleAlgorithm.query i) (funext e)⟩

def framingOfSeal (files : ParsedVerifierDescription) (b : files.rooms.Seal) : DomainSeparators :=
  ⟨b.frame, b.safeguardFrame, b.oneTime, b.safeguardOneTime, fun i => b.batch (.ofNat _ i), fun i => b.indexFrame (.ofNat _ i), fun i => b.states (.ofNat _ i), b.onceFrames⟩

theorem sealed_passes (files : ParsedVerifierDescription) (read : files.rooms.Read) (h i) : let x := framingOfSeal files (read.onceSealing.evaluate h)
    let F := pickedAt files i (read.texts i) (read.statement i) (read.read i) x
    F.labelling = framingAt x i ∧ F.validateDigests.evaluate h = true := by
  intro _ _
  have tied := KL.Final.Rooms.Once.Proof.sealing_tied read h i
  suffices ∀ b, read.onceSealing.evaluate h = b → let F := pickedAt files i (read.texts i) (read.statement i) (read.read i) (framingOfSeal files b)
    F.labelling = framingAt (framingOfSeal files b) i ∧ F.validateDigests.evaluate h = true from this _ rfl
  intro b e
  rw [e] at tied
  let x : KL.Final.Picked := ⟨files.rooms.setup i, _, _, read.read i, b.frame, b.safeguardFrame, b.oneTime, b.safeguardOneTime, b.batch i, b.states i, b.indexFrame i, b.onceFrames⟩
  have own : framingAt (framingOfSeal files b) i = ⟨x.frame, x.safeguardFrame, x.oneTime, x.safeguardOneTime, fun _ => x.batch, fun _ => x.indexFrame, fun _ => x.states, x.onceFrames⟩ := by
    simp only [framingOfSeal, framingAt, Fin.ofNat_val_eq_self]; rfl
  have apart : ((oneComponent files i).iopWith (framingAt (framingOfSeal files b) i)).IndicesApart := by
    rw [own]
    exact (Picked.apart_in (oneComponent files i) rfl x rfl).2 (byKernel% (tied.2 (files.formedOnce i) (byKernel% (Picked.keyed_in files i x rfl).1)).2.2)
  intro F
  have picked : Picked.picked F = x := by
    simp only [F, pickedAt_eq apart, Picked.picked, framingOfSeal, Fin.ofNat_val_eq_self]; rfl
  refine ⟨by simp only [F, pickedAt_eq apart], (Picked.validateDigests_eq ..).trans ?_⟩
  rw [picked]
  exact byKernel% tied.1

attribute [local irreducible] pickedAt in
theorem member_passes (files : ParsedVerifierDescription) (raw) : files.VariantsReadAlike raw → ∃ A : DeterministicAlgorithm DomainSeparators,
    A.toRandomized.QueryBound (138 + 65 * (files.last + 1)) ∧ LabellingPasses files (A.evaluate ·) ∧
    ∀ h, (A.evaluate h).label = (KL.Final.modelFraming (files.contents 0).schedules (files.contents 0).layout ((raw 0).statement.map (partTitle (files.contents 0) false))).evaluate h := by
  intro k
  unfold ParsedVerifierDescription.VariantsReadAlike at k
  rewrite [Proofs.Surface.writtenHash_eq, Proofs.Surface.fingerprint_eq, Proofs.Surface.digests_eq] at k
  obtain ⟨read, ⟨-, stated⟩, -⟩ := files.rooms.keptRoomsAreRead (pin := fun i => (raw i).pin) (texts := fun i => (raw i).texts) (statement := fun i => (raw i).statement)
    (tokens := fun i => (raw i).tokens) (fun i => (k i).1.1) fun i => ⟨fun part lt => ((k i).2.1 part lt).symm, by
      rw [funext fun j => Picked.part_eq (F := files.rooms.setup j) (k j).1.1, funext fun j => Picked.modelPart_eq (F := files.rooms.setup j) (k j).1.1]
      exact ⟨(k i).2.2 true, (k i).2.2 false⟩⟩
  let framing := framingOfSeal files
  obtain ⟨A, e⟩ := toSrc_onto read.onceSealing
  have result h : (A >>= fun b => pure (framing b)).evaluate h = framing (read.onceSealing.evaluate h) := by
    rw [DeterministicAlgorithm.evaluate_bind, ← e, DeterministicAlgorithm.evaluate_toSrc]; rfl
  refine ⟨A >>= fun b => pure (framing b), ?_,
    fun i => ⟨pickedAt files i (read.texts i) (read.statement i) (read.read i), fun _ => by unfold pickedAt; rfl, fun h => ?_⟩,
    fun h => by rw [result]; exact (sealing_frame read h).trans (by rw [stated, ← Picked.modelPart_eq (k 0).1.1]; rfl)⟩
  · have : (A >>= fun b => pure (framing b)).toRandomized = A.toRandomized >>= fun b => pure (framing b) := by
      clear e result
      induction A with
      | done => rfl
      | query i n ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
    rw [this]
    refine Keys.bound_before ?_ fun _ => Keys.bound_pure _ _
    rw [← RandomizedAlgorithm.queryBound_toSrc, DeterministicAlgorithm.toSrc_toRandomized, e]
    exact sealing_count read
  dsimp only
  rw [result]
  exact sealed_passes files read h i

/-- The same with the component taken from a verifier description. -/
def framedSet (files : ParsedVerifierDescription) (i) (F : PickedVerifierDescription) (e : F.verifierDescription.rooms.setup 0 = files.rooms.setup i) : PickedVerifierDescription :=
  { F with
    verifierDescription := oneComponent files i, single := rfl, read := show ∃ pin tokens, (files.rooms.setup i).Read pin F.texts F.statement tokens from e ▸ F.read
    apart := (Picked.apart_in (oneComponent files i) rfl (Picked.picked F) e).2 (Picked.brought F).2.1.2.2 }

theorem framedSet_picked (files i F e) : Picked.picked (framedSet files i F e) = Picked.picked F := by
  simp only [Picked.picked, e]; rfl

theorem framedSet_test (files i F e h) : (framedSet files i F e).validateDigests.evaluate h = F.validateDigests.evaluate h := by
  rw [Picked.validateDigests_eq, framedSet_picked, Picked.validateDigests_eq F]

section
open KL KL.Final KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
theorem one_guard {kinds} {rooms : Rooms kinds} {i j} {one other : KL.Final.Picked} (x : one.setup = rooms.setup i) (y : other.setup = rooms.setup j)
    {C Q s t} (a : s ∈ one.safeguard C Q) (b : t ∈ other.safeguard C Q) : s.1 = t.1 := by
  have first i : reading (rooms.files i).schedules (rooms.files i).layout false = reading (rooms.files 0).schedules (rooms.files 0).layout false :=
    (rooms.alike i).reading
  have same : reading one.setup.schedules one.setup.layout false = reading other.setup.schedules other.setup.layout false := by
    rw [x, y]; exact (first i).trans (first j).symm
  obtain ⟨p, a⟩ := Option.ite_none_right_eq_some.1 a; obtain ⟨q, b⟩ := Option.ite_none_right_eq_some.1 b
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → FlashProve.Compiler.ProofFiles := fun _ => CodeToy.Argument.noFiles
  have n := p.one q
  have m : reading one.files.schedules one.files.layout false = reading other.files.schedules other.files.layout false := same
  exact Option.mem_unique (Cards.Thin.fixed_read U f (Bool.rec m n.2.1) n.1 _ _ ▸ (Final.Proof.extracted _ U _ _).2 s a) ((Final.Proof.extracted _ U _ _).2 t b)
end

/-- The safeguard that some picked files with one of the sets give. -/
def guardOf (files : ParsedVerifierDescription) (C : Commitment) (Q : Trace) : Option files.iop.Safeguard :=
  if found : ∃ g : files.iop.Safeguard, ∃ x : KL.Final.Picked, ∃ j, x.setup = files.rooms.setup j ∧ ∃ s ∈ x.safeguard C Q, s.1 = arrayOf g.1
  then some found.choose else none

theorem guardOf_eq {files : ParsedVerifierDescription} {x : KL.Final.Picked} {j} (e : x.setup = files.rooms.setup j) {C Q s} (m : s ∈ x.safeguard C Q) :
    ∃ g ∈ guardOf files C Q, s.1 = arrayOf g.1 := by
  have found : ∃ g : files.iop.Safeguard, ∃ x : KL.Final.Picked, ∃ j, x.setup = files.rooms.setup j ∧ ∃ s ∈ x.safeguard C Q, s.1 = arrayOf g.1 := by
    suffices ∃ t : files.rooms.Safeguard, s.1 = t.1 by
      obtain ⟨t, same⟩ := this
      obtain ⟨g, rfl⟩ := files.safeguardEquiv.surjective t
      exact ⟨g, x, j, e, s, m, same⟩
    obtain ⟨_, _⟩ := x; cases e
    have k := (files.rooms.alike j).secrets (files.rooms.settings j) false false
    exact ⟨⟨s.1, (congrArg (KL.clip · _) k.1.2).symm.trans s.2.1, (congrFun k.2.2 _).mp s.2.2⟩, rfl⟩
  obtain ⟨y, j', e', t, m', same⟩ := found.choose_spec
  exact ⟨_, dif_pos found, (one_guard e e' m m').trans same⟩

end Proofs.Framing
