-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PickedRootedMet
import Proofs.Core.Labels
import Proofs.Extra.EqualBridge

/-! Labels for equality that pass: the stored ones with BLAKE2b, and others at each hash function. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Core KL KL.Final KL.Bridge KL.Picked.Root.Proof
open FlashProve.Compiler (evaluate_bind evaluate_pure evaluate_mapM few_hash Any)
variable {d e V E} (k : Reads d e V E)

def twin (V : ParsedVerifierDescription) (E : SameWeightsVerifierDescription V) : Klv.Papers :=
  { E.contents.on (V.contents 0).schedules false with indexFrame := E.contents.papers.indexFrame }

def front (R : Bond.Root) : Bytes := if R.alone then "root: rows alone".toUTF8.toList else [0]

theorem front_alone (R : Bond.Root) (x) : "root: rows alone".toUTF8.toList <+: front R ++ x ↔ R.alone := by
  have text : "root: rows alone".toUTF8.toList.head? = some 114 := by decide +kernel
  unfold front; split <;> rename_i a
  · exact iff_of_true (List.prefix_append ..) a
  · exact iff_of_false (fun ⟨_, k⟩ => by have := congrArg List.head? k; rw [List.head?_append, text] at this; cases this) a

def Reads.plan (x : DomainSeparators) : Final.Picked := k.chose.picked x 0

/-- Labels for equality beside labels that pass. -/
def Reads.step (x : DomainSeparators) : VerifiableInference.DeterministicOracleAlgorithm (DomainSeparators × Bytes × Bytes × Bytes) := do
  let layout ← FlashProve.Compiler.hash (E.contents.bytes (V.contents 0).schedules (V.contents 0).layout)
  let one ← firstUnder e.raw.texts (twin V E) 1 128
  let batch ← firstUnder e.raw.texts (twin V E) 2 64
  let S := (k.plan x).files.schedules
  let frame ← keying S none
  let own ← firstUnder (d.raw 0).texts { S with indexFrame := frame.2 } 2 64
  pure ({ x with batchLabel _ := own, indexLabel _ := frame.2 }, front E.contents ++ hex layout, one, batch)

theorem Reads.step_passes (x h) (yes : (Final.Once.tie (k.plan x)).evaluate h = true) : let y := (k.step x).evaluate h
    (checkSameWeightsSeparators d y.1 e y.2).evaluate h = true ∧ (x.label, x.proofLabel, x.commitIndexLabels) = (y.1.label, y.1.proofLabel, y.1.commitIndexLabels) := by
  generalize w : (k.step x).evaluate h = y
  simp only [Reads.step, evaluate_bind, evaluate_pure] at w
  subst w
  dsimp only
  rw [k.labels]
  refine ⟨⟨front_alone .., ?_⟩, rfl⟩
  simp only [Final.Once.tie, Tie.onceTie, evaluate_bind, evaluate_pure, Bool.and_eq_true] at yes
  simp only [Bonded.tieOnce, Bonded.tie, evaluate_bind, evaluate_pure, evaluate_mapM, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq]
  have a := under e.raw.texts (twin V E) 1 128 h; have b := under e.raw.texts (twin V E) 2 64 h
  exact ⟨⟨cast (by computes) (plainAt yes.1), ⟨⟨a.2, b.2⟩, .trans a.1 (by computes), .trans b.1 (by computes), (last ..).1.trans (by computes), trivial⟩, nofun⟩, yes.2.1⟩

theorem Reads.step_few (x) : (k.step x).asExperimentStep.QueryBound 200 := by
  let b := k.record x (E.contents.papers.guard.frame, [], []) decide_eq_true_iff.symm
  have reels : (tapesAt (twin V E) 1).eraseDups.length ≤ 25 ∧ (tapesAt (twin V E) 2).eraseDups.length ≤ 25 := cast (by computes) (Final.Proof.reels b)
  have each frame : (tapesAt { (k.plan x).files.schedules with indexFrame := frame } 2).eraseDups.length ≤ 25 := cast (by computes) ((Final.Proof.taken (k.plan x)).2.1 2 (by decide))
  open FlashProve.Compiler in
  exact FewAlg.queryBound (Q := Any) (Counted.step (few_hash _) (fun _ _ => Counted.step (Final.Proof.firstUnder_few reels.1 _) (fun _ _ => Counted.step (Final.Proof.firstUnder_few reels.2 _) (fun _ _ =>
    Counted.step (Final.Proof.keying_few ..) (fun _ _ => Counted.step (Final.Proof.firstUnder_few (each _) _) (fun _ _ => Counted.done trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))

theorem labels_exist (pp : Params) : ∃ A : DeterministicAlgorithm (DomainSeparators × DomainSeparators × Bytes × Bytes × Bytes),
    A.toRandomized.QueryBound (2 ^ 13) ∧ ∀ hash, let y := A.evaluate hash
      ({ pp.toSeparatedParameters with separators := y.1 } : SeparatedParameters _ flashProveTranslator).separatorsPass.evaluate hash = true ∧
      (checkSameWeightsSeparators pp.description y.2.1 pp.sameWeights y.2.2).evaluate hash = true ∧
      (y.1.label, y.1.proofLabel, y.1.commitIndexLabels) = (y.2.1.label, y.2.1.proofLabel, y.2.1.commitIndexLabels) := by
  obtain ⟨V, E, k, s, -⟩ := reads pp
  obtain ⟨A, few, all⟩ := Honest.labels_can_pass pp.toSeparatedParameters
  choose B same using fun x => Framing.toSrc_onto (k.step x)
  refine ⟨A >>= fun x => B x >>= fun y => pure (x, y), ?_, fun h => ?_⟩
  · have bind {α β : Type} (f : α → DeterministicAlgorithm β) (a : DeterministicAlgorithm α) : (a >>= f).toRandomized = a.toRandomized >>= fun x => (f x).toRandomized := by
      induction a with
      | done => rfl
      | query i n ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
    rw [bind]
    refine Keys.bound_mono (Keys.bound_bind (n := 200) few fun x => ?_) (by norm_num)
    rw [bind]
    refine Keys.bound_before ?_ fun _ => Keys.bound_pure _ _
    rw [← RandomizedAlgorithm.queryBound_toSrc, DeterministicAlgorithm.toSrc_toRandomized, same]
    exact k.step_few x
  simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  rw [← DeterministicAlgorithm.evaluate_toSrc _ (B _), same]
  refine ⟨all h, k.step_passes _ h ?_⟩
  have := all h
  unfold SeparatedParameters.separatorsPass at this
  rw [Honest.evaluate_allM, List.all_eq_true] at this
  exact (k.chose.passes (i := 0) (this 0 (List.mem_range.2 (s.variants ▸ Nat.succ_pos _)))).2

abbrev ownThree (R : Bond.Root) : Bytes × Bytes × Bytes := (R.papers.guard.frame, R.papers.guard.bound, R.papers.describe)

include k in
theorem Reads.own_labels : publishedSeparators d = Honest.ownLabels V := by
  have c := k.chose
  obtain ⟨version, last, raw⟩ := d
  obtain rfl : V.last = last := c.is.1
  exact Honest.stored_eq (Is.read c.is)

include k in
theorem Reads.stored_pass : (checkSameWeightsSeparators d (Honest.ownLabels V) e (ownThree E.contents)).evaluate blake2bHash = true := by
  rw [k.labels, Proofs.Hash.blake2bHash_eq]
  refine ⟨decide_eq_true_iff.symm, ?_⟩
  let b := k.record (Honest.ownLabels V) (ownThree E.contents) decide_eq_true_iff.symm
  let setup := V.rooms.setup 0
  have files : b.plan.files = setup.toPublicFiles := by computes
  have w : b.schedules = twin V E := by unfold Bonded.schedules Bonded.half; rw [files]; rfl
  obtain ⟨plan, same, u, ⟨v, z⟩, tie⟩ := Final.anyFiles_atTheProgram setup k.read.1
  rw [Final.Picked.tie, Final.Picked.part, Final.Picked.modelPart, same, u, v, z] at tie
  have t := Bool.and_eq_true_iff.1 k.taken.choose_spec.2.2.2; have l := (of_decide_eq_true t.2).1; have one := Bool.and_eq_true_iff.1 t.1
  have once : (Tie.onceTest b.own).evaluate FlashProve.blake2b = true :=
    (show b.own = setup.schedules.model from congrArg (Tie.halfAt ·.schedules false) files) ▸ Tie.once_blake (tied_once k.read.1.named false)
  show b.tieOnce.evaluate FlashProve.blake2b = true
  simp only [Bonded.tieOnce, Bonded.tie, w, once, evaluate_bind, evaluate_pure, evaluate_mapM, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, Tie.hex_blake]
  exact ⟨⟨by rw [Final.Picked.tie, files]; exact tie, ⟨cast (by computes) l, cast (by computes) (Tie.first_blake one.1), cast (by computes) (Tie.first_blake one.2),
    cast (by computes) (of_decide_eq_true (of_decide_eq_true (MasterSound.fits E)).1).1, trivial⟩, nofun⟩, trivial⟩

end Proofs.Extra.Equal
