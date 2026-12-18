-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Bridge
import Proofs.Framing.Passes

/-! Labels pass if the implementation's tie holds for each length variant. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Core.Honest
open Statements Proofs.Front Proofs.Framing Proofs.Picked

theorem checked (pp : SeparatedParameters flashProveChecker flashProveTranslator) : readAlike pp.description := let ⟨_, _, k, _⟩ := check_gives pp.passes; k.2.2.1

theorem chosen_of (pp : SeparatedParameters flashProveChecker flashProveTranslator) : ∃ V, Chosen pp.description V ∧ pp.shapes.variants = V.last + 1 := (reads pp).imp fun _ => .imp_right (·.variants)

variable {V : ParsedVerifierDescription} {version data'} {raw : Fin (V.last + 1) → RawVerifierDescription}

/-- A length variant with labels, in the implementation's terms. -/
def pickedOf (read : ∀ i, (raw i).ReadAs (V.variant i)) (x : DomainSeparators) (i : Fin (V.last + 1)) : KL.Final.Picked :=
  ⟨V.rooms.setup i, (raw i).texts, (raw i).statement, ⟨_, _, (read i).1⟩, x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel i, x.specDigest i, x.indexLabel i, x.commitIndexLabels⟩

def Apart (y : KL.Final.Picked) : Prop :=
  ((∀ g, y.files.kernel.hasIndex g) → y.files.onceFrame false ≠ y.files.onceFrame true) ∧ ∀ g, y.files.kernel.hasIndex g → y.files.onceFrame g ≠ y.files.indexFrame

variable (read : ∀ i, (raw i).ReadAs (V.variant i)) (x : DomainSeparators)

theorem hashes_toSrc (i : Fin (V.last + 1)) : (checkHashes (V.contents i) (raw i).texts (framingAt x i) ((raw i).statement.map (partTitle (V.contents i) false))
    ((raw i).statement.map (partTitle (V.contents i) true)) (raw i).statement).toSrc = KL.Final.Once.tie (pickedOf read x i) := by
  have a : (raw i).statement.map (partTitle (V.contents i) true) = (pickedOf read x i).part := (part_eq (read i).1).symm
  have b : (raw i).statement.map (partTitle (V.contents i) false) = (pickedOf read x i).modelPart := (modelPart_eq (read i).1).symm
  rw [a, b]
  obtain ⟨_, _, _, _, _, _, _, _ | _⟩ := x <;> exact run_toSrc _

theorem frames_at (i) : let y := pickedOf read x i
    ((V.iopWith x).weights.index.map (·.label) = if y.files.kernel.hasIndex false then some (y.files.onceFrame false) else none) ∧
    ((V.iopWith x).safeguard.index.map (·.label) = if y.files.kernel.hasIndex true then some (y.files.onceFrame true) else none) :=
  have k := sides_in V i (pickedOf read x i) rfl
  ⟨by have := k.1.frame; rwa [Iop.reformed_encoding] at this, by have := k.2.frame; rwa [Iop.reformed_encoding] at this⟩

theorem apart_of (each : ∀ i, Apart (pickedOf read x i)) : (V.iopWith x).IndicesApart := by
  have of {o : Option PublicIndex} {c : Bool} {f} (e : o.map (·.label) = if c then some f else none) {I} (m : I ∈ o) : c ∧ I.label = f := by
    cases m; cases c; exacts [(nomatch e), ⟨rfl, Option.some.inj e⟩]
  refine ⟨fun I m J n => ?_, fun J m => ?_⟩
  · have a := of (frames_at read x 0).1 m
    have b := of (frames_at read x 0).2 n
    rw [a.2, b.2]
    exact (each 0).1 (Bool.rec a.1 b.1)
  · obtain ⟨j, lt, e⟩ := List.mem_mapIdx.1 m
    obtain ⟨i, rfl, -⟩ := index_frame V (List.getElem?_eq_getElem lt)
    have label : J.label = (pickedOf read x i).files.indexFrame := (congrArg (·.label) e).symm
    rw [label]
    exact ⟨fun I m => have a := of (frames_at read x i).1 m; a.2 ▸ (each i).2 _ a.1, fun I m => have a := of (frames_at read x i).2 m; a.2 ▸ (each i).2 _ a.1⟩

theorem evaluate_allM {α} {f : α → DeterministicAlgorithm Bool} {h} : ∀ {l : List α}, (l.allM f).evaluate h = l.all fun a => (f a).evaluate h
  | [] => rfl
  | a :: l => by
    rw [List.allM, DeterministicAlgorithm.evaluate_bind, List.all_cons]
    cases (f a).evaluate h; exacts [rfl, evaluate_allM]

theorem checkLabels_eq (c : Chosen ⟨version, V.last, raw, data'⟩ V) (i : Fin (V.last + 1)) (h) : (checkSeparators ⟨version, V.last, raw, data'⟩ x i).evaluate h = true ↔
    (V.iopWith x).IndicesApart ∧ (KL.Final.Once.tie (pickedOf read x i)).evaluate h = true := by
  unfold checkSeparators; rw [KL.Final.shut_cond]
  rw [show Statements.chosen _ = some V from c]
  dsimp only
  simp only [Fin.ofNat_val_eq_self, Nat.le_of_lt_succ i.2, true_and]
  split
  · next a => rw [and_iff_right a, ← hashes_toSrc, DeterministicAlgorithm.evaluate_toSrc]
  · next a => exact iff_of_false nofun fun k => a k.1

theorem pass_of (c : Chosen ⟨version, V.last, raw, data'⟩ V) {h} (each : ∀ i, Apart (pickedOf read x i) ∧ (KL.Final.Once.tie (pickedOf read x i)).evaluate h = true) :
    ((List.range (V.last + 1)).allM (checkSeparators ⟨version, V.last, raw, data'⟩ x)).evaluate h = true := by
  rw [evaluate_allM, List.all_eq_true]
  exact fun i m => (checkLabels_eq read x c ⟨i, List.mem_range.1 m⟩ h).2 ⟨apart_of read x fun i => (each i).1, (each _).2⟩

open KL.Bridge in
def roomsRead (alike : readAlike ⟨version, V.last, raw, data'⟩) : V.rooms.Read where
  texts i := (raw i).texts
  statement i := (raw i).statement
  read i := ⟨_, _, (read i).1⟩
  same i := by
    unfold readAlike at alike
    rw [parsed_of (files := ⟨version, V.last, raw, data'⟩) read, Option.all_some] at alike
    have k := of_decide_eq_true (List.all_eq_true.1 alike i (List.mem_finRange i))
    simp only [List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true] at k
    have h := V.rooms.alike i; obtain ⟨u, v, z⟩ := h.programs
    refine ⟨fun part lt => ?_, ⟨(part_eq (read i).1).trans (k.2.2.trans (part_eq (read 0).1).symm), (modelPart_eq (read i).1).trans (k.2.1.trans (modelPart_eq (read 0).1).symm)⟩,
      funext fun | false => h.reading | true => ?_⟩
    · rcases part with _ | _ | _; exacts [k.1.1, k.1.2, by omega]
    simp only [reading, Setup.reading, if_true, u, v, show (V.rooms.files i).schedules.index.spare = (V.rooms.files 0).schedules.index.spare from congrArg (·.spare) z, h.layout, h.function.2]

theorem sealed_ties (alike : readAlike ⟨version, V.last, raw, data'⟩) (h i) : let y := pickedOf read (framingOfSeal V ((roomsRead read alike).onceSealing.evaluate h)) i
    Apart y ∧ (KL.Final.Once.tie y).evaluate h = true := by
  have tied := KL.Final.Rooms.Once.Proof.sealing_tied (roomsRead read alike) h i
  generalize (roomsRead read alike).onceSealing.evaluate h = b at tied
  let x : KL.Final.Picked := ⟨V.rooms.setup i, (raw i).texts, (raw i).statement, ⟨_, _, (read i).1⟩, b.frame, b.safeguardFrame, b.oneTime, b.safeguardOneTime, b.batch i, b.states i, b.indexFrame i, b.onceFrames⟩
  have e : pickedOf read (framingOfSeal V b) i = x := by simp only [pickedOf, framingOfSeal, Fin.ofNat_val_eq_self]; rfl
  rw [e]
  exact ⟨byKernel% (tied.2 (V.formedOnce i) (byKernel% (keyed_in V i x rfl).1)).2.2, byKernel% tied.1⟩

/-- Labels that pass, with the label for the weights. -/
theorem labels_made (pp : SeparatedParameters flashProveChecker flashProveTranslator) : ∃ A : DeterministicAlgorithm DomainSeparators,
    A.toRandomized.QueryBound (2 ^ 12) ∧ (∀ hash, ({ pp with separators := A.evaluate hash } : SeparatedParameters _ flashProveTranslator).separatorsPass.evaluate hash = true) ∧ ∃ F ∈ pp.description.parsed, ∀ h,
      (A.evaluate h).label = (KL.Final.modelFraming (F 0).schedules (F 0).layout ((pp.description.raw 0).statement.map (partTitle (F 0).toFiles false))).evaluate h := by
  obtain ⟨V, c, n⟩ := chosen_of pp
  have alike := checked pp
  obtain ⟨⟨spec, par, ⟨version, last, raw, data'⟩, passes⟩, labels⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := Is.read c.is
  obtain ⟨A, e⟩ := toSrc_onto (roomsRead read alike).onceSealing
  have result h : (A >>= fun b => pure (framingOfSeal V b)).evaluate h = framingOfSeal V ((roomsRead read alike).onceSealing.evaluate h) := by
    rw [DeterministicAlgorithm.evaluate_bind, ← e, DeterministicAlgorithm.evaluate_toSrc]; rfl
  refine ⟨A >>= fun b => pure (framingOfSeal V b), ?_, fun h => ?_, _, parsed_of (files := ⟨version, V.last, raw, data'⟩) read, fun h => ?_⟩
  · have : (A >>= fun b => pure (framingOfSeal V b)).toRandomized = A.toRandomized >>= fun b => pure (framingOfSeal V b) := by
      clear e result
      induction A with
      | done => rfl
      | query i n ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
    rw [this]
    refine Keys.bound_before (Keys.bound_mono (m := 138 + 65 * (V.last + 1)) ?_ (by have := V.few; omega)) fun _ => Keys.bound_pure _ _
    rw [← RandomizedAlgorithm.queryBound_toSrc, DeterministicAlgorithm.toSrc_toRandomized, e]
    exact sealing_count (roomsRead read alike)
  · unfold SeparatedParameters.separatorsPass
    dsimp only at n ⊢
    rw [n, result]
    exact pass_of read _ c (sealed_ties read alike h)
  · rw [result]; exact (sealing_frame _ h).trans (by rw [← modelPart_eq (read 0).1]; rfl)

theorem labels_can_pass (pp : SeparatedParameters flashProveChecker flashProveTranslator) : ∃ A : DeterministicAlgorithm DomainSeparators,
    A.toRandomized.QueryBound (2 ^ 12) ∧ ∀ hash, ({ pp with separators := A.evaluate hash } : SeparatedParameters _ flashProveTranslator).separatorsPass.evaluate hash = true :=
  (labels_made pp).imp fun _ k => ⟨k.1, k.2.1⟩

/-- The labels that the description holds. -/
def ownLabels (V : ParsedVerifierDescription) : DomainSeparators := let T (i : ℕ) := (V.contents (.ofNat _ i)).schedules; let U := (V.contents 0).schedules
  ⟨U.model.frame, U.guard.frame, U.model.bound, U.guard.bound, fun i => (T i).describe, fun i => (T i).indexFrame, fun i => (T i).states, none⟩

theorem stored_eq [KL.Final.Intake] (read : ∀ i, (raw i).ReadAs (V.variant i)) : publishedSeparators ⟨version, V.last, raw, data'⟩ = ownLabels V := by
  unfold publishedSeparators
  rw [parsed_of (files := ⟨version, V.last, raw, data'⟩) read]
  rfl

theorem own_iop (V : ParsedVerifierDescription) : V.iopWith (ownLabels V) = V.iop := by
  refine withFrames_self _ rfl rfl rfl rfl (fun p => ?_) fun i I m => ?_
  · simp only [ownLabels, Fin.ofNat_val_eq_self]; rfl
  obtain ⟨j, rfl, e⟩ := index_frame V m
  simp only [ownLabels, Fin.ofNat_val_eq_self, e]

theorem own_ties (i) : let y := pickedOf read (ownLabels V) i
    Apart y ∧ (KL.Final.Once.tie y).evaluate FlashProve.blake2b = true := by
  let T := (V.contents i).schedules
  have e : pickedOf read (ownLabels V) i = ⟨V.rooms.setup i, (raw i).texts, (raw i).statement, ⟨_, _, (read i).1⟩, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩ := by
    simp only [pickedOf, ownLabels, Fin.ofNat_val_eq_self, T, (V.alike i).programs.1, (V.alike i).programs.2.1]
  rw [e]
  have r : (V.rooms.setup i).Read _ _ _ _ := (read i).1
  have k := KL.Final.Proof.naming r
  exact ⟨(V.formedOnce i).2.2, KL.Bridge.Tie.onceTie_blake (KL.Bridge.Tie.tie_blake (KL.Final.Proof.first r) (KL.Final.Proof.tie _) r.named k.1.1 k.1.2 k.2 (KL.Final.Proof.weighing r) KL.Bridge.Tie.index_blake)
    r.named⟩

end Proofs.Core.Honest
