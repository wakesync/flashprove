-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Formats.FormatTheorems
import Proofs.Long.Verdicts
import Proofs.Picked.Frames
import Proofs.Picked.Later
import Proofs.Picked.Sizes
import Proofs.Picked.Source
import Proofs.Surface.Lengths

open scoped Proofs.Conditions

/-! The page's picked files are the implementation's: the same test, verifier, bit check, commitments and claims. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs.Picked
open Statements Proofs.Iop
open FlashProve.Compiler (endRule)

variable (F : PickedVerifierDescription) (h : Hash)

def picked : KL.Final.Picked :=
  ⟨F.verifierDescription.rooms.setup 0, F.texts, F.statement, F.read, F.label, F.label', F.proofLabel, F.proofLabel', F.description, F.specDigest, F.indexLabel, F.commitIndexLabels⟩

theorem run_toSrc (a) : (checkHashes.run a).toSrc = a := by
  induction a with
  | done => rfl
  | query i n ih => exact congrArg (VerifiableInference.DeterministicOracleAlgorithm.query i) (funext ih)

theorem part_picked : F.statement.map (partTitle (F.verifierDescription.contents 0) true) = (picked F).part ∧ F.statement.map (partTitle (F.verifierDescription.contents 0) false) = (picked F).modelPart :=
  let ⟨_, _, r⟩ := F.read; ⟨(part_eq r).symm, (modelPart_eq r).symm⟩

theorem validateDigests_toSrc : F.validateDigests.toSrc = KL.Final.Once.tie (picked F) := by
  rw [PickedVerifierDescription.validateDigests, (part_picked F).1, (part_picked F).2]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _ | _, _⟩ := F <;> exact run_toSrc _

theorem validateDigests_eq : F.validateDigests.evaluate h = (KL.Final.Once.tie (picked F)).evaluate h := by
  rw [← validateDigests_toSrc, DeterministicAlgorithm.evaluate_toSrc]

def weightsOf (v : (picked F).files.Weights) : F.iop.Weights := F.verifierDescription.weightsOf ((weightsIn (picked F)).symm v)

theorem arrayOf_weightsOf (v) : arrayOf (weightsOf F v).1 = v.1 := F.verifierDescription.arrayOf_weightsOf _

def looseOf (w : F.iop.Weights) : (loose (picked F)).Weights := ⟨arrayOf w.1, (F.verifierDescription.arraysEquiv w).2.1, trivial⟩

def safeguardEquiv : F.iop.Safeguard ≃ (picked F).files.Safeguard := F.verifierDescription.safeguardEquiv.trans (safeguardIn (picked F))

def onlySet : (F.verifierDescription.parameters 0).BatchLayout ≃ F.iop.BatchLayout :=
  .ofBijective (fun q => ⟨0, q⟩) ⟨sigma_mk_injective (β := fun i => (F.verifierDescription.parameters i).BatchLayout), fun ⟨i, q⟩ => by
    obtain rfl := F.verifierDescription.room_eq_zero i F.single; exact ⟨q, rfl⟩⟩

def placementEquiv : F.iop.BatchLayout ≃ (picked F).files.Places :=
  (onlySet F).symm.trans ((F.verifierDescription.placeEquiv 0).trans (placesIn (picked F)))

theorem placementEquiv_only (q) : placementEquiv F (onlySet F q) = placesIn (picked F) (F.verifierDescription.placeEquiv 0 q) :=
  congrArg (fun q => placesIn (picked F) (F.verifierDescription.placeEquiv 0 q)) ((onlySet F).symm_apply_apply q)

theorem rest_eq (V : ParsedVerifierDescription) (i q) : ((V.parameters i).describe q).2 =
    ((V.rooms.setup i).kernel.describe (V.placeEquiv i q)).drop (V.rooms.setup i).schedules.describe.length := by
  rw [← V.describe_eq i q]; exact (List.drop_left' rfl).symm

section
variable (V : ParsedVerifierDescription) (i) (x : KL.Final.Picked) (e : x.setup = V.rooms.setup i)
include e

theorem weights_in : reformed (V.parameters 0).weights x.frame x.oneTime (x.onceFrames.map (·.1)) =
    Before.formatOf x.files.kernel.model 0 V.IsWeights (fun _ => x.files.kernel.onceData) (x.files.onceFrame false) := by
  rw [← V.weights_shared i, V.weights_eq i, reformed_eq, ← e]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _ | _⟩ := x <;> unfolds

theorem safeguard_in : reformed (V.parameters 0).safeguard x.safeguardFrame x.safeguardOneTime (x.onceFrames.map (·.2)) =
    Before.formatOf x.files.kernel.safe x.files.kernel.index.spare V.IsSafeguard (x.files.kernel.feed · x.files.kernel.guardData) (x.files.onceFrame true) := by
  rw [← V.safeguard_shared i, V.safeguard_eq i, reformed_eq, ← e]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _ | _⟩ := x <;> unfolds

theorem sides_in : Side (reformed (V.parameters 0).weights x.frame x.oneTime (x.onceFrames.map (·.1))) x.files.kernel x.files.onceFrame false x.files.protocols.model x.files.protocols.modelLink ∧
    Side (reformed (V.parameters 0).safeguard x.safeguardFrame x.safeguardOneTime (x.onceFrames.map (·.2))) x.files.kernel x.files.onceFrame true x.files.safeguardPart x.files.protocols.safeguardLink :=
  have yes := (KL.Final.Proof.renamed x).1.1.passes
  have formed := formed_in x (by rw [e]; exact (V.formedOnce i).2.1)
  ⟨side_model yes rfl formed (weights_in V i x e), side_safe yes rfl formed (safeguard_in V i x e)⟩

theorem keyed_in : x.files.Formed ∧ x.files.Unlisted := KL.Final.Keyed.Proof.renamedForm x (by rw [e]; exact ⟨(V.formed i).1, (V.formed i).2.1⟩)
end

theorem indices_at (V : ParsedVerifierDescription) (p : V.iop.BatchLayout) (x : KL.Final.Picked) (e : x.setup = V.rooms.setup p.1) {D I} (index : I p.1.1 = x.indexFrame) :
    let P := V.iop.withSeparators x.frame x.safeguardFrame x.oneTime x.safeguardOneTime D I x.onceFrames; let S := x.files.kernel
    P.index p = some (kernelIndex (V.rooms.setup p.1).kernel (V.placeEquiv p.1 p.2) x.indexFrame) ∧
    (P.weights.index = if S.hasIndex false then some (onceIndex (KL.Guarded.stack S false) (x.files.onceFrame false)) else none) ∧
    (P.safeguard.index = if S.hasIndex true then some (onceIndex (KL.Guarded.stack S true) (x.files.onceFrame true)) else none) :=
  have k := sides_in V p.1 x e
  ⟨List.getElem?_mapIdx.trans ((congrArg (Option.map _) (V.index_eq p)).trans (congrArg (fun g => some (kernelIndex (V.rooms.setup p.1).kernel (V.placeEquiv p.1 p.2) g)) index)),
    by have := k.1.index_eq; rwa [reformed_encoding] at this, by have := k.2.index_eq; rwa [reformed_encoding] at this⟩

theorem outers_at (V : ParsedVerifierDescription) (p : V.iop.BatchLayout) {texts statement read a b c d e f g new} {D I} (front : D p = e) (index : I p.1.1 = g) :
    let x : KL.Final.Picked := ⟨V.rooms.setup p.1, texts, statement, read, a, b, c, d, e, f, g, new⟩
    (V.iop.withSeparators a b c d D I new).Outers p (placesIn x (V.placeEquiv p.1 p.2)) x.files.tagged x.files.outer := by
  intro x
  have k := sides_in V p.1 x rfl
  have at' := (indices_at V p x rfl (D := D) index).1
  have w := reformed_encoding (V.parameters 0).weights a c (new.map (·.1))
  have s := reformed_encoding (V.parameters 0).safeguard b d (new.map (·.2))
  refine outers_in x (P := V.iop.withSeparators a b c d D I new) outcomeOf (keyed_in V p.1 x rfl).1 at' (V.randomString_shared p.1) k.1 k.2
    ⟨congrArg (·.index) w.symm, fun u => (congrArg (Encoding.Keyed · _ _ _ _ _) w).mp u⟩ ⟨congrArg (·.index) s.symm, fun u => (congrArg (Encoding.Keyed · _ _ _ _ _) s).mp u⟩ (fun tag => ?_) (fun tag _ point => (V.sameIndexed p).rounds_eq _ tag point)
    ((V.sameIndexed p).take_iff (P := V.iop.withSeparators a b c d D I new) (V.randomString_shared p.1).symm)
  refine { V.heldMatches p tag with configuration := ?_, rounds := fun string options u v => (V.sameIndexed p).held_rounds _ at' tag _ string u.1 v.1 }
  show (x.files.kernel.describe _).take e.length ++ tag.1 ++ (x.files.kernel.describe _).drop e.length = D p ++ tag.1 ++ ([] ++ []) ++ ((V.parameters p.1).describe p.2).2
  rw [describe_in, List.take_left, List.drop_left, front, rest_eq, List.append_nil, List.append_nil]

theorem outers (p : F.iop.BatchLayout) : F.iop.Outers p (placementEquiv F p) (picked F).files.tagged (picked F).files.outer := by
  obtain ⟨q, rfl⟩ := (onlySet F).surjective p
  rw [placementEquiv_only]
  exact outers_at F.verifierDescription ⟨0, q⟩ rfl rfl

theorem apart_in (V : ParsedVerifierDescription) (single : V.last = 0) (x : KL.Final.Picked) (e : x.setup = V.rooms.setup 0) {D} :
    (V.iop.withSeparators x.frame x.safeguardFrame x.oneTime x.safeguardOneTime D (fun _ => x.indexFrame) x.onceFrames).IndicesApart ↔
      ((∀ g, x.files.kernel.hasIndex g) → x.files.onceFrame false ≠ x.files.onceFrame true) ∧ ∀ g, x.files.kernel.hasIndex g → x.files.onceFrame g ≠ x.files.indexFrame := by
  have k := sides_in V 0 x e
  refine apart_iff (by have := k.1.frame; rwa [reformed_encoding] at this) (by have := k.2.frame; rwa [reformed_encoding] at this) ?_
  have n : V.iop.indices.length = 1 := by
    rw [V.indices_eq fun i => (V.placeEquiv i).symm (KL.Final.Proof.facts (V.rooms.setup i)).2.1.some]; exact (List.length_map ..).trans (List.length_finRange.trans (by rw [single]))
  obtain ⟨I, one⟩ := List.length_eq_one_iff.1 n
  show (V.iop.indices.mapIdx _).map _ = _
  rw [one]; rfl

def brought : KL.Final.Once.Brings := have k := keyed_in F.verifierDescription 0 (picked F) rfl
  ⟨picked F, ⟨k.1, formed_in _ (F.verifierDescription.formedOnce 0).2.1, (apart_in F.verifierDescription F.single (picked F) rfl).1 F.apart⟩, k.2⟩

def proofOf (proof : F.iop.Proof) : (picked F).files.KeyedProof := F.iop.outerProof (placementEquiv F proof.1) proof

theorem verify_eq (C x y proof) :
    (F.iop.verify C x y proof).evaluate h = ((picked F).files.onceVerify C x y (proofOf F proof)).evaluate h :=
  (outers F proof.1).verify_eq h C x y proof.2.1 proof.2.2

theorem commit_eq (w r) : ∃ r', ∀ h, (F.iop.commit w r).evaluate h =
    (((weightsPart (picked F)).commit (picked F).files.kernel.index.pieces (looseOf F w) r').underRule endRule).evaluate h := by
  let S := (picked F).files.kernel
  have yes : (loose (picked F)).accepts := (KL.Guarded.sides (KL.Final.Proof.renamed (picked F)).1.1.passes).1
  let format := reformed (F.verifierDescription.parameters 0).weights F.label F.proofLabel (F.commitIndexLabels.map (·.1))
  have e : format = Before.formatOf (loose (picked F)) 0 F.verifierDescription.IsWeights (fun _ => (loose (picked F)).onceData) ((picked F).files.onceFrame false) :=
    (weights_in _ 0 (picked F) rfl).trans (by unfolds)
  have same : F.iop.commit w r = commitOf format false S.index.pieces w r :=
    Eq.trans (b := commitOf format false (F.verifierDescription.parameters 0).randomString w r) (by unfolds) (congrArg (commitOf format false · w r) (F.verifierDescription.randomString_eq 0))
  refine ⟨(fun string => tailsOf (r.1 string), r.2), fun h => (congrArg (·.evaluate h) same).trans ?_⟩
  refine (commitOf_eq (system_shaped e) (system_encodes yes rfl e _ _ (w := w) (w' := looseOf F w) (padding := r.1)
    (τ := tailsOf (r.1 (stringAt S.index.pieces h))) rfl (fun _ _ _ _ => rfl) r.2)).trans ?_
  exact (ruled_later (loose (picked F)).scheme _ _ _ (fun string => tailsOf (r.1 string)) _ h).symm

theorem commitSafeguard_eq (g r) : ∃ r', ∀ h, (F.iop.commitSafeguard g r).evaluate h =
    (((safeguardPart (picked F)).commit (picked F).files.kernel.index.pieces (safeguardEquiv F g) r').underRule endRule).evaluate h := by
  let S := (picked F).files.kernel
  have yes := (KL.Final.Proof.renamed (picked F)).1.1.passes
  let format := reformed (F.verifierDescription.parameters 0).safeguard F.label' F.proofLabel' (F.commitIndexLabels.map (·.2))
  have e : format = _ := safeguard_in _ 0 (picked F) rfl
  have same : F.iop.commitSafeguard g r = commitOf format true S.index.pieces g r :=
    Eq.trans (b := commitOf format true (F.verifierDescription.parameters 0).randomString g r) (by unfolds) (congrArg (commitOf format true · g r) (F.verifierDescription.randomString_eq 0))
  let tape (string : List Bytes) : S.indexScheme.Randomness := (tailsOf (r.1 string), fun s => spareOf S.guard.tail (r.1 s))
  refine ⟨(tape, r.2), fun h => (congrArg (·.evaluate h) same).trans ?_⟩
  refine (commitOf_eq (safeguard_shaped yes e) (safeguard_encodes yes rfl e _ _ (g := g) (g' := safeguardEquiv F g) (padding := r.1)
    (τ := tailsOf (r.1 (stringAt S.index.pieces h))) (rest := fun s => spareOf S.guard.tail (r.1 s)) rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) r.2)).trans ?_
  exact (ruled_later S.indexScheme _ _ _ tape _ h).symm

theorem wellFormed_iff (x y) : F.iop.WellFormed x y ↔ (picked F).files.WellFormed x y :=
  F.verifierDescription.full_tokensAgree.wellFormed_iff_of_one F.single x y

theorem validOutput_iff {w : F.iop.Weights} {v : (picked F).files.Weights} (same : v.1 = arrayOf w.1) (x y) :
    F.iop.ValidOutput w x y ↔ (picked F).files.ValidOutput v x y := by
  obtain ⟨v, rfl⟩ := (weightsIn (picked F)).surjective v
  exact (F.verifierDescription.full_outputsAgree.validOutput_single (w := w) (v := v) same F.single x y).trans (iff_of_eq (congrFun₂ (valid_in (picked F) _).symm x y))

theorem isVerdict_iff (p) {w : F.iop.Weights} {u : (picked F).files.Weights} (same : u.1 = arrayOf w.1) (g) {x y} (formed : F.iop.WellFormed x y) (v) :
    (picked F).files.IsVerdict u (safeguardEquiv F g) x y v ↔ v = F.iop.bits p w g x y := by
  obtain ⟨q, rfl⟩ := (onlySet F).surjective p
  obtain ⟨u, rfl⟩ := (weightsIn (picked F)).surjective u
  exact (iff_of_eq (congrFun₃ (verdict_in (picked F) _ _) x y v)).trans
    (F.verifierDescription.full_verdictsAgree.isVerdict ⟨0, q⟩ w g u (F.verifierDescription.safeguardEquiv g) same rfl x y
      (((F.verifierDescription.full_tokensAgree.wellFormed_iff_of_one F.single x y).1 formed).2.2.more (KL.Final.Proof.facts _).2.2.2.1.2.1) v)

/-- The implementation's extractors, with the page's condition on weights. -/
def extractors : Extractors PickedVerifierDescription.iop where
  weights F C Q := if found : ∃ w : F.iop.Weights, arrayOf w.1 ∈ rows (picked F) C Q then some found.choose else none
  safeguard F C Q := ((picked F).safeguard C Q).map (safeguardEquiv F).symm

/-- The same with the implementation's condition. -/
def strict : Extractors PickedVerifierDescription.iop where
  weights F C Q := ((picked F).weights C Q).map (weightsOf F)
  safeguard := extractors.safeguard

theorem mem_weights {C Q w} : w ∈ extractors.weights F C Q ↔ arrayOf w.1 ∈ rows (picked F) C Q := by
  refine Option.dite_none_right_eq_some.trans ⟨fun ⟨found, e⟩ => Option.some.inj e ▸ found.choose_spec, fun found => ⟨⟨w, found⟩, ?_⟩⟩
  have a := Exists.choose_spec (p := fun w : F.iop.Weights => arrayOf w.1 ∈ rows (picked F) C Q) ⟨w, found⟩
  exact congrArg some (Subtype.ext (Setup.arrayOf_injective (Option.mem_unique a found)))

theorem mem_strict {C Q w} : w ∈ strict.weights F C Q ↔ ∃ v ∈ (picked F).weights C Q, weightsOf F v = w := Option.map_eq_some_iff

theorem mem_of_source {C Q v} (found : v ∈ (picked F).weights C Q) : weightsOf F v ∈ extractors.weights F C Q :=
  (mem_weights F).2 ((arrayOf_weightsOf F v).symm ▸ mem_rows.2 found)

theorem mem_safeguard {C Q g} : g ∈ extractors.safeguard F C Q ↔ safeguardEquiv F g ∈ (picked F).safeguard C Q := by
  simp only [extractors, Option.mem_def, Option.map_eq_some_iff, Equiv.symm_apply_eq, exists_eq_right]

/-- The picked files whose strings are those of their checked files. -/
def own : PickedVerifierDescription := let T := (F.verifierDescription.contents 0).schedules
  { F with
    label := T.model.frame, label' := T.guard.frame, proofLabel := T.model.bound, proofLabel' := T.guard.bound, description := T.describe
    indexLabel := T.indexFrame, specDigest := T.states, commitIndexLabels := none
    apart := (apart_in F.verifierDescription F.single ⟨_, F.texts, F.statement, F.read, _, _, _, _, _, T.states, _, none⟩ rfl).2 (F.verifierDescription.formedOnce 0).2.2 }

theorem withFrames_self (P : HolographicProtocol) {a b c d e f} (a' : a = P.weights.label) (b' : b = P.safeguard.label) (c' : c = P.weights.proofLabel)
    (d' : d = P.safeguard.proofLabel) (e' : ∀ p, e p = (P.describe p).1) (f' : ∀ i, ∀ I ∈ P.indices[i]?, f i = I.label) : P.withSeparators a b c d e f = P := by
  obtain rfl : e = fun p => (P.describe p).1 := funext e'
  subst a' b' c' d'
  have : (P.indices.mapIdx fun i I => { I with label := f i }) = P.indices := List.ext_getElem? fun i => by
    rw [List.getElem?_mapIdx]; cases k : P.indices[i]?; exacts [rfl, congrArg some (by rw [f' i _ k])]
  unfold HolographicProtocol.withSeparators; rw [this]; simp only [Option.map_none, Option.getD_none, Option.map_id']

theorem index_frame (V : ParsedVerifierDescription) {i : ℕ} {I} (m : I ∈ V.iop.indices[i]?) : ∃ j : Fin (V.last + 1), j = i ∧ I.label = (V.contents j).schedules.indexFrame := by
  have lt : i < V.last + 1 := (List.getElem?_eq_some_iff.1 m).1.trans_le ((List.reduceOption_length_le _).trans List.length_ofFn.le)
  let p : V.iop.BatchLayout := ⟨⟨i, lt⟩, (V.placeEquiv _).symm (KL.Final.Proof.facts (V.rooms.setup _)).2.1.some⟩
  cases (V.index_eq p).symm.trans m
  exact ⟨p.1, rfl, rfl⟩

theorem own_iop : (own F).iop = F.verifierDescription.iop := by
  refine withFrames_self _ rfl rfl rfl rfl (fun p => ?_) fun i I m => ?_
  · obtain ⟨q, rfl⟩ := (onlySet F).surjective p; rfl
  obtain ⟨j, -, e⟩ := index_frame F.verifierDescription m
  rw [e, F.verifierDescription.room_eq_zero j F.single]; rfl

theorem own_tie : (KL.Final.Once.tie (picked (own F))).evaluate FlashProve.blake2b = true := by
  obtain ⟨_, _, r⟩ := F.read
  have k := KL.Final.Proof.naming r
  exact KL.Bridge.Tie.onceTie_blake (KL.Bridge.Tie.tie_blake (KL.Final.Proof.first r) (KL.Final.Proof.tie _) r.named k.1.1 k.1.2 k.2 (KL.Final.Proof.weighing r) KL.Bridge.Tie.index_blake)
    r.named

end Proofs.Picked
