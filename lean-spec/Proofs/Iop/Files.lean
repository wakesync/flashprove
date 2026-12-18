-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RequestSystem
import Proofs.Hash.SameBlake
import Proofs.Iop.Commit
import Proofs.Keyed.Once
import Proofs.Setup.Facts

/-! `files.iop` is `files.rooms.sealing`: its verifier, bit check and commitments give the same
results at every hash function. All of this holds for any scope. -/

noncomputable section
open scoped ENNReal
namespace Statements.ParsedVerifierDescription
open Proofs.Iop
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope)

/-- The page's proofs as the implementation's. -/
def srcProof (proof : files.iop.Proof) : files.rooms.KeyedProof := files.iop.outerProof (files.placementEquiv proof.1) proof

theorem kernel_passes (i) : (files.rooms.setup i).kernel.passes := (Proofs.Setup.vouched _).passes

theorem sameBatch (i) : SameBatch (files.parameters i) (files.rooms.setup i).kernel :=
  ⟨files.kernel_passes i, rfl, fun second => congrArg (·.batch second) (ReadingEq.checked_eq files i), rfl,
    Nat.sub_add_cancel (spare_lt (files.kernel_passes i)).le, rfl, rfl, rfl⟩

theorem weightsShaped : files.iop.weights.Shaped false (files.rooms.setup 0).protocols.model := system_shaped (S := (files.rooms.setup 0).kernel.model) (files.weights_eq 0)

theorem safeguardShaped : files.iop.safeguard.Shaped true (files.rooms.setup 0).safeguardPart := safeguard_shaped (files.kernel_passes 0) (files.safeguard_eq 0)

theorem weightsSide (i) : let S := (files.rooms.setup i).kernel; Side (files.parameters 0).weights S (files.rooms.setup i).onceFrame false (S.model.scheme.dress S.model.schemeLayout).salted
    ⟨S.model.schemeLayout.linkLabel, S.model.scheme.rounds S.model.schemeLayout true⟩ :=
  side_model (files.kernel_passes i) rfl (files.formedOnce i).2.1 ((files.weights_shared i).symm.trans (files.weights_eq i))

theorem safeguardSide (i) : let S := (files.rooms.setup i).kernel; Side (files.parameters 0).safeguard S (files.rooms.setup i).onceFrame true (S.indexScheme.dress S.guardLayout).salted
    ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩ :=
  side_safe (files.kernel_passes i) rfl (files.formedOnce i).2.1 ((files.safeguard_shared i).symm.trans (files.safeguard_eq i))

theorem commitIndex_eq (i) (g : Bool) : let S := (files.rooms.setup i).kernel
    (bif g then files.iop.safeguard.index else files.iop.weights.index) = if S.hasIndex g then some (onceIndex (KL.Guarded.stack S g) ((files.rooms.setup i).onceFrame g)) else none := by
  cases g; exacts [(files.weightsSide i).index_eq, (files.safeguardSide i).index_eq]

theorem clientAccepts_iff (p : files.iop.BatchLayout) (second held) {slot} (lt : slot < files.iop.maxBatchSize p) (mask x y) :
    files.iop.acceptsSlot p second held slot mask x y ↔
      (files.rooms.setup p.1).kernel.client (files.placeEquiv p.1 p.2) (outcomeOf second held) slot mask x y :=
  (files.sameBatch p.1).clientAccepts_iff (KL.Final.Proof.facts (files.rooms.setup p.1)).1 (files.clientArrays_eq_of p.1 Proofs.Hash.noiseAt_eq _ _ lt x y) ..

theorem _root_.Statements.allows_parametersOf (F : KL.Final.PublicFiles) (N) (x : List Token) : (parametersOf F N).Allows x ↔ F.allows x := by
  simp [Parameters.Allows, parametersOf, request, KL.Final.PublicFiles.allows, KL.Klv.Papers.allows, and_assoc]

theorem allows_iff (p : files.iop.BatchLayout) (x) : files.iop.Allows p x ↔ (files.rooms.setup p.1).allows x := allows_parametersOf ..

theorem readVerdict_eq (p : files.iop.BatchLayout) (second held slot mask) : files.iop.readBits p second held slot mask =
    (files.rooms.setup p.1).kernel.read (files.placeEquiv p.1 p.2) (outcomeOf second held) slot mask :=
  (files.sameBatch p.1).readVerdict_eq (files.bitsReadArrays_eq p.1 _ _ slot) ..

theorem roomsFormed : files.rooms.Formed := fun i => ⟨(files.formed i).1, (files.apart i 0).1, (files.formed i).2.2⟩

theorem roomsFormedOnce : files.rooms.FormedOnce := ⟨files.roomsFormed, fun i => ⟨files.formedOnce i, funext fun g => by
  cases g; exacts [congrArg (·.indexFrame) (files.alike i).programs.1, congrArg (·.indexFrame) (files.alike i).programs.2.1]⟩⟩

theorem sameIndexed (p : files.iop.BatchLayout) : SameIndexed (files.parameters p.1) (files.rooms.setup p.1).kernel p.2 (files.placeEquiv p.1 p.2) :=
  ⟨files.sameBatch p.1, (files.formed p.1).1, files.arrays_eq p.1 p.2, index_of_unlisted _ _ (files.formed p.1).2.1⟩

theorem indices_eq (p : ∀ i, (files.parameters i).BatchLayout) : files.iop.indices = (List.finRange (files.last + 1)).map fun i =>
    kernelIndex (files.rooms.setup i).kernel (files.placeEquiv i (p i)) (files.contents i).schedules.indexFrame := by
  show List.reduceOption (List.ofFn _) = _
  rw [funext fun i => (files.sameIndexed ⟨i, p i⟩).publicIndex_eq, List.ofFn_eq_map, List.reduceOption, List.filterMap_map]
  exact congrFun List.filterMap_eq_map _

theorem index_eq (p : files.iop.BatchLayout) :
    files.iop.index p = some (kernelIndex (files.rooms.setup p.1).kernel (files.placeEquiv p.1 p.2) (files.contents p.1).schedules.indexFrame) := by
  classical
  rw [HolographicProtocol.index, files.indices_eq (Function.update (fun i => (files.placeEquiv i).symm (KL.Final.Proof.facts (files.rooms.setup i)).2.1.some) p.1 p.2),
    List.getElem?_map]
  erw [show (List.finRange _)[files.iop.indexOf p]? = some p.1 from (List.getElem?_eq_getElem (i := p.1.1) (List.length_finRange.symm ▸ p.1.2)).trans (by simp), Option.map_some, Function.update_self]

theorem heldMatches (p : files.iop.BatchLayout) (tag) :
    files.iop.held.BatchMatches (p, tag) ((files.rooms.setup p.1).tagged.batch (files.placeEquiv p.1 p.2, tag)) outcomeOf := by
  refine { configuration := ?_, rounds string options data data' := (files.sameIndexed p).held_rounds _ (files.index_eq p) tag _ string data.1 data'.1
           holds second held _ lt mask _ x y := (files.clientAccepts_iff p second held lt mask x y).symm
           verdict second held slot _ mask := (files.readVerdict_eq p second held slot mask).symm }
  show List.take _ ((files.rooms.setup p.1).kernel.describe (files.placeEquiv p.1 p.2)) ++ _ ++ List.drop _ ((files.rooms.setup p.1).kernel.describe (files.placeEquiv p.1 p.2)) = _
  erw [← files.describe_eq p.1 p.2, List.take_left, List.drop_left]
  simp [HolographicProtocol.batchHeader]; rfl

theorem batches (p : files.iop.BatchLayout) : HolographicProtocol.Batches (P := files.iop) (p := p) (m := files.placementEquiv p) (randomString := (files.rooms.setup 0).protocols.randomString)
    (batch := files.rooms.tagged.batch) files.rooms.sealing (fun _ => outcomeOf) (kernelIndex (files.rooms.setup p.1).kernel (files.placeEquiv p.1 p.2) (files.contents p.1).schedules.indexFrame) :=
  ⟨files.index_eq p, (files.randomString_eq 0).symm, files.heldMatches p, fun _ _ => ⟨rfl, rfl, rfl⟩, fun tag _ point _ _ _ _ => (files.sameIndexed p).rounds_eq _ tag point .., fun h tag sealed => by
    dsimp only [KL.Final.Rooms.sealing, KL.Final.PublicFiles.sealing, KL.Guarded.sealing, placementEquiv_apply]
    exact (files.sameIndexed p).take_iff (P := files.iop) (frame := (files.rooms.setup p.1).indexFrame) (files.randomString_shared p.1).symm h tag sealed⟩

theorem outers (p : files.iop.BatchLayout) : files.iop.Outers p (files.placementEquiv p) files.rooms.tagged files.rooms.outer := by
  have n := kernel_size (S := (files.rooms.setup p.1).kernel) (files.formed p.1).1 (files.placeEquiv p.1 p.2) (files.contents p.1).schedules.indexFrame
  exact outers_of (Y := files.rooms.outer) (files.batches p) (files.weightsSide 0) (files.safeguardSide 0) ⟨rfl, id⟩ ⟨rfl, id⟩ (fun _ _ _ k => by rw [k.1, n]; rfl)
    (fun _ => by rw [n]; rfl) (by rw [n]; rfl) (by rw [n]; rfl)

theorem outers_room (p : files.iop.BatchLayout) :
    files.iop.Outers p (files.placeEquiv p.1 p.2) (files.rooms.setup p.1).tagged (files.rooms.setup p.1).outer := by
  have k := outers_kernel (P := files.iop) (S := (files.rooms.setup p.1).kernel) (front := (files.contents p.1).schedules.describe.length)
    (frame := (files.contents p.1).schedules.indexFrame) (files.formed p.1).1 outcomeOf (files.index_eq p) (files.randomString_shared p.1) (files.weightsSide p.1) (files.safeguardSide p.1) ⟨rfl, id⟩ ⟨rfl, id⟩ (files.heldMatches p)
    (fun tag _ point => (files.sameIndexed p).rounds_eq _ tag point) ((files.sameIndexed p).take_iff (files.randomString_shared p.1).symm)
  unfold KL.Final.PublicFiles.outer
  exact k

variable (h : Hash)

theorem indexes (p : files.iop.BatchLayout) (first) :
    files.iop.Indexes p (files.placementEquiv p) files.rooms.sealing h (((files.rooms.setup p.1).sealing.make first).evaluate h) := by
  have k := (files.sameIndexed p).indexer_eq (files.index_eq p) (files.randomString_shared p.1).symm h first
  refine ⟨?_, k.1, k.2⟩
  have u := KL.Guarded.Formed.honest (files.formed p.1).1 (files.contents p.1).schedules.describe.length (files.rooms.setup p.1).indexFrame
    (files.rooms.setup p.1).kernel.bareKinds id h first (files.placeEquiv p.1 p.2)
  have e : files.rooms.tagged.randomString = (files.rooms.setup p.1).tagged.randomString := (files.randomString_shared p.1).symm
  refine ⟨u.taken, ?_, u.fills, u.root, u.tree⟩
  rw [e]; exact ⟨u.fits.same, u.fits.calm, u.fits.apart.1, by rintro _ ⟨⟩; exact u.fits.apart.2 _ rfl⟩

theorem indexes_room (p : files.iop.BatchLayout) (first) :
    files.iop.Indexes p (files.placeEquiv p.1 p.2) (files.rooms.setup p.1).sealing h (((files.rooms.setup p.1).sealing.make first).evaluate h) := by
  have k := (files.sameIndexed p).indexer_eq (files.index_eq p) (files.randomString_shared p.1).symm h first
  exact ⟨KL.Guarded.Formed.honest (files.formed p.1).1 _ _ _ _ h first _, k.1, k.2⟩

theorem verify_eq (C x y) (proof : files.iop.Proof) :
    (files.iop.verify C x y proof).evaluate h = (files.rooms.onceVerify C x y (files.srcProof proof)).evaluate h :=
  (files.outers proof.1).verify_eq h C x y proof.2.1 proof.2.2

theorem bitCheckTest_iff (C : Commitment × Commitment) (x y) (proof : files.iop.Proof) :
    (files.rooms.onceBitCheck.check C x y (files.srcProof proof)).evaluate h = true ↔
      (files.iop.verify C.1 x y proof).evaluate h = true ∧ proof.2.2.safeguardCommitment = C.2 :=
  (files.outers proof.1).bitCheckTest_iff h C x y proof.2.1 proof.2.2

theorem bitCheckSlot_eq (proof : files.iop.Proof) :
    files.rooms.onceBitCheck.slot (files.srcProof proof) = number ((proof.2.2.slotString.drop 1).take 4) := by rw [number_eq_old]; rfl

/-- The implementation's reading is the page's with the placement beside it. -/
theorem readEvidence_eq (C) (proof : files.iop.Proof) (evidence) :
    (files.rooms.onceBitCheck.read C (files.rooms.onceBitCheck.shared (files.srcProof proof)) evidence).evaluate h =
      fun slot => ((files.iop.readOpenings C proof evidence).evaluate h slot).map (files.placementEquiv proof.1, ·) :=
  (files.outers proof.1).bitCheckRead_eq h C proof.2.1 proof.2.2 evidence []

theorem readSome_eq (C) (proof : files.iop.Proof) (evidence) :
    (files.rooms.onceBitCheckSome.read C (files.rooms.onceBitCheckSome.shared (files.srcProof proof)) evidence).evaluate h =
      fun slot => ((files.iop.readOpenings C proof evidence false).evaluate h slot).map (files.placementEquiv proof.1, ·) :=
  (files.outers proof.1).bitCheckSomeRead_eq h C proof.2.1 proof.2.2 evidence []

/-! The same against the proof's own room. -/

theorem verify_eq_room (C x y) (p : files.iop.BatchLayout) (key f) : (files.iop.verify C x y (p, key, f)).evaluate h =
    ((files.rooms.setup p.1).onceVerify C x y (files.iop.outerProof (files.placeEquiv p.1 p.2) (p, key, f))).evaluate h :=
  (files.outers_room p).verify_eq h C x y key f

theorem bitCheckTest_iff_room (C : Commitment × Commitment) (x y) (p : files.iop.BatchLayout) (key : IndexKey) (f) :
    ((files.rooms.setup p.1).onceBitCheck.check C x y (files.iop.outerProof (files.placeEquiv p.1 p.2) (p, key, f))).evaluate h = true ↔
      (files.iop.verify C.1 x y (p, key, f)).evaluate h = true ∧ f.safeguardCommitment = C.2 :=
  (files.outers_room p).bitCheckTest_iff h C x y key f

theorem readEvidence_eq_room (C) (p : files.iop.BatchLayout) (key : IndexKey) (f evidence) : let A := (files.rooms.setup p.1).onceBitCheck
    (A.read C (A.shared (files.iop.outerProof (files.placeEquiv p.1 p.2) (p, key, f))) evidence).evaluate h =
      fun slot => ((files.iop.readOpenings C (p, key, f) evidence).evaluate h slot).map (files.placeEquiv p.1 p.2, ·) :=
  (files.outers_room p).bitCheckRead_eq h C key f evidence []

/-! Commitments. -/

/-- The random string that the page's algorithms draw at a hash function. -/
def stringAt : List Bytes := Proofs.Iop.stringAt files.iop.randomString h

theorem drawString_eq : files.iop.drawString.evaluate (ruledHash h) = files.stringAt h := string_eq ..

theorem commit_eq_of [files.Faithful] (w : files.iop.Weights) {padding : Padding} {τ : List ℕ → Scalar} (salts : Salts)
    (tails : ∀ r < (files.contents 0).schedules.model.rows, ∀ k < (files.contents 0).schedules.model.tail, padding (files.stringAt h) r k = τ [k, r]) :
    (files.iop.commit w (padding, salts)).evaluate h = (files.rooms.commit (files.weightsEquiv w) (τ, salts)).evaluate h :=
  commitOf_eq (F := (files.parameters 0).weights) files.weightsShaped
    (system_encodes (S := (files.rooms.setup 0).kernel.model) (KL.Guarded.sides (files.kernel_passes 0)).1 rfl (files.weights_eq 0) _ _ rfl tails salts)

theorem commitSafeguard_eq_of [files.Wide] (g : files.iop.Safeguard) {padding : Padding} {τ : List ℕ → Scalar} {rest : List Bytes → List ℕ → Scalar} (salts : Salts) :
    let T := (files.contents 0).schedules; let string := files.stringAt h
    (∀ r < T.guard.rows, ∀ k < T.guard.tail, padding string r k = τ [k, r]) →
    (∀ r < T.guard.rows, T.guard.rows - T.index.spare ≤ r → ∀ k < T.guard.code.len - T.guard.tail, padding string r (T.guard.tail + k) = rest string [k, r]) →
    (files.iop.commitSafeguard g (padding, salts)).evaluate h = (files.rooms.commitSafeguard (files.safeguardEquiv g) ((τ, rest), salts)).evaluate h :=
  fun tails spare => commitOf_eq (F := (files.parameters 0).safeguard) files.safeguardShaped
    (safeguard_encodes (files.kernel_passes 0) rfl (files.safeguard_eq 0) _ _ rfl tails spare salts)

theorem commit_eq [files.Faithful] (w : files.iop.Weights) (padding : Padding) (salts : Salts) : (files.iop.commit w (padding, salts)).evaluate h =
    (files.rooms.commit (files.weightsEquiv w) (tailsOf (padding (files.stringAt h)), salts)).evaluate h :=
  files.commit_eq_of h w salts fun _ _ _ _ => rfl

theorem commitSafeguard_eq [files.Wide] (g : files.iop.Safeguard) (padding : Padding) (salts : Salts) : (files.iop.commitSafeguard g (padding, salts)).evaluate h =
    (files.rooms.commitSafeguard (files.safeguardEquiv g)
      ((tailsOf (padding (files.stringAt h)), fun s => spareOf (files.contents 0).schedules.guard.tail (padding s)), salts)).evaluate h :=
  files.commitSafeguard_eq_of h g salts (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl

/-- Every commitment of the implementation's is one of the page's, with randomness that doesn't depend on the hash function. -/
theorem commit_src [files.Faithful] (w : files.iop.Weights) (τ : List ℕ → Scalar) (salts : Salts) :
    (files.iop.commit w (fun _ r k => τ [k, r], salts)).evaluate h = (files.rooms.commit (files.weightsEquiv w) (τ, salts)).evaluate h :=
  files.commit_eq_of h w salts fun _ _ _ _ => rfl

/-- The implementation's reading of the weights' commitment, with the page's condition. -/
def ownSystem : KL.System HashCore.F128.p128 := { (files.rooms.setup 0).kernel.model with Format := files.IsWeights }

/-- The implementation's extractors, with the page's conditions and types. -/
def extractor (C : Commitment) (log : Trace) : Option files.iop.Weights :=
  ((files.ownSystem.scheme.dress files.ownSystem.schemeLayout).salted.extractor files.ownSystem.scheme.extract C log).map files.arraysEquiv.symm
def safeguardExtractor [files.Wide] (C : Commitment) (log : Trace) : Option files.iop.Safeguard :=
  (files.rooms.safeguardExtractor C log).map files.safeguardEquiv.symm

theorem _root_.Proofs.Iop.extractor_filters (S : KL.System HashCore.F128.p128) (C log) : ∃ v : Option (List ℕ → Scalar), ∀ c, let T : KL.System _ := { S with Format := c }
    ∀ w : T.Weights, (T.scheme.dress T.schemeLayout).salted.extractor T.scheme.extract C log = some w ↔ v = some w.1 := by
  let read (o : FlashProve.Compiler.Oracle) := S.payload (KL.valueF S.pt (KL.oracleLeaf S.code.n S.rows o.tail)
    (KL.readLeaf [1, S.rows - 1] ((o.headD []).drop 32)) (KL.samplePoints _ ((o.headD []).take 32)) S.rows S.code)
  refine ⟨(S.scheme.dress S.schemeLayout).salted.extractor (some <| read ·) C log, fun c => ?_⟩
  intro T w
  have one (o) : T.scheme.extract o = some w ↔ some (read o) = some w.1 :=
    Option.dite_none_right_eq_some.trans ⟨fun ⟨_, e⟩ => congrArg (some ·.1) (Option.some.inj e),
      fun e => have e := Option.some.inj e; ⟨(congrArg (fun v => KL.clip S.shape v = v ∧ c v) e).mpr w.2, congrArg some (Subtype.ext e)⟩⟩
  exact Option.bind_eq_some_iff.trans (.trans (exists_congr fun _ => and_congr_right' (one _)) Option.bind_eq_some_iff.symm)

theorem extractor_iff (C log) {w : files.iop.Weights} {v : files.rooms.Weights} (same : v.1 = arrayOf w.1) :
    files.extractor C log = some w ↔ files.rooms.extractor C log = some v := by
  obtain ⟨x, k⟩ := extractor_filters (files.rooms.setup 0).kernel.model C log
  refine .trans ?_ (k (files.rooms.setup 0).meaning.Format v).symm
  rw [same, extractor, Option.map_eq_some_iff]
  simp only [Equiv.symm_apply_eq, exists_eq_right]
  exact k files.IsWeights (files.arraysEquiv w)

theorem extractor_of [files.Wide] (C log v) (found : files.rooms.extractor C log = some v) : files.extractor C log = some (files.weightsOf v) :=
  (files.extractor_iff C log (files.arrayOf_weightsOf v).symm).2 found

theorem extractor_map [files.Faithful] (C log) : files.extractor C log = (files.rooms.extractor C log).map files.weightsEquiv.symm :=
  Option.ext fun w => (files.extractor_iff C log (v := files.weightsEquiv w) rfl).trans (by simp [Equiv.symm_apply_eq])

end Statements.ParsedVerifierDescription
