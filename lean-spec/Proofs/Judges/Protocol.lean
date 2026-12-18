-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceJudgeAny
import Proofs.Hash.SameBlake
import Proofs.Iop.Commit
import Proofs.Judges.Model
import Proofs.Keyed.Reframed
import Proofs.Keyed.Sides
import Proofs.Setup.Whole

/-! A judge's verifier, bit check and commitments are the implementation's, under any frames. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
namespace Proofs.Judges
open Statements Proofs.Iop
open FlashProve.Compiler (endRule)
open HashCore.F128 (p128)
variable (J : Judge)
local notation "T" => J.contents.schedules

theorem prepared : ∃ R, KL.Klv.prepared T true (1 / 2 ^ 128) KL.perCheck = some R :=
  (Option.isSome_iff_exists.1 J.accepted).imp fun _ h => (KL.Klv.before_ok h).1
theorem passes : (T).pair.passes := (KL.Says.Judging.checked J.accepted).1.passes

def weightsEquiv : J.iop.Weights ≃ (src J).Weights :=
  (Setup.weightsEquivOf T (Setup.sizes_of_passes (passes J)).rows (Setup.sizes_of_passes (passes J)).tail J.conditions.1).trans
    (Equiv.subtypeEquivRight fun M => and_congr_right' (congrFun (format_eq J) M).to_iff)
def safeguardEquiv : J.iop.Safeguard ≃ (src J).Safeguard :=
  (Setup.safeguardEquivOf T (Setup.sizes_of_passes (passes J)) J.conditions.2).trans
    (Equiv.subtypeEquivRight fun M => and_congr_right' (congrFun (shaped_eq J) M).to_iff)
theorem weightsOf_symm (w) : weightsOf J ((weightsEquiv J).symm w) = w := (weightsEquiv J).apply_symm_apply w
theorem safeguardOf_symm (g) : safeguardOf J ((safeguardEquiv J).symm g) = g := (safeguardEquiv J).apply_symm_apply g

instance uniquePlacement : Unique J.iop.BatchLayout := Setup.Whole.unique T

theorem weights_eq : J.parameters.weights = Before.formatOf (src J).kernel.model 0 J.conditions.1 (fun _ => (src J).kernel.onceData) (T).model.indexFrame :=
  (prepared J).elim fun _ h => ReadingEq.weights_eq _ _ h
theorem safeguard_eq : J.parameters.safeguard =
    Before.formatOf (src J).kernel.safe (T).index.spare J.conditions.2 ((src J).kernel.feed · (src J).kernel.guardData) (T).guard.indexFrame :=
  (prepared J).elim fun _ h => ReadingEq.safeguard_eq _ J.conditions.2 h
theorem parameters_eq : J.parameters = Before.parametersOf ⟨J.contents, none, false⟩ J.model J.conditions.1 J.conditions.2 :=
  (prepared J).elim fun _ h => ReadingEq.parameters_eq ⟨J.contents, none, false⟩ h _

theorem formed : (src J).Formed := J.formed.1
theorem arrays_eq (p string i) : J.parameters.arrays p string i =
    if i ∈ (src J).kernel.batch.book.base then (src J).kernel.feed string ((src J).kernel.batchData ()) i else 0 :=
  Setup.Whole.arrays_eq J.contents none ⟨J.model, ⊤, ⊤⟩ ⟨⊤, ⊤, ⊤, ⊤⟩ p string i
theorem sameIndexed (p) : SameIndexed J.parameters (src J).kernel p () :=
  ⟨⟨passes J, rfl, fun second => congrArg (·.batch second) (parameters_eq J), rfl, Nat.sub_add_cancel (spare_lt (S := (src J).kernel) (passes J)).le, rfl, rfl, rfl⟩,
    J.formed.1, arrays_eq J p, _, rfl, fun _ _ _ => rfl⟩
theorem index_eq (p) : J.iop.index p = some (kernelIndex (src J).kernel () (T).indexFrame) := by
  show J.parameters.publicIndex.toList[0]? = _
  rw [(sameIndexed J p).publicIndex_eq]; rfl

/-- What a prover who picks the files may replace. -/
structure Frames where
  (frame frame' proofFrame proofFrame' description indexFrame states : Bytes)
  describe : J.iop.BatchLayout → Bytes × Bytes
  same : ∀ p, describe p = (description, [])
  indices : List PublicIndex
  index : indices[0]? = some (kernelIndex (src J).kernel () indexFrame)
  claim : KL.Ends.Request → Prop
  new : Option (Bytes × Bytes)
  (w s : Option PublicIndex)
  ew : (reformed J.parameters.weights frame proofFrame (new.map (·.1))).encoding = { J.iop.weights with label := frame, proofLabel := proofFrame, index := w }
  es : (reformed J.parameters.safeguard frame' proofFrame' (new.map (·.2))).encoding = { J.iop.safeguard with label := frame', proofLabel := proofFrame', index := s }

def ownFrames : Frames J := ⟨(T).model.frame, (T).guard.frame, (T).model.bound, (T).guard.bound, (T).describe, (T).indexFrame, (T).states, J.iop.describe,
  fun p => Prod.ext rfl (PlacementEq.bytes_one p rfl).2, J.iop.indices, index_eq J default, (src J).settings.Asks T, none,
  J.iop.weights.index, J.iop.safeguard.index, reformed_self _, reformed_self _⟩

namespace Frames
variable {J} (F : Frames J)

def weights : CommitmentFormat := reformed J.parameters.weights F.frame F.proofFrame (F.new.map (·.1))
def safeguard : CommitmentFormat := reformed J.parameters.safeguard F.frame' F.proofFrame' (F.new.map (·.2))
def iop : HolographicProtocol := 
  { J.iop with weights := { J.iop.weights with label := F.frame, proofLabel := F.proofFrame, index := F.w }
               safeguard := { J.iop.safeguard with label := F.frame', proofLabel := F.proofFrame', index := F.s }, describe := F.describe, indices := F.indices }
def papers : KL.Klv.Papers := let U := J.contents.schedules
  { U with model := { U.model with frame := F.frame, bound := F.proofFrame, indexFrame := F.new.elim U.model.indexFrame (·.1) }
           guard := { U.guard with frame := F.frame', bound := F.proofFrame', indexFrame := F.new.elim U.guard.indexFrame (·.2) }, describe := F.description
           states := F.states, indexFrame := F.indexFrame }
def kernel : KL.Spun p128 := F.papers.guarded ((src J).settings.meaning J.contents.schedules J.contents.layout F.claim)
def protocols : FlashProve.Compiler.Modes Unit (src J).Weights (src J).Safeguard ℕ :=
  FlashProve.Iop.Family.modes («T» := F.kernel.kinds F.kernel.bareKinds id) F.kernel.strings F.kernel.spun
abbrev tagged := F.kernel.taggedModes F.description.length F.kernel.bareKinds id
def onceFrame (guard : Bool) : Bytes := bif guard then F.papers.guard.indexFrame else F.papers.model.indexFrame
def outer : KL.Paths.Outer F.tagged := F.kernel.outer F.onceFrame F.description.length F.indexFrame F.kernel.bareKinds id
def bitCheck : VerifiableInference.BitCheck := (F.outer.bitCheck false).underRule endRule
def proofOf (π : F.iop.Proof) : F.outer.Proof := F.iop.outerProof () π

theorem passes : F.kernel.passes :=
  ((KL.Says.Judging.checked J.accepted).1.renamed F.proofFrame F.proofFrame' F.frame F.frame' fun _ => F.description).passes
theorem weights_eq : F.weights = Before.formatOf F.kernel.model 0 J.conditions.1 (fun _ => F.kernel.onceData) (F.onceFrame false) := by
  rw [weights, Judges.weights_eq J, reformed_eq]; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _ | _, _⟩ := F <;> rfl
theorem safeguard_eq : F.safeguard = Before.formatOf F.kernel.safe F.kernel.index.spare J.conditions.2 (F.kernel.feed · F.kernel.guardData) (F.onceFrame true) := by
  rw [safeguard, Judges.safeguard_eq J, reformed_eq]; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _ | _, _⟩ := F <;> rfl
theorem formedOnce : F.kernel.FormedOnce := ⟨fun | false => byKernel% (J.formed.2.1.1 false) | true => byKernel% (J.formed.2.1.1 true), J.formed.2.1.2⟩

theorem sameBatch : SameBatch J.parameters F.kernel :=
  ⟨F.passes, rfl, fun second => congrArg (·.batch second) (parameters_eq J), rfl, Nat.sub_add_cancel (spare_lt F.passes).le, rfl, rfl, rfl⟩

theorem weightsSide : Side F.weights F.kernel F.onceFrame false F.protocols.model F.protocols.modelLink := side_model F.passes rfl F.formedOnce F.weights_eq
theorem safeguardSide : Side F.safeguard F.kernel F.onceFrame true (F.protocols.safeguard.get rfl) F.protocols.safeguardLink := side_safe F.passes rfl F.formedOnce F.safeguard_eq

theorem arrays_eq (p string i) : J.parameters.arrays p string i =
    if i ∈ F.kernel.batch.book.base then F.kernel.feed string (F.kernel.batchData ()) i else 0 :=
  Setup.Whole.arrays_eq J.contents none ⟨J.model, ⊤, ⊤⟩ ⟨⊤, ⊤, ⊤, ⊤⟩ p string i
theorem bitsReadArrays_eq (p slot verdict) : J.parameters.bitsArrays p slot verdict = F.kernel.reading () slot verdict :=
  Setup.Whole.bitsReadArrays_eq J.contents none ⟨J.model, ⊤, ⊤⟩ ⟨⊤, ⊤, ⊤, ⊤⟩ (sizes J).question p slot verdict
theorem clientArrays_eq (p) {slot} (lt : slot < J.parameters.slots) (x y) : J.parameters.clientArrays p slot x y = F.kernel.input () slot x y :=
  Setup.Whole.clientArrays_eq J.contents none ⟨J.model, ⊤, ⊤⟩ ⟨⊤, ⊤, ⊤, ⊤⟩ (sizes J).question Proofs.Hash.noiseAt_eq J.listed.2.2.2 p lt x y

theorem formed : F.kernel.Formed := have f := J.formed.1; ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7, f.8⟩
theorem sameIndexed (p) : SameIndexed J.parameters F.kernel p () := ⟨F.sameBatch, F.formed, F.arrays_eq p, (Judges.sameIndexed J p).index⟩
theorem index_eq (p) : F.iop.index p = some (kernelIndex F.kernel () F.indexFrame) := byKernel% F.index

theorem batchMatches (p : J.iop.BatchLayout) (tag) : F.iop.held.BatchMatches (p, tag) (F.tagged.batch ((), tag)) outcomeOf where
  configuration := by
    show F.description.take F.description.length ++ tag.1 ++ F.description.drop F.description.length = (F.describe p).1 ++ tag.1 ++ ([] ++ []) ++ (F.describe p).2
    simp [F.same p]
  rounds string options data data' := (F.sameIndexed p).held_rounds _ (F.index_eq p) tag _ string data.1 data'.1
  holds second held _ lt mask _ x y := (F.sameBatch.clientAccepts_iff (KL.Final.Judge.Proof.sizes (src J)).1 (F.clientArrays_eq p lt x y) second held mask).symm
  verdict second held slot _ mask := (F.sameBatch.readVerdict_eq (F.bitsReadArrays_eq p slot) second held mask).symm

theorem outers (p : J.iop.BatchLayout) : F.iop.Outers p () F.tagged F.outer :=
  outers_kernel (P := F.iop) (S := F.kernel) F.formed outcomeOf (F.index_eq p) rfl F.weightsSide F.safeguardSide
    ⟨congrArg (·.index) F.ew.symm, fun u => (congrArg (Encoding.Keyed · _ _ _ _ _) F.ew).mp u⟩ ⟨congrArg (·.index) F.es.symm, fun u => (congrArg (Encoding.Keyed · _ _ _ _ _) F.es).mp u⟩
    (F.batchMatches p) (fun tag _ point => (F.sameIndexed p).rounds_eq _ tag point) ((F.sameIndexed p).take_iff (P := F.iop) rfl)

theorem apart_iff (one : F.indices.map (·.label) = [F.indexFrame]) : F.iop.IndicesApart ↔
    ((∀ g, F.kernel.hasIndex g) → F.onceFrame false ≠ F.onceFrame true) ∧ ∀ g, F.kernel.hasIndex g → F.onceFrame g ≠ F.indexFrame :=
  Iop.apart_iff ((congrArg (·.index.map (·.label)) F.ew.symm).trans F.weightsSide.frame) ((congrArg (·.index.map (·.label)) F.es.symm).trans F.safeguardSide.frame) one

variable (h : Hash)

theorem check_iff (C : Commitment × Commitment) (x y) (proof : F.iop.Proof) : (F.bitCheck.check C x y (F.proofOf proof)).evaluate h = true ↔
    (F.iop.verify C.1 x y proof).evaluate h = true ∧ proof.2.2.safeguardCommitment = C.2 :=
  (F.outers proof.1).bitCheckTest_iff h C x y proof.2.1 proof.2.2

theorem read_eq (C) (proof : F.iop.Proof) (evidence) : (F.bitCheck.read C (F.bitCheck.shared (F.proofOf proof)) evidence).evaluate h =
    fun slot => ((F.iop.readOpenings C proof evidence).evaluate h slot).map ((), ·) :=
  (F.outers proof.1).bitCheckRead_eq h C proof.2.1 proof.2.2 evidence []

theorem readSome_eq (C) (proof : F.iop.Proof) (evidence) : (((F.outer.bitCheckSome false).underRule endRule).read C (F.bitCheck.shared (F.proofOf proof)) evidence).evaluate h =
    fun slot => ((F.iop.readOpenings C proof evidence false).evaluate h slot).map ((), ·) :=
  byKernel% ((F.outers proof.1).bitCheckSomeRead_eq h C proof.2.1 proof.2.2 evidence [])

open Classical in
theorem published_eq (c files) : let S := F.kernel; (F.iop.checkPublished c files).evaluate h = (decide (files.Suit F.iop) && (FlashProve.Compiler.Check.at (ruledHash h)
    (S.takeOnce F.onceFrame false files.weights.key.src >>= fun _ => S.takeOnce F.onceFrame true files.safeguard.key.src >>= fun _ => liftM (FlashProve.Compiler.drawString F.protocols.randomString) >>= fun string =>
      KL.Paths.Once.whole F.protocols.model F.protocols.modelLink (S.onceKey false files.weights.key.src) string c.1 files.weights.commitString files.weights.link files.weights.copy >>= fun _ =>
      KL.Paths.Once.whole (F.protocols.safeguard.get rfl) F.protocols.safeguardLink (S.onceKey true files.safeguard.key.src) string c.2 files.safeguard.commitString files.safeguard.link files.safeguard.copy >>= fun _ => pure ())).isSome) :=
  HolographicProtocol.published_eq (P := F.iop) ((congrArg (Encoding.Side · _ _ _ _ _) F.ew).mp F.weightsSide.enc) ((congrArg (Encoding.Side · _ _ _ _ _) F.es).mp F.safeguardSide.enc) c files

theorem commit_eq (w : J.iop.Weights) {padding : Padding} {τ : List ℕ → Scalar} (salts : Salts)
    (tails : ∀ r, ∀ k < J.contents.schedules.model.tail, padding (stringAt J.iop.randomString h) r k = τ [k, r]) :
    (F.iop.commit w (padding, salts)).evaluate h = ((F.protocols.model.commit F.protocols.randomString (weightsOf J w) (τ, salts)).underRule endRule).evaluate h :=
  Eq.trans (b := (commitOf F.weights false J.iop.randomString w (padding, salts)).evaluate h) (byKernel% (Eq.refl ((F.iop.commit w (padding, salts)).evaluate h))) <|
  commitOf_eq F.weightsSide.shaped (system_encodes (S := F.kernel.model) (KL.Guarded.sides F.passes).1 rfl F.weights_eq _ _ rfl (fun r _ => tails r) salts)

theorem commitSafeguard_eq (g : J.iop.Safeguard) {padding : Padding} {τ : List ℕ → Scalar} {rest : List Bytes → List ℕ → Scalar} (salts : Salts)
    (tails : ∀ r, ∀ k < J.contents.schedules.guard.tail, padding (stringAt J.iop.randomString h) r k = τ [k, r])
    (spare : ∀ r k, padding (stringAt J.iop.randomString h) r (J.contents.schedules.guard.tail + k) = rest (stringAt J.iop.randomString h) [k, r]) :
    (F.iop.commitSafeguard g (padding, salts)).evaluate h =
      (((F.protocols.safeguard.get rfl).commit F.protocols.randomString (safeguardOf J g) ((τ, rest), salts)).underRule endRule).evaluate h :=
  Eq.trans (b := (commitOf F.safeguard true J.iop.randomString g (padding, salts)).evaluate h) (byKernel% (Eq.refl ((F.iop.commitSafeguard g (padding, salts)).evaluate h))) <|
  commitOf_eq F.safeguardSide.shaped (safeguard_encodes F.passes rfl F.safeguard_eq _ _ rfl (fun r _ => tails r) (fun r _ _ k _ => spare r k) salts)

end Frames

theorem outers (p) : J.iop.Outers p () _ (src J).outer := (ownFrames J).outers p

end Proofs.Judges
