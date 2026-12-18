-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Iop.Restricted
import Proofs.Iop.Soundness

/-! Soundness for many proofs, when the verifier takes all rooms or only one. -/

attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer
noncomputable section
open scoped ENNReal
namespace Proofs.Iop
open Statements Proofs.Games
open KL.Final.OnRequests.Proof (Both BothIn withinRooms manyRooms)
open VerifiableInference (SoundAdaptiveAtEachWith VerdictsSoundAdaptiveAtEach)
variable (files : ParsedVerifierDescription) (sets : Finset (Fin (files.last + 1)))

/-- The claim of `files.iopFor sets`, with the verifier of `files.iop` at the placements `into a`. -/
def through {A : Type} (into : A → files.iop.BatchLayout) : HolographicProtocol :=
  let P := files.iop
  { P with
    ValidOutput := (files.iopFor sets).ValidOutput, BatchLayout := A
    maxBatchSize a := P.maxBatchSize (into a), describe a := P.describe (into a), indexOf a := P.indexOf (into a), Admitted a := P.Admitted (into a), Allows a := P.Allows (into a)
    bits a := P.bits (into a), bitsAt a := P.bitsAt (into a), onlineBatch a := P.onlineBatch (into a)
    maskLength a := P.maskLength (into a), acceptsSlot a := P.acceptsSlot (into a), readBits a := P.readBits (into a) }

section
variable {A : Type} (into : A → files.iop.BatchLayout)

theorem verify_through (C x y a f) : (through files sets into).verify C x y (a, f) = files.iop.verify C x y (into a, f) := rfl
theorem readEvidence_through (C a f e all) : (through files sets into).readOpenings C (a, f) e all = files.iop.readOpenings C (into a, f) e all := rfl

variable {files sets into}

theorem promptsAt_outside {p : files.iop.BatchLayout} (m : p.1 ∉ sets) (h c r f) : promptsAt (files.iopFor sets) h c r (p, f) = [] :=
  List.filter_eq_nil_iff.2 fun x _ => Bool.eq_false_iff.1 (verify_outside files f m h c x r.output)

theorem promptsAt_inside {p : files.iop.BatchLayout} (m : p.1 ∈ sets) {a} (e : into a = p) (h c r f) :
    promptsAt (files.iopFor sets) h c r (p, f) = promptsAt (through files sets into) h c r (a, f) := by
  subst e
  exact List.filter_congr fun x _ => congrArg (·.evaluate h) ((verify_inside files f m c x r.output).trans (verify_through ..).symm)

variable (back : files.iop.BatchLayout → A) (inv : ∀ p, p.1 ∈ sets → into (back p) = p)
include inv

theorem soundForMany_through {E : Commitment → Trace → Option files.iop.Weights} {ε} (s : SoundForManyWith (through files sets into) E ε) :
    SoundForManyWith (files.iopFor sets) E ε := by
  refine soundForManyWith_iff_rare.2 ((soundForManyWith_iff_rare.1 s).mono (fun m => (m.1, back m.2.1, m.2.2))
    (fun m r => if m.2.1.1 ∈ sets then r else []) ?_ ?_)
  · rintro h c ⟨r, p, f⟩
    by_cases m : p.1 ∈ sets
    · exact (promptsAt_inside m (inv p m) ..).trans (if_pos m).symm
    · exact (promptsAt_outside m ..).trans (if_neg m).symm
  · rintro h c log ⟨r, p, f⟩ ⟨x, yes, bad⟩
    by_cases m : p.1 ∈ sets
    · exact ⟨x, promptsAt_inside m (inv p m) h c r f ▸ yes, bad⟩
    · exact (List.ne_nil_of_mem yes (promptsAt_outside m h c r f)).elim

theorem onRequests_through {E : Commitment → Trace → Option files.iop.Weights} {E' : Commitment → Trace → Option files.iop.Safeguard} {ε}
    (s : SoundOnRequests (through files sets into) E E' ε) : SoundOnRequests (files.iopFor sets) E E' ε := by
  have within {p : files.iop.BatchLayout} (m : p.1 ∈ sets) (h c r f b) : bothAt (files.iopFor sets) h c r (p, f) b = bothAt (through files sets into) h c r (back p, f) b := by
    have read : (files.iopFor sets).readOpenings c (p, f) [b.opening] false = (through files sets into).readOpenings c (back p, f) [b.opening] false :=
      (readEvidence_inside files f m c _).trans (Eq.trans (by rw [inv p m]) (readEvidence_through ..).symm)
    exact Prod.ext (if_congr .rfl (promptsAt_inside m (inv p m) ..) rfl) (by rw [bothAt, read]; rfl)
  have outside {p : files.iop.BatchLayout} (m : p.1 ∉ sets) (h c r f b) : bothAt (files.iopFor sets) h c r (p, f) b = ([], false) :=
    Prod.ext (ite_eq_right_iff.2 fun _ => promptsAt_outside m ..) (by rw [bothAt, readEvidence_outside files f m]; rfl)
  refine soundOnRequests_iff_rare.2 ((soundOnRequests_iff_rare.1 s).mono (fun m => (m.1, (back m.2.1.1, m.2.1.2), m.2.2))
    (fun m r => if m.2.1.1.1 ∈ sets then r else ([], false)) ?_ ?_)
  · rintro h c ⟨r, ⟨p, f⟩, e⟩
    by_cases m : p.1 ∈ sets
    · exact (within m ..).trans (if_pos m).symm
    · exact (outside m ..).trans (if_neg m).symm
  · rintro h c log ⟨r, ⟨p, f⟩, e⟩ ⟨told, slot, x, yes, bad⟩
    by_cases m : p.1 ∈ sets
    · refine ⟨within m h c r f e ▸ told, slot, x, within m h c r f e ▸ yes, ?_⟩
      exact fun ⟨w, a, g, b, valid, right⟩ => bad ⟨w, a, g, b, valid, right.trans (congrArg (files.iop.bits · w g x r.output) (inv p m))⟩
    · cases (congrArg (·.2) (outside m h c r f e)).symm.trans told

end

variable [files.Wide]

/-- Both games for many proofs, with the implementation's extractors. -/
def SoundForSets (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  SoundForManyWith (files.iopFor sets) files.extractor ε ∧ SoundOnRequests (files.iopFor sets) files.extractor files.safeguardExtractor ε

variable (O : files.OutputsAgree) (V : files.VerdictsAgree)

include O V in
theorem soundForAll {ε prover} (src : SoundAdaptiveAtEachWith (files.rooms.onceSystem prover) files.rooms.extractor files.rooms.ValidOutput anyPrompts ε)
    (src' : VerdictsSoundAdaptiveAtEach files.rooms.onceBitCheckSome anyPrompts files.rooms.extractor files.rooms.safeguardExtractor (BothIn files.rooms) ε) :
    SoundForSets files .univ ε := by
  have valid w x y (v : files.rooms.ValidOutput w x y) : (through files .univ id).ValidOutput (files.weightsOf w) x y :=
    ⟨(files.valid_of O w x y).2 v, v.1.imp fun i well => ⟨Finset.mem_univ i, (O.wellFormed_room i x y).2 well⟩⟩
  refine ⟨soundForMany_through (into := id) id (fun _ _ => rfl) ?_, onRequests_through (into := id) id (fun _ _ => rfl) ?_⟩
  · exact soundForManyWith_of_lifts (P := through files .univ id) (S := files.rooms.onceSystem prover) files.srcProof files.verify_eq files.lifts valid src
  · have A := files.bitCheckSomeAgrees
    exact soundOnRequests_of_lifts (P := through files .univ id) (bitCheck := files.rooms.onceBitCheckSome) (f := fun π => files.srcProof π) (ev := id) (tag := fun p v => (files.placementEquiv p, v))
      ⟨A.check, A.slot, A.read, A.injective⟩ files.safeguardEquiv files.lifts (fun p x y yes w g v k => ⟨valid w x y k.1, (files.isReading_of_accepted V p x y yes w g v).1 k.2⟩) src'

/-- All rooms have the same secrets. -/
def weightsAt (i) : files.rooms.Weights ≃ (files.rooms.setup i).Weights :=
  have k := (files.rooms.alike i).secrets (files.rooms.settings i) false false
  ⟨(·.at i), fun w => ⟨w.1, (congrArg (KL.clip · _) k.1.1.symm).trans w.2.1, (congrFun k.2.1 _).mp w.2.2⟩, fun _ => rfl, fun _ => rfl⟩

def safeguardAt (i) : files.iop.Safeguard ≃ (files.rooms.setup i).Safeguard :=
  have k := (files.rooms.alike i).secrets (files.rooms.settings i) false false
  files.safeguardEquiv.trans ⟨(·.at i), fun g => ⟨g.1, (congrArg (KL.clip · _) k.1.2.symm).trans g.2.1, (congrFun k.2.2 _).mp g.2.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem extractors_at (i) : pull (weightsAt files i) (files.rooms.setup i).extractor = files.rooms.extractor ∧
    pull (safeguardAt files i) (files.rooms.setup i).safeguardExtractor = files.safeguardExtractor := by
  have k := KL.Final.Rooms.Proof.finds files.rooms i
  exact ⟨funext₂ fun c log => (congrArg (Option.map _) (k c log).1).trans ((Option.map_map ..).trans Option.map_id'),
    funext₂ fun c log => (congrArg (Option.map _) (k c log).2).trans (Option.map_map ..)⟩

theorem lifts_at (i) : Lifts files.extractor (fun v => files.weightsOf ((weightsAt files i).symm v)) (files.rooms.setup i).extractor :=
  fun c log v found => files.lifts c log _ ((extractors_at files i).1 ▸ lifts_pull (weightsAt files i) _ c log v found)

include O V in
theorem soundForOne (i) {ε prover} : let S := files.rooms.setup i
    SoundAdaptiveAtEachWith (S.onceSystem prover) S.extractor S.ValidOutput anyPrompts ε →
      VerdictsSoundAdaptiveAtEach S.onceBitCheckSome anyPrompts S.extractor S.safeguardExtractor (Both S) ε → SoundForSets files {i} ε := by
  intro S src src'
  obtain ⟨places⟩ := (KL.Final.Proof.facts S).2.1
  let into (p : (files.parameters i).BatchLayout) : files.iop.BatchLayout := ⟨i, p⟩
  have : ∀ p : files.iop.BatchLayout, ∃ a, p.1 ∈ ({i} : Finset _) → into a = p := by
    rintro ⟨j, p⟩
    by_cases e : j = i
    · subst e; exact ⟨p, fun _ => rfl⟩
    · exact ⟨(files.placeEquiv i).symm places, fun m => (e (Finset.mem_singleton.1 m)).elim⟩
  choose back inv using this
  let f (π : (through files {i} into).Proof) : S.KeyedProof := files.iop.outerProof (files.placeEquiv i π.1) (into π.1, π.2)
  rw [SoundForSets, ← (extractors_at files i).2]
  have valid w x y (v : S.ValidOutput w x y) : (through files {i} into).ValidOutput (files.weightsOf ((weightsAt files i).symm w)) x y :=
    have ⟨well, valid⟩ := (O.validOutput_room (files.arrayOf_weightsOf ((weightsAt files i).symm w)).symm i x y).1 v
    ⟨valid, i, Finset.mem_singleton_self i, (O.wellFormed_room i x y).2 well⟩
  refine ⟨soundForMany_through back inv ?_, onRequests_through back inv ?_⟩
  · exact soundForManyWith_of_lifts (P := through files {i} into) (S := S.onceSystem prover) f
      (fun h c x y π => files.verify_eq_room h c x y (into π.1) π.2.1 π.2.2) (lifts_at files i) valid src
  · exact soundOnRequests_of_lifts (P := through files {i} into) (bitCheck := S.onceBitCheckSome) (f := f) (ev := id) (tag := fun p v => (files.placeEquiv i p, v))
      ⟨fun h c x y π => files.bitCheckTest_iff_room h c x y (into π.1) π.2.1 π.2.2, fun _ => (congrFun number_eq_old _).symm,
        fun h c π e => congrFun ((files.outers_room (into π.1)).bitCheckSomeRead_eq h c π.2.1 π.2.2 e []), fun _ => Prod.mk_right_injective _⟩
      (safeguardAt files i) (lifts_at files i)
      (fun p x y ⟨_, _, π, yes⟩ w g v k => ⟨valid w x y k.1, (V.isVerdict (into p) _ g _ _ (files.arrayOf_weightsOf ((weightsAt files i).symm w)).symm rfl x y (files.valid_of_verify (proof := (into p, π)) yes).2 v).1 k.2⟩) src'

def idle (S : KL.Final.Setup) : S.KeyedProver :=
  (.done (fun _ => 0, fun _ => []), fun _ _ _ _ => .done (IndexKey.proof {} (KL.Final.Proof.facts S).2.1.some .empty))

open Classical KL KL.Klv KL.Bridge in
include O V in
theorem soundForSets (which : sets = .univ ∨ sets.card = 1) :
    SoundForSets files sets (if ∀ i ∈ sets, files.HasSmallError i then reducedError else soundnessErrorForMany) := by
  rw [reducedError_eq, soundnessErrorForMany_eq]
  obtain rfl | one := which <;> split_ifs with small
  · have count := KL.Final.Rooms.Proof.countedBy files.rooms fun i => small i (Finset.mem_univ i)
    have k := KL.Final.Rooms.Once.Proof.all files.rooms files.roomsFormedOnce id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (KL.Final.Once.Proof.watched (KL.Final.Rooms.Once.Proof.kin _ files.roomsFormedOnce)
      count (fun c _ => c) id anyPrompts_length)
    exact soundForAll files O V (prover := files.idleRoomsProver)
      ((many_ruled (A := KL.Final.Rooms.Once.Proof.unruled files.rooms files.idleRoomsProver) FlashProve.Compiler.endRule_rare (k.1 files.idleRoomsProver _ _ _ _ fun _ _ _ _ _ => rfl)).fromOne fun _ _ => KL.Final.Keyed.Proof.atCount le_rfl)
      ((withinRooms anyPrompts_length _ files.roomsFormedOnce count).fromOne fun _ _ => KL.Final.Keyed.Proof.atCount le_rfl)
  · exact soundForAll files O V (KL.Final.Rooms.Once.soundnessForManyProofs _ files.roomsFormedOnce files.idleRoomsProver _ anyPrompts_length).1 (manyRooms anyPrompts_length _ files.roomsFormedOnce)
  all_goals obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 one
  · obtain ⟨_, kept, counted⟩ := small i (Finset.mem_singleton_self i)
    have count := (credited_ok (before_ok (KL.Final.Proof.ahead_eq _ ▸ kept :)).1).1
    exact soundForOne files O V i (((KL.Final.Once.Proof.within (files.rooms.setup i) (files.formedOnce i) anyPrompts_length count).1 (idle _)).fromOne fun _ _ => KL.Final.Keyed.Proof.atCount counted)
      ((KL.Final.OnRequests.Proof.within anyPrompts_length (files.rooms.setup i) (files.formedOnce i) count).fromOne fun _ _ => KL.Final.Keyed.Proof.atCount counted)
  · exact soundForOne files O V i (KL.Final.Once.soundnessForManyProofs _ (files.formedOnce i) (idle _) _ anyPrompts_length).1 (KL.Final.OnRequests.Proof.many anyPrompts_length _ (files.formedOnce i))

end Proofs.Iop
