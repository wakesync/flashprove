-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Executable.Lemmas
import Proofs.Extra.JudgesWas
import Proofs.Judges.Meaning
import Proofs.Judges.Protocol

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Judges
open Statements
variable (J : Judge)

theorem answers_of (raw : RawVerifierDescription) (p : J.iop.BatchLayout) {C : Commitment} {f : ProofStrings} {tag : KL.Tag} {run} (t : Picked.Taken (src J).outer () tag (Quick.Run.L raw.indexCommitments)) :
    let bytes (l : Bytes) : ByteArray := ⟨l.toArray⟩
    @KL.Final.Judge.OnceAnswers (src J) ⟨false⟩ tag raw.indexCommitments (C, f.safeguardCommitment) ⟨bytes f.weights.commitString, bytes f.weights.copy, bytes f.batch, bytes f.safeguard.commitString, bytes f.safeguard.copy⟩
      (f.weights.link.map bytes, f.safeguard.link.map bytes) run → KL.Klv.byCalls J.contents.schedules.allows run = J.iop.decisions C (raw.proof p f) := by
  intro bytes k
  have back : Quick.Run.L ∘ bytes = id := rfl
  have m := outers J p
  have one (x : KL.Klv.Client) evidence : (run [x] evidence).1.getD 0 false = true ↔
      (J.iop.verify C x.1 x.2.1 (raw.proof p { f with slotString := Quick.Run.L x.2.2 })).evaluate blake2bHash = true := by
    have u := (k [x] evidence).1
    simp only [KL.Final.Links.files, Option.map_map, back, Option.map_id, id] at u
    rw [u, Proofs.Hash.blake2bHash_eq]
    have := m.bitCheckTest_iff FlashProve.blake2b (C, f.safeguardCommitment) x.1 x.2.1 (raw.key p) (raw.proof p { f with slotString := Quick.Run.L x.2.2 }).2.2
    erw [(Picked.raw_src raw m t).2] at this
    rw [List.map_singleton, List.getD_cons_zero]
    unfold KL.Final.Judge.onceBitCheck
    generalize (src J).outer = Y at this ⊢
    exact this.trans (and_iff_left rfl)
  have two clients (x : ByteArray) slot : (run clients [x]).2.bind (·.lookup slot) =
      (J.iop.readOpenings (C, f.safeguardCommitment) (raw.proof p f) [Quick.Run.L x] false).evaluate blake2bHash slot := by
    have u := (k clients [x]).2
    simp only [KL.Final.Links.files, Option.map_map, back, Option.map_id, id] at u
    have r := Picked.raw_reads raw m t FlashProve.blake2b (C, f.safeguardCommitment) f [Quick.Run.L x]
    rw [Proofs.Hash.blake2bHash_eq]
    refine Option.map_injective (Prod.mk_right_injective ()) ((congrFun u slot).trans ?_)
    unfold KL.Final.Judge.onceBitCheck KL.Final.Judge.onceBitCheckSome
    generalize (src J).outer = Y at r ⊢
    exact congrFun r.2 slot
  have allows x : J.iop.Allows p x ↔ J.contents.schedules.allows x := allows_parametersOf ..
  funext requests bySlot
  rw [Picked.decisions_eq, KL.Klv.byCalls]
  refine Prod.ext (List.map_congr_left fun x _ => Bool.eq_iff_iff.2 ?_) (List.map_congr_left fun x _ => Bool.eq_iff_iff.2 ?_)
  · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, one, two, and_assoc]
    exact and_congr_left' ⟨fun a => ⟨fun z => (by rw [z] at a; cases a), (allows _).2 a⟩, fun a => (allows _).1 a.2⟩
  · rw [decide_eq_true_iff, decide_eq_true_iff, two]; rfl

end Proofs.Judges
