-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClosedTwinRun.lean: the check of a twin on programs that are given as a term, with a key that holds only the stamp. -/
import KL.BondOnceMain
namespace KL.Bond
open KL.Klv KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
variable (K : Kept) (stamp : ByteArray)
def underStamp : Option Kept := (K.sealedOnce (L stamp) []).filter fun _ => stamp.size = K.papers.model.stampLength ∧ Entry.stampPasses K.papers.kinds K.papers.model K.model stamp
/-- **The program.** -/
def verifyClosed (log : Bool) (root own : Commitment) (x : Cards.Rooted.Files) : Bool := (underStamp K stamp).any fun k =>
  let said := k.run log own root x.shared none (some x.later) [x.client] x.evidence
  said.1.headD false && (said.2.bind (·.lookup (number (((L x.client.2.2).drop 1).take 4)))).isSome
variable {K stamp}
attribute [local irreducible] readKept blake Kept.run in
/-- klo on the sealed file runs it. -/
theorem onKept_closed {a b} (read : readKept a = some K) (seals : sealing (blake false a) a stamp = some b) (log root own x) :
    onKept false log root own x (blake false b) b = verifyClosed K stamp log root own x := by
  obtain ⟨_, r, size, k, s, yes, back, -⟩ := sealing_some seals
  cases read.symm.trans r
  rw [verifyClosed, underStamp, show K.sealedOnce _ _ = _ from s, Option.filter_some, if_pos (decide_eq_true ⟨size, yes⟩), onKept, if_pos rfl, back]; rfl
theorem closed_eq {R : Root} {T Y A k} (ahead : R.ahead T Y false () = some A) (s : underStamp (keptOf (R.on T false) A) stamp = some k) {tag : Tag}
    (named : T.model.part.near.isSome → tag.1 = (L stamp).take 64) : let z := (tag, (L stamp).drop 64)
    Check.at (hashBy true) ((R.system T false).takeOnce (fun _ => T.model.indexFrame) false z) = some () ∧ ∀ U proof log root own x,
      verifyClosed (keptOf (R.on T false) A) stamp log root own x = (R.checkOnce T Y false U proof root own (x.given false root own, z)).evaluate blake2b := by
  intro z
  have h := (before_ok ahead).1
  obtain ⟨u, yes⟩ := Option.filter_eq_some_iff.1 s
  have taken : Check.at (hashBy true) ((R.system T false).takeOnce (fun _ => T.model.indexFrame) false z) = some () := by
    unfold Guarded.takeOnce; split; swap; · rfl
    rename_i near
    simp only [Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at u
    obtain ⟨-, ⟨_, _⟩, u, -⟩ := u
    exact stamp_taken (T := R.on T false) (h := T.model) (A := A.model false) (show Fits _ (R.system T false).model _ _ from fits.2.1) ((prepared_safe (M := R.meaning T false) h).2.2.1 false false) near u (named near) (of_decide_eq_true yes).2
  refine ⟨taken, fun U proof log root own x => ?_⟩
  simp only [verifyClosed, s, Option.any_some, Root.checkOnce, Root.bitCheckOnce]
  rw [Option.isSome_of_mem ahead]
  refine sealed_passes (M := R.meaning T false) h u U proof (key := (R.system T false).onceKey false) taken ?_ log _ _ x.shared x.later x.client x.evidence
  unfold Guarded.onceKey; exact ite_congr rfl (fun near => by rw [named near]; rfl) fun _ => rfl
end KL.Bond
