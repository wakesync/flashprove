-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRideServe.lean: a setup's service that shows roots serves as before, and twin and bond pass their checks. -/
import KL.FinalRide
import KL.RideServe
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
variable {setup : Setup} {provider : Provider setup} {guard : Bool} (t : Tied provider guard)
theorem Proof.release_eq {A B} {u : Iop.Scheme ℕ A} {v : Iop.Scheme ℕ B} {q : u.Prover} {q' : v.Prover} {L L' s s'} (σ) (laid : L = L')
    (k : (u.word, u.copy, u.copies, u.answerLength, u.indexLength) = (v.word, v.copy, v.copies, v.answerLength, v.indexLength) ∧ u.encode s q.secret q.randomness = v.encode s' q'.secret q'.randomness ∧
      u.answer s q.secret q.randomness = v.answer s' q'.secret q'.randomness ∧ q.copy s = q'.copy s' ∧ q.attempt s = q'.attempt s') : (u.dress L).salted.release s ((q.dress L).salted σ) = (v.dress L').salted.release s' ((q'.dress L').salted σ) := by
  subst laid; simp only [Prod.mk.injEq] at k
  unfold Committed.release Committed.sealLeaf Committed.sealShape Committed.point Committed.commitment Committed.fileHashes Committed.Prover.salted Iop.Scheme.Prover.dress Iop.Scheme.dress
  simp only [k]
theorem Proof.anyMeaning (B : Papers) (M M' : Meaning) (U U' f f') : let P (M U f) := (Iop.Family.at (T := (B.guarded M).kinds U f) (B.guarded M).strings ()).laidOut (Iop.FamilyLayout.at (T := (B.guarded M).kinds U f) (B.guarded M).strings (B.guarded M).spun ())
    @Protocol.checkClient _ _ _ (P M U f) = @Protocol.checkClient _ _ _ (P M' U' f') ∧ @Protocol.bitCheck _ _ _ (P M U f) = @Protocol.bitCheck _ _ _ (P M' U' f') := by
  intro P
  have part {A A'} {u : Committed ℕ A} {v : Committed ℕ A'} (k : (u.frame, u.configuration, u.publicFiles, u.label, u.sampleLabel, u.sampleFrame, u.sealName, u.sealShape, u.anchor, u.copy, u.copies, u.indexLength, u.valuesLength) =
      (v.frame, v.configuration, v.publicFiles, v.label, v.sampleLabel, v.sampleFrame, v.sealName, v.sealShape, v.anchor, v.copy, v.copies, v.indexLength, v.valuesLength) ∧ u.rounds = v.rounds ∧ u.linked = v.linked) : u.check = v.check := by
    simp only [Prod.mk.injEq] at k; unfold Committed.check Committed.keep Committed.unseal Committed.point Committed.commitment Committed.fileHashes; simp only [k]
  have free {α cfg} {out : _ → _ → α} (G : Ground p128) (F F') (ms) : verifier cfg { G with Format := F } out ms = verifier cfg { G with Format := F' } out ms := by
    induction ms with
    | nil => rfl
    | cons m _ ih => funext z σ ρ; simp only [verifier, ih]; rfl
  have once (S : System p128) (F F' : List Bytes → Rows → Prop) {D D' : List Bytes → _} (e : D = D') {L name} : (Iop.Scheme.dress { S.scheme with copy := name, offline s c := System.proofOnce { S with Format := F s, onceData := D s } (S.offline c) } L).rounds =
      (Iop.Scheme.dress { S.scheme with copy := name, offline s c := System.proofOnce { S with Format := F' s, onceData := D' s } (S.offline c) } L).rounds := by
    subst e; refine congrArg (fun o => (Iop.Scheme.dress { S.scheme with copy := name, offline := o } L).rounds) ?_
    funext s c _ _; exact congrFun₃ (free S.toGround _ _ _) ..
  have feed s : (B.guarded M).feed s = (B.guarded M').feed s := make_congr (fun _ _ => rfl) _
  replace feed s := congrFun (feed s)
  have batch : (P M U f).checkBatch = (P M' U' f').checkBatch := by
    have a : ((B.guarded M).model.scheme.dress (B.guarded M).model.schemeLayout).salted.check = ((B.guarded M').model.scheme.dress (B.guarded M').model.schemeLayout).salted.check := part ⟨rfl, once (B.guarded M).model (fun _ => M.Format) (fun _ => M'.Format) rfl, rfl⟩
    have b : ((B.guarded M).indexScheme.dress (B.guarded M).guardLayout).salted.check = ((B.guarded M').indexScheme.dress (B.guarded M').guardLayout).salted.check :=
      part ⟨rfl, once (name := (B.guarded M).indexScheme.copy) (B.guarded M).safe (fun s => ((B.guarded M).at s).Shaped) (fun s => ((B.guarded M').at s).Shaped) (funext (feed · _)), rfl⟩
    have c : (P M U f).rounds = (P M' U' f').rounds := funext₃ fun s o u => funext fun v => congrArg (fun x : Iop.Verifier ℕ _ => x.dress ((B.guarded M).batchLayout (Iop.isSecond o)) 0 0 0)
      ((congrFun₃ (free (B.guarded M).toGround M.Format M'.Format _) ..).trans (congrArg (fun D => Guarded.proofBatch { B.guarded M' with batchData := D } () _ u.1 v.1) (funext fun _ => feed s _)))
    unfold Protocol.checkBatch; rw [c]; funext x y z
    exact bind_congr fun s => congrArg₂ (bind (m := Check)) (congrFun₃ (congrFun₂ a s x.1) ..) (funext fun _ => congrArg₂ (bind (m := Check)) (congrFun₃ (congrFun₂ b s x.2) ..) rfl)
  unfold Protocol.checkClient Protocol.bitCheck; rw [batch]; exact ⟨rfl, rfl⟩
end KL.Final
