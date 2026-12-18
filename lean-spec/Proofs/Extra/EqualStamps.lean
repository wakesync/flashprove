-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceHonest
import Proofs.Keyed.Side

/-! A key in one string, behind the program's tests. -/

namespace Proofs.Extra.EqualStamps
open Statements KL.Klv
def keyIn (keyBytes : ByteArray) : IndexKey := ⟨keyBytes.toList.take 32, keyBytes.toList.drop 64⟩
open Quick.Run (L)

def tagIn (stamp : ByteArray) : KL.Tag := ⟨(L stamp).takeD 64 0, List.takeD_length ..⟩

theorem keyIn_src {h : Half} {A link stamp x} (size : stamp.size = h.stampLength) (s : h.sealed A link (L stamp) = some x) :
    (keyIn stamp).src = (tagIn stamp, (L stamp).drop 64) ∧ (h.part.near = none → keyIn stamp = {}) := by
  have long : (L stamp).length = h.stampLength := size ▸ by simp [L]
  unfold keyIn tagIn; rw [KL.Bridge.Tie.toList_eq]
  generalize L stamp = l at *
  unfold Half.sealed at s; unfold Half.stampLength at long
  cases e : h.part.near <;> rw [e] at s long
  · obtain rfl := List.length_eq_zero_iff.1 long
    exact ⟨rfl, fun _ => rfl⟩
  have named := (Option.ite_none_right_eq_some.1 s).1.2
  rw [Option.elim_some] at long
  have id : l.take 32 = sealId h.indexFrame (l.drop 64) := by
    rw [← List.take_left' (l₂ := ((l.drop 64).drop 32).take 32) (sealId_length h.indexFrame (l.drop 64)), ← named, List.take_take]; rfl
  refine ⟨Prod.ext (Subtype.ext ?_) (if_pos (by simp; omega)), nofun⟩
  show (l.take 32 ++ ((l.drop 64).drop 32).take 32).takeD 64 0 = l.takeD 64 0
  rw [id, ← named, List.takeD_eq_take _ (by simp; omega), List.takeD_eq_take _ (by omega), List.take_take, min_self]

end Proofs.Extra.EqualStamps

namespace KL.Bond.Equal
open KL.Main KL.Klv KL.Bridge KL.Hash KL.Paths FlashProve FlashProve.Compiler VerifiableInference Proofs.Extra.EqualStamps
open Quick.Run (L)
/-- The implementation's onSealed_eq, with the tag named. -/
theorem onSealed_at {R : Root} {T Y K a stamp b} (ahead : R.ahead T Y false () = some K) (read : readKept a = some (keptOf (R.on T false) K)) (seals : sealing (blake false a) a stamp = some b) (U proof log root own x) :
    ((keyIn stamp).src = (tagIn stamp, (L stamp).drop 64) ∧ (T.model.part.near = none → keyIn stamp = {})) ∧
      onKept false log root own x (blake false b) b = (R.checkOnce T Y false U proof root own (x.given false root own, tagIn stamp, (L stamp).drop 64)).evaluate blake2b := by
  obtain ⟨_, r, size, k, s, yes, back, -⟩ := sealing_some seals
  cases read.symm.trans r
  have h := (before_ok ahead).1
  have named (near : T.model.part.near.isSome) : (tagIn stamp).1 = (L stamp).take 64 := by
    obtain ⟨_, near⟩ := Option.isSome_iff_exists.1 near
    refine List.takeD_eq_take _ ?_
    rw [show (L stamp).length = stamp.size by simp [L], size, Half.stampLength, show (keptOf (R.on T false) K).papers.model.part.near = _ from near, Option.elim_some]; omega
  have s' := s
  simp only [Option.mem_def, Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at s'
  obtain ⟨-, ⟨_, _⟩, s', -⟩ := s'
  refine ⟨keyIn_src (h := (keptOf (R.on T false) K).papers.model) size s', ?_⟩
  simp only [onKept, if_true, back, Option.any_some, Root.checkOnce, Root.bitCheckOnce]
  rw [Option.isSome_of_mem ahead]
  refine sealed_passes (M := R.meaning T false) h s U proof (take := (R.system T false).takeOnce (fun _ => T.model.indexFrame) false) (key := (R.system T false).onceKey false) (z := (tagIn stamp, (L stamp).drop 64)) ?_ ?_ log _ _ x.shared x.later x.client x.evidence
  · unfold Guarded.takeOnce; split; swap; · rfl
    rename_i near
    exact stamp_taken (T := R.on T false) (h := T.model) (A := K.model false) (show Fits _ (R.system T false).model _ _ from fits.2.1) ((prepared_safe (M := R.meaning T false) h).2.2.1 false false) near s' (named near) yes
  · unfold Guarded.onceKey; exact ite_congr rfl (fun near => by rw [named near]; rfl) fun _ => rfl
open HashCore.F128 in
/-- The implementation's stamp_honest, for any seal that is taken. -/
theorem stamp_passes {T : Papers} {S : System p128} {h A} (link) {stamp : ByteArray} {tag : Tag} {sealed} (e : Fits T S {} h) (ahead : ∀ b, S.aheadTie false b = .ok (pick A b)) (F : S.FormedOnce)
    (taken : Check.at (hashBy true) (S.unsealsOnce h.indexFrame tag sealed) = some ()) (bytes : L stamp = tag.1 ++ sealed) :
    stamp.size = h.stampLength ∧ (h.slim.sealed (h.cut false A) link (L stamp)).isSome ∧ Entry.stampPasses T.kinds h.slim (h.cut false A) stamp := by
  obtain ⟨x, near⟩ := Option.isSome_iff_exists.1 F.has
  have near' : h.part.near = some x := e.2.2.1 ▸ near
  have size : S.onceSizes = (x.2.n, x.2.len, x.1) := by rw [Programs.onceSizes, near]; rfl
  simp only [System.unsealsOnce, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, idOf_eq] at taken
  obtain ⟨_, -, _, ⟨⟨id, point⟩, -⟩, ⟨sample, long, right⟩, -⟩ := taken
  change sealed.length = _ at long; change sealId _ sealed = tag.1.take 32 at id; change tag.1.drop 32 = (sealed.drop 32).take 32 at sample
  have head : (L stamp).take 64 = tag.1 := by rw [bytes, List.take_left' tag.2]
  have tail : (L stamp).drop 64 = sealed := by rw [bytes, List.drop_left' tag.2]
  have ops b : (pick (h.cut false A) b).ops = S.onceSteps b := (cut_ops near' b).1.trans (Programs.aheadTie_ok (ahead b)).2.ops
  have ends b : h.slim.ends false b = S.onceEnds b := by
    rw [show h.slim.ends false b = h.ends false b by obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> cases b <;> rfl, Half.ends, e.2.2.2.2.1]; rfl
  have keyed b : (h.slim.keyed x.2.n x.1 sealed (h.cut false A) b).isSome := by
    obtain ⟨o, m, -⟩ := F.steps (answersIn x.1 sealed) b
    rw [size] at m; rw [Half.keyed, ops, show _ = some o from m]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← show (L stamp).length = stamp.size by simp [L], bytes, List.length_append, tag.2, long, size, Half.stampLength, near', Option.elim_some]; dsimp only; omega
  · simp only [Half.sealed, show h.slim.part.near = _ from near', tail, head]
    rw [if_pos ⟨by rw [Programs.FormedOnce, ← ops, ← ops, ← ends, ← ends, ← e.2.2.1] at F; exact F, by rw [← sample, show sealId h.slim.indexFrame _ = _ from id, List.take_append_drop]⟩]
    obtain ⟨u, a⟩ := Option.isSome_iff_exists.1 (keyed false)
    rw [a, Option.bind_some, Option.isSome_map]; split; exacts [rfl, keyed true]
  rw [Entry.stampPasses, show (h.cut false A).1.ops = _ from ops false]
  have cut : L (stamp.extract 64 stamp.size) = sealed := (Seal.tail_eq ..).trans tail
  refine Bool.or_eq_true_iff.2 (.inr (Seal.checkOnce_of F.sizes (Final.Keyed.Proof.nodup (Act.opsOf_sane ..)) ((by simp [L] : (L _).length = _).symm.trans (cut ▸ long)) (cut ▸ point) (G := S.toGround) e.2.1 (fun i m => ?_)
    ((Function.update_of_ne (by decide) ..).trans (cut ▸ Function.update_self ..)) (cut ▸ right)))
  rw [Function.update_of_ne (F.off m).2, Function.update_of_ne (F.off m).1, F.seen_reads 0 0 i m, ← e.2.2.2.2.2.1, ← e.2.2.1]; rfl
/-- The implementation's twinTakesTheHonestSeal, for any seal that is taken. -/
theorem twin_passes {R : Root} {T Y K} (ahead : R.ahead T Y false () = some K) (near : T.model.part.near.isSome) {tag : Tag} {sealed}
    (taken : Check.at (hashBy true) ((R.system T false).model.unsealsOnce T.model.indexFrame tag sealed) = some ()) : let k := keptOf (R.on T false) K; let string := tag.1 ++ sealed
    k.formedOnce → R.papers.guard.part.near = none →
      string.length = k.papers.model.stampLength ∧ (k.sealedOnce string []).isSome ∧ Entry.stampPasses k.papers.kinds k.papers.model k.model string.toByteArray := by
  intro k string form bare
  have A := (prepared_safe (M := R.meaning T false) (before_ok ahead).1).2.2.1 false false
  have e : Fits (R.on T false) (R.system T false).model {} T.model := fits.2.1
  obtain ⟨u, fit, -⟩ := of_decide_eq_true form
  have back : L string.toByteArray = string := Quick.Run.L_toByteArray _
  obtain ⟨size, s, pass⟩ := stamp_passes k.link e A (fit_formed e A near (fit near)).1 taken back
  refine ⟨.trans (by simp) size, ?_, pass⟩
  rw [back] at s
  obtain ⟨x, s⟩ := Option.isSome_iff_exists.1 s
  rw [Kept.sealedOnce, if_pos u, show k.papers.model.sealed k.model k.link string = some x from s, Option.bind_some, Option.isSome_map, Half.sealed, show k.papers.guard.part.near = none from bare]; rfl
end KL.Bond.Equal
