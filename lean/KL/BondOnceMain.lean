-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondOnceMain.lean: klo behind its own keep and seal. -/
import KL.BondMain
import KL.BondOnceRun
namespace KL.Bond
open KL.Main KL.Klv KL.Bridge KL.Hash KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
attribute [local irreducible] readKept writeKept Entry.noteOf Kept.sealedOnce Entry.stampPasses blake in
theorem sealing_some {digest a stamp b} (h : sealing digest a stamp = some b) : ∃ k ∈ readKept a, stamp.size = k.papers.model.stampLength ∧ ∃ k' ∈ k.sealedOnce (L stamp) [],
    Entry.stampPasses k.papers.kinds k.papers.model k.model stamp ∧ readKept b = some k' ∧ Entry.noteOf b = Entry.noteOf a := by
  simp only [sealing, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.isSome_iff_exists, Option.filter_eq_some_iff] at h
  obtain ⟨k, ⟨-, r⟩, k', ⟨n, s⟩, ⟨_, -, y⟩, u, rfl⟩ := h
  exact ⟨k, r, n, k', s, y, u⟩
/-- klo seal takes no root whose stack has an index. -/
theorem sealing_bare {a stamp b k} (read : readKept a = some k) (seals : sealing (blake false a) a stamp = some b) : k.papers.guard.part.near = none := by
  obtain ⟨_, r, -, _, s, -⟩ := sealing_some seals
  cases read.symm.trans r
  simp only [Option.mem_def, Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at s
  obtain ⟨-, _, -, ⟨_, _⟩, s, -⟩ := s
  cases near : k.papers.guard.part.near; · rfl
  have := congrArg List.length (half_sealed near s).2.1
  rw [List.length_append, sealId_length] at this; simp at this
/-- **On the sealed file the program is the check under the stamp's key.** -/
theorem onSealed_eq {R : Root} {T Y K a stamp b} (ahead : R.ahead T Y false () = some K) (read : readKept a = some (keptOf (R.on T false) K)) (seals : sealing (blake false a) a stamp = some b) (U proof log root own x) :
    ∃ tag : Tag, (T.model.part.near.isSome → tag.1 = (L stamp).take 64) ∧
      onKept false log root own x (blake false b) b = (R.checkOnce T Y false U proof root own (x.given false root own, tag, (L stamp).drop 64)).evaluate blake2b := by
  obtain ⟨_, r, size, k, s, yes, back, -⟩ := sealing_some seals
  cases read.symm.trans r
  have h := (before_ok ahead).1
  let tag : Tag := ⟨(L stamp).takeD 64 0, List.takeD_length ..⟩
  have named (near : T.model.part.near.isSome) : tag.1 = (L stamp).take 64 := by
    obtain ⟨_, near⟩ := Option.isSome_iff_exists.1 near
    refine List.takeD_eq_take _ ?_
    rw [show (L stamp).length = stamp.size by simp [L], size, Half.stampLength, show (keptOf (R.on T false) K).papers.model.part.near = _ from near, Option.elim_some]; omega
  refine ⟨tag, named, ?_⟩
  simp only [onKept, if_true, back, Option.any_some, Root.checkOnce, Root.bitCheckOnce]
  rw [Option.isSome_of_mem ahead]
  refine sealed_passes (M := R.meaning T false) h s U proof (take := (R.system T false).takeOnce (fun _ => T.model.indexFrame) false) (key := (R.system T false).onceKey false) (z := (tag, (L stamp).drop 64)) ?_ ?_ log _ _ x.shared x.later x.client x.evidence
  · unfold Guarded.takeOnce; split; swap; · rfl
    rename_i near
    simp only [Option.mem_def, Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at s
    obtain ⟨-, ⟨_, _⟩, s, -⟩ := s
    exact stamp_taken (T := R.on T false) (h := T.model) (A := K.model false) (show Fits _ (R.system T false).model _ _ from fits.2.1) ((prepared_safe (M := R.meaning T false) h).2.2.1 false false) near s (named near) yes
  · unfold Guarded.onceKey; exact ite_congr rfl (fun near => by rw [named near]; rfl) fun _ => rfl
end KL.Bond
