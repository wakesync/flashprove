-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeptAs.lean: kept files and their setups. -/
import KL.FinalExit
import KL.FinalRooms
import KL.PathsEntry
namespace KL.Final
open KL.Klv KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- klv keep wrote this file from texts that are read as the setup. -/
def Setup.KeptAs (setup : Setup) (build : String) (kept : ByteArray) : Prop := ∃ pin texts statement tokens, setup.Read pin texts statement tokens ∧
  Entry.keep pin texts setup.certificates setup.oneTimeNames setup.batchNames statement tokens build = some kept
/-- The file for klv pair: what was held of the kept file, or klv join's, on the part that split leaves to a room; two shared parts must not have one digest. -/
def Reached (build : String) (heldOn heads : ByteArray) (commitments : Commitment × Commitment) (kept held : ByteArray) : Prop := heldOn = kept ∧ held = heads ∨
  ∃ part own given, Entry.split build (blake false kept) kept = some (part, own) ∧ (Entry.noteOf part = Entry.noteOf heldOn → part = heldOn) ∧
    held ∈ Entry.join given commitments.1 commitments.2 build (blake false own) own (blake false heads) heads

theorem Proof.sameSetup {a b : Setup} {pin texts statement tokens} (r : a.Read pin texts statement tokens) (r' : b.Read pin texts statement tokens) (e : b.Beside a.certificates a.oneTimeNames a.batchNames) : b = a := by
  obtain ⟨⟨⟨T, _, Y, _, _⟩, X, s⟩, _, _⟩ := a; obtain ⟨⟨⟨T', _, Y', _, _⟩, X', s'⟩, _, _⟩ := b; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := e
  obtain rfl : T = T' := congrArg Prod.fst (Except.ok.inj (r.read.1.symm.trans r'.read.1))
  obtain rfl : Y = Y' := r.read.2.symm.trans r'.read.2
  obtain rfl : s = s' := r.kind.trans r'.kind.symm
  obtain rfl : X = X' := by have u := r.stated; have v := r'.stated; dsimp only at u v; split_ifs at u v; exacts [u.trans v.symm, u.2.trans v.2.symm]
  rfl
attribute [local irreducible] Entry.noteOf blake readKept readThin writeThin writeKept Entry.baseNote Kept.fused hold Klv.opened unheld in
theorem Proof.reached {build file heads c kept held given log f links} (m : heads ∈ Entry.holding given log (Prod.fst c) c.2 f links build (blake false file) file) (r : Reached build file heads c kept held) :
    ∃ given, held ∈ Entry.holding given log c.1 c.2 f links build (blake false kept) kept := by
  obtain ⟨rfl, rfl⟩ | ⟨part, own, given', s, apart, j⟩ := r; · exact ⟨_, m⟩
  obtain rfl : part = file := apart <| by
    simp only [Entry.split, Entry.join, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at s j
    obtain ⟨k, -, ⟨⟨p, -⟩, -, n⟩, e, e'⟩ := s; obtain ⟨t, ⟨-, u⟩, _, -, ⟨g, -⟩, -⟩ := j; rw [e] at n; rw [e'] at p; cases p.symm.trans u
    exact n.trans (g.symm.trans (of_decide_eq_true (Option.filter_eq_some_iff.1 m).2))
  refine ⟨_, (joined_isHeld s s (fun _ => rfl) given' log c.1 c.2 f links).1 _ ?_ _ j⟩
  beta_reduce; unfold Entry.holding Entry.opening at m ⊢; split at m <;> rename_i y
  · rwa [if_pos (show Entry.fits none _ _ from decide_eq_true ⟨(of_decide_eq_true y).1, .inr rfl⟩)]
  · unfold hold at m; cases m
/-- Every kept file has its setup; keptAndLined_giveRooms tells when such setups are rooms. -/
theorem keep_givesSetup {pin texts certificates oneTimeNames batchNames statement tokens build kept} (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) :
    ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.KeptAs build kept := by
  obtain ⟨s, r, ⟨rfl, rfl, rfl⟩, -⟩ := keptAndHeld_eq_executableVerifier keeps; exact ⟨s, r, ⟨rfl, rfl, rfl⟩, _, _, _, _, r, keeps⟩
end KL.Final
