-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedParts.lean: split and join on files under a seal. -/
import KL.FinalKeyedEntry
import KL.FinalKeptAs
namespace KL.Final
open KL.Klv KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
attribute [local irreducible] Entry.noteOf blake readKept readThin writeThin writeKept Entry.baseNote Entry.fits Kept.heads onOpened onHeld in
/-- **The parts alone, and what is held of the shared one, say no to all**, also where the program adds the root of an index. joined_isHeld tells what join gives. -/
theorem partsUnderSeal_refuse [SlotsRead] {build kept part own} (room : Entry.split build (blake false kept) kept = some (part, own)) (given log commitment safeguardCommitment shared links) :
    let onHeld file := onSealedHeld log (Entry.held given commitment safeguardCommitment build (blake false file) file); let refuses := fun _ _ clients _ => Entry.no clients
    onSealed log (Entry.opening given log commitment safeguardCommitment shared links build (blake false part) part) = refuses ∧ onHeld own = refuses ∧
      ∀ atHold, ∀ heads ∈ Entry.holding atHold log commitment safeguardCommitment shared links build (blake false part) part, onHeld heads = refuses := by
  obtain ⟨-, a, b, c⟩ := joined_isHeld room room (fun _ => rfl) given log commitment safeguardCommitment shared links
  have none := (Entry.parts_refuse (text := given) (log := log) (c := commitment) (c' := safeguardCommitment) (f := shared) (later := links) room .empty none [] []).2.1
  simp only [Entry.split, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at room
  obtain ⟨k, -, ⟨-, q, -⟩, e, -⟩ := room; rw [e] at q
  have bare (T : Papers) (e : T.data = []) (h) : T.rooted h = h := by simp only [Papers.rooted, Papers.root, e, List.lookup_nil, List.append_nil]
  refine ⟨.trans ?_ a, by dsimp only at b ⊢; rw [none] at b ⊢; exact b, fun t h m => .trans ?_ (c t h m)⟩
  · unfold onSealed Entry.opening Klv.opened; rw [if_pos rfl, q]; split; swap; rfl
    simp only [Option.map_some, funext (bare (Entry.base k).papers rfl), Option.map_id']
  · replace m := (Option.filter_eq_some_iff.1 m).1
    unfold Entry.opening Klv.opened at m; rw [if_pos rfl, q] at m; split at m; swap; · cases m
    simp only [hold, Option.map_some, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
    obtain ⟨_, -, r, w⟩ := m; rw [w] at r
    unfold onSealedHeld Entry.held unheld; dsimp only; rw [if_pos rfl, r]; split; swap; rfl
    rw [Option.filter_some]; split; swap; rfl
    rw [Option.map_some, bare _ rfl]
end KL.Final
