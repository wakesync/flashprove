-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSets.lean: several sets of rooms, each with a safeguard's commitment of its own, on one commitment of the weights. -/
import KL.FinalRoomsMore
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
theorem Files.Alike.reading {a b : Files} (h : a.Alike b) : reading a.schedules a.layout false = reading b.schedules b.layout false := by
  have k {M U U'} (e : Lineup.bytes U = U'.bytes) : drawing M U = drawing M U' := by
    have := Lineup.bytes_inj e; unfold drawing; rw [Lineup.framed_bytes e]; revert this; clear e; cases U <;> cases U' <;> first | exact fun _ => rfl | nofun
  simp only [Bridge.reading, Setup.reading, Bool.false_eq_true, if_false, h.programs.1, h.layout, h.function.2, k h.function.1]
/-- Neither frame tells short rooms from rooms on all cards. -/
theorem oneNameAtEveryLength (schedules : Papers) (layout : Layout) (settings : Ten.Chunked) (plan atOnce guard) :
    reading schedules ⟨layout, .every settings plan atOnce⟩ guard = reading schedules ⟨layout, .ten settings.1⟩ guard := by cases guard <;> rfl
/-- Nor does it tell short bf16 from long, and there the safeguard's doesn't either: only the spec does (KL/FinalVariant). -/
theorem oneNameAtEveryLength_bf16 (schedules : Papers) (layout : Layout) (frame blocks entries atOnce piece setting) :
    let short : Bridge.Setup := ⟨layout, .exact frame blocks entries atOnce⟩; let long : Bridge.Setup := ⟨layout, .far frame blocks entries piece setting⟩
    (∀ guard, reading schedules short guard = reading schedules long guard) ∧ (pairMeaning schedules short).Format = (pairMeaning schedules long).Format ∧ short.lineup.afar ≠ long.lineup.afar :=
  ⟨fun _ => rfl, (Cards.format_read (by rfl)).1, nofun⟩
/-- **Two sets of rooms under one frame of the weights** extract the same weights and read the same tensors, whichever their functions. With one ending they have one function in all rooms, and a valid output of one is valid in the other if that takes the request. -/
theorem Rooms.setsAgree {shared shared' : ℕ → Bool} (rooms : Rooms shared) (others : Rooms shared') (sameFrame : (rooms.files 0).schedules.model.frame = (others.files 0).schedules.model.frame)
    (noCollision : let a := reading (rooms.files 0).schedules (rooms.files 0).layout false; let b := reading (others.files 0).schedules (others.files 0).layout false; hexDigest a = hexDigest b → a = b) :
    (∀ commitment log, ∀ weights ∈ rooms.extractor commitment log, ∀ weights' ∈ others.extractor commitment log, weights.1 = weights'.1) ∧
    ∀ (weights : rooms.Weights) (weights' : others.Weights), weights.1 = weights'.1 → (∀ room room', (weights.at room).tensors = (weights'.at room').tensors) ∧
      ((rooms.setup 0).ending = (others.setup 0).ending → rooms.nextToken weights = others.nextToken weights' ∧
      (∀ room room', (weights.at room).function.map (·.logits (weights.at room).tensors) = (weights'.at room').function.map (·.logits (weights'.at room').tensors)) ∧
      ∀ prompt output, (∃ room, (others.setup room).WellFormed prompt output) → rooms.ValidOutput weights prompt output → others.ValidOutput weights' prompt output) := by
  have read i j := (rooms.alike i).reading.trans ((noCollision (tied_eq (Proof.tie (rooms.setup 0)) (Proof.tie (others.setup 0)) false sameFrame)).trans (others.alike j).reading.symm)
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  have frame i j := (congrArg (·.frame) (rooms.alike i).programs.1).trans (sameFrame.trans (congrArg (·.frame) (others.alike j).programs.1).symm)
  have k i j := Cards.framed_read U f (read i j) (frame i j)
  refine ⟨fun c l w a v b => Option.mem_unique ((k 0 0).1 _ _ ▸ (Proof.extracted _ U _ _).1 w a) ((Proof.extracted _ U _ _).1 v b), fun w v e =>
    ⟨fun i j => ((k i j).2.2.2 w.1).2.1.trans (congrArg (fun x => (others.files j).layout.at .weight x x) e), fun ending => ?_⟩⟩
  replace ending i j := (Lineup.core_framed (Rooms.Proof.near rooms i 0)).2.trans (ending.trans (Lineup.core_framed (Rooms.Proof.near others 0 j)).2)
  replace k i j := (Cards.fixed_read U f (read i j) (frame i j) (ending i j)).1
  refine ⟨(congrFun (k 0 0).2.2.2.1 w.1).trans (congrArg (Cards.next (others.files 0).schedules (others.files 0).layout Player.sampled) e), fun i j => ?_, fun p o taken ⟨⟨i, fit⟩, all⟩ =>
      ⟨taken, fun j fit' => (Proof.readingsFix (rooms.setup i) (others.setup j) (read i j) (w.at i) (v.at j) e p o ⟨fit, fit'⟩ (ending i j)).1.1 (all i fit)⟩⟩
  have := congrArg (Option.map (·.2)) (((k i j).2.2.1 w.1).trans (congrArg (Cards.logits (others.files j).schedules (others.files j).layout) e))
  simp only [Cards.logits, Option.map_map] at this; exact this
end KL.Final
