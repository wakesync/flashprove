-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopIndexedRooms.lean: rooms are one oracle proof with an index for each room, and their verifier under keys is the compiler's output. -/
import KL.IopIndexedOurs
import KL.FinalKeyed
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Paths
namespace Guarded
variable {p : ℕ} [Big p] {I : Type} (B : Guarded p) (S : I → Guarded p) (front : I → ℕ) (frame : I → Bytes)
/-- **The oracle proof of several programs.** The commitments are those of B; a batch and its index are those of its program. -/
def indexedAll : IndexedIop (Σ i, (S i).Mode) B.model.Weights B.Bare ℕ := let X i := (S i).indexed (front i)
  { Name := ℕ, Outcome := System.Outcome p, stringLength := B.index.counts.sum, model := B.model.scheme, safeguard := B.indexScheme, name := indexWord
    slots m := (X m.1).slots m.2, masks m := (X m.1).masks m.2, verdictMasks m := (X m.1).verdictMasks m.2
    online m := (X m.1.1).online (m.1.2, m.2), holds m := (X m.1.1).holds (m.1.2, m.2), verdict m := (X m.1.1).verdict (m.1.2, m.2)
    size m := (X m.1).size m.2, word string m := (X m.1).word string m.2, answers string m := (X m.1).answers string m.2
    True string m := (X m.1).True string m.2, keyed m := (X m.1.1).keyed (m.1.2, m.2) }
def layoutAll : (B.indexedAll S front).Layout := ⟨{ B.spun with batch m := ((S m.1.1).tagged (front m.1.1)).spun.batch (m.1.2, m.2) }, (.whole, false), (frame ·.1)⟩
variable (U proof)
theorem sealing_all (one : ∀ i, (S i).index.pieces = B.index.pieces)  {V : I → ServiceTypes} (read : ∀ i, (V i).Package → ProofFiles) : let X i := (S i).sealing (front i) (frame i) (V i) (read i); (B.layoutAll S front frame).sealing U proof =
    ⟨fun m sealed => let own := (X m.1.1).key (m.1.2, m.2) sealed; ⟨own.name, own.shape, own.root, own.rounds⟩, fun m => (X m.1.1).take (m.1.2, m.2), fun m => (X m.1).make m.2⟩ := by
  dsimp only
  have own i := (indexed_eq (S i) (front i) (frame i) (V i) (read i)).2.2.symm
  have one i : ((S i).indexedLayout (front i) (frame i)).randomString = (B.layoutAll S front frame).randomString := one i
  refine congr (congr (congrArg Sealing.mk (funext₂ fun m sealed => ?_)) (funext₂ fun m sealed => ?_)) (funext fun m => ?_) <;> erw [own]
  · rfl
  · show _ = ((S m.1.1).indexedLayout _ _).take _ _; unfold IndexedIop.Layout.take; rw [one]; rfl
  · show _ = ((S m.1).indexedLayout _ _).make _; unfold IndexedIop.Layout.make; rw [one]; rfl
theorem inlines_all (F : ∀ i, (S i).Formed) : (B.indexedAll S front).Inlines := have k i := (F i).inlines (front i)
  ⟨show given ≠ indexWord ∧ guardWord ≠ indexWord by decide, fun s m => (k m.1).sized s m.2, fun s m => (k m.1).answered s m.2, fun m => (k m.1.1).reads (m.1.2, m.2), fun m => (k m.1.1).same (m.1.2, m.2)⟩
theorem oneIndex_all (F : ∀ i, (S i).Formed) (same : ∀ i j, frame i = frame j → (S i).indexSizes = (S j).indexSizes ∧ ∀ s m m', ((S i).at s).trueWord m = ((S j).at s).trueWord m' ∧ ((S i).at s).trueAnswers m = ((S j).at s).trueAnswers m') :
    (B.layoutAll S front frame).OneIndex := fun m m' e => by
  obtain ⟨a, b⟩ := same _ _ e
  refine ⟨congrArg (fun q : ℕ × ℕ × ℕ => (⟨q.1, 16 * q.2.2⟩ : Iop.Size)) a, fun s => ⟨?_, funext fun z => ?_⟩⟩ <;> simp only [indexedAll, indexed, ((F _).indexAt _ _ _).1, ((F _).indexAt _ _ _).2, a, (b s m.2 m'.2).1, (b s m.2 m'.2).2]
end Guarded
namespace Final.Rooms
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
/-- **The oracle proof of all rooms**, and its layout. -/
abbrev indexed := (rooms.setup 0).kernel.indexedAll (fun room => (rooms.setup room).kernel) fun room => (rooms.files room).schedules.describe.length
abbrev indexedLayout : rooms.indexed.Layout := (rooms.setup 0).kernel.layoutAll _ _ fun room => (rooms.setup room).indexFrame
/-- **The family of the rooms and its sealing are the compiler's.** -/
theorem indexed_eq : rooms.indexedLayout.modes (rooms.setup 0).kernel.bareKinds id = rooms.tagged ∧ rooms.indexedLayout.sealing (rooms.setup 0).kernel.bareKinds id = rooms.sealing :=
  ⟨rfl, Guarded.sealing_all _ _ _ _ _ _ (Rooms.Proof.once rooms (·.pieces)) (V := fun room => (rooms.setup room).kernel.bareKinds) fun _ => id⟩
theorem Formed.inlines {rooms : Rooms kinds} (formed : rooms.Formed) : rooms.indexed.Inlines := Guarded.inlines_all _ _ _ fun room => (formed room).1
theorem Formed.oneIndex {rooms : Rooms kinds} (formed : rooms.Formed) : rooms.indexedLayout.OneIndex := Guarded.oneIndex_all _ _ _ _ (fun room => (formed room).1) fun i j e => by
  obtain ⟨a, b⟩ := (formed i).2.2 j e; have a := (Prod.mk.inj a).1
  refine ⟨a, fun s m m' => ?_⟩
  unfold Guarded.trueWord Guarded.trueAnswers; rw [b s m m']; erw [a]; exact ⟨rfl, rfl⟩
end Final.Rooms
end KL
