-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ends of a class's function on shared slots. -/
import Direct.MenuEndsFit
import Direct.MenuNear
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
variable [Setting] [Depth] {D : Llama.Dial} [M : Outline]
attribute [local instance] classReach superBounds packing
section
variable [Worded'] [K : Classy slotBatch] [T : ClassSuits D slotBatch]
instance : @InSlots nearOutline _ (classEnds D slotBatch) :=
  @InSlots.mk nearOutline _ _ (agrees_class (B := slotBatch) (ns := M.slots) (nw := M.spans) (ax := M.spanAxes)) rfl rfl
theorem turns_near [Y : @Mannered nearOutline] (near : Depth.far = false) (at' : Depth.atOnce = 16) (seats : M.spans = 32 ∨ M.spans = 128 ∨ M.spans = 256) :
    (if M.spans ≤ 32 then turns 16 3 else if M.spans ≤ 128 then turns 4 1 else turns 1) =
      turns (classEnds D slotBatch).atOnce (classEnds D slotBatch).fewer := by
  have h : M.terms.heats = 0 := congrArg (·.heats) Y.manner
  have a : (classEnds D slotBatch).atOnce = if M.spans ≤ 32 then 16 else if M.spans ≤ 128 then 4 else 1 := by
    show (if Depth.far then _ else if 64 < M.spans ∧ true = true then _ else if 32 < slotBatch.longest then _ else if M.terms.heats ≠ 0 ∧ _ then _ else
      (32 * (if M.terms.heats ≠ 0 ∧ _ then 22 else Depth.atOnce) + M.spans - 1) / M.spans) = _
    obtain s | s | s := seats <;> simp [near, at', h, s, Batch.longest]
  have e : (classEnds D slotBatch).eased = true := show (Depth.parted && !Depth.far) = true by rw [T.parted, near]; rfl
  rw [Ends.Model.fewer, if_pos e, a, show (classEnds D slotBatch).gained = true from rfl]
  obtain s | s | s := seats <;> simp [s]
/-- **The ends of a class**, for requests that share slots. -/
theorem ended_class [Booked] [@Mannered nearOutline] [@Guarded _ nearOutline] [Limit "head_byte" 3] {H : Known} {L Y} (near : Depth.far = false)
    (at' : Depth.atOnce = 16) (seats : M.spans = 32 ∨ M.spans = 128 ∨ M.spans = 256) (book : EndsBooked) (laid : LaidOut L Y)
    (all : M.unshown = [] ∧ M.terms.prompted = none) : let S := classEnds D slotBatch
    (∀ x, H x → Ends.Model.Shared S L x.W ∧ x.Reads ⟨.weight, 0, "model/gain"⟩ (.flat "model/gain" [1])) →
    Ended (nearText (if M.spans ≤ 32 then turns 16 3 else if M.spans ≤ 128 then turns 4 1 else turns 1)) (Sharing.seating.V Y) slotBatch
      (ending (ns := M.slots) (nw := M.spans) (ax := M.spanAxes) S embedded (fun _ => True) (fun _ => True) (fun _ => True) fun _ _ => True)
      H (·.Rowed (M := nearOutline)) (·.Shared (M := nearOutline) L) inputByte (S.body.cappedEx slotBatch) := fun base =>
  have := topped_class (B := slotBatch) (D := D) (A := slotBatch) (nw := M.spans) (ax := M.spanAxes) ⟨rfl, zero_lt_one.trans K.slots.2⟩
  have l := (KL.Menu.laced_near (D := D) (B := slotBatch) near).1
  ended_near (S := classEnds D slotBatch) (K := K) ((congrArg (·.outName) l).trans (T.layers ▸ rfl)) (fun i => congrArg (·.probedName i) l) rfl book laid all base
    (turns_near near at' seats)
end
omit [Setting] M in
theorem cutting_none (none : Depth.kinds = []) : (KL.Menu.more D).cutting = {} := by
  have : (KL.Menu.more D).cut = {} := if_pos none
  rw [Narrow.More.cutting, this, ite_self]
/-- An empty cut leaves the caps. -/
theorem capped_lined (near : Depth.far = false) (none : Depth.kinds = []) (q B) :
    ((KL.Menu.lined D Ends.oneSlot).at B q).body.cappedEx B = (KL.Menu.body (KL.Menu.families D)).cappedEx B := by
  funext i
  show (KL.Menu.more D).cutting.lean ((KL.Menu.laced D).cappedEx B i) = _
  rw [cutting_none none, (KL.Menu.laced_near (D := D) (B := B) near).1]; rfl
variable [Booked] {c : Ints.Cells} {B : Batch} [K : Classy B] {L : Starts} {H : Known} [Orderly] (s : NearScene c B L H) {Y : Sharing.V}
include s
theorem NearScene.seated (y : LaidOut L Y) : Seated' B L (Sharing.seating.V Y) := y.seated' (congrArg (·.packed) s.slots)
theorem NearScene.ended (y : LaidOut L Y) {q} : let S := (KL.Menu.lined ⟨some c⟩ Ends.oneSlot).at B q
    S.toTerms = M.terms → S.shares → M.terms.prompted = none ∧ M.terms.clamps = false ∧ M.unshown = [] → @Mannered unbounded → @Guarded _ unbounded →
    (∀ x, H x → Based S.data x.W) →
    ∃ N : Ending, (N.S = S ∧ N.source = embedded) ∧ (∀ x, N.back x ∧ N.there x ∧ N.refusal x ∧ ∀ i, N.view i x) ∧
      @Ended _ _ M ⟨@unbounded M, if M.spans ≤ 32 then turns (M := M) 16 3 else if M.spans ≤ 128 then turns (M := M) 4 1 else turns (M := M) 1, id, pure, pure, [], []⟩
        (Sharing.seating.V (M := M) Y) B _ N H (·.Rowed (M := unbounded)) (·.Shared (M := unbounded) L) headByte ((KL.Menu.body (KL.Menu.families ⟨some c⟩)).cappedEx B) := by
  intro S terms ok all m g data
  have : @Mannered (nearOutline (M := M)) := @Mannered.mk (nearOutline (M := M)) m.1 m.2
  have : @Guarded _ (nearOutline (M := M)) := @Guarded.mk _ (nearOutline (M := M)) g.1 g.2
  obtain rfl : q = M.terms.toManner := congrArg (·.toManner) terms
  obtain rfl : B = slotBatch (M := M) := NearScene.slots (M := M) s
  have : Worded' (M := M) := ⟨K.cards.2 ▸ NearScene.lines (M := M) s⟩
  have : ClassSuits (M := M) ⟨some c⟩ (slotBatch (M := M)) :=
    ⟨terms, ⟨1, .inl ok.1⟩, zero_lt_one.trans K.spans.2, s.deep, s.made.2.2.2.2.2, s.made.1, all.2.1⟩
  have seats : KL.Menu.seats (slotBatch (M := M)) := (of_decide_eq_true s.checked).1
  refine ⟨_, ⟨rfl, rfl⟩, fun _ => ⟨trivial, trivial, trivial, fun _ => trivial⟩, capped_lined s.near s.made.2.2.2.2.1 _ _ ▸
    ended_class (M := M) s.near s.atOnce (seats.imp_right And.right)
      ⟨s.booked.embedding, s.booked.head, s.booked.unused⟩ y ⟨all.2.2, all.1⟩ fun x a => ⟨⟨ok.1, ok.2.1, s.admits, ok.2.2.1, ok.2.2.2.1.1, data x a,
        (Ends.Model.based_append (s.data x a)).2, ok.2.2.2.1.2.1, ok.2.2.2.1.2.2⟩, (s.words x a).number (key := "gain") (.head _)⟩⟩
end Readable.Direct
