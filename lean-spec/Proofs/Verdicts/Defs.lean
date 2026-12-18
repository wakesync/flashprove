-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RoomsFit
import Proofs.Verdicts.Routes

/-! What it is for the page's verdicts to be the implementation's. Secrets correspond by `arrayOf`, and
placements by `PlacementEq.Same`. `Proofs.Verdicts.Main` proves this for the page's models. -/

/-- Behind a classifier's prompt there is room for the shortest request. The check of plans tests this. -/
def Proofs.Verdicts.FillerFits (Z : KL.Ends.Terms) : Prop := Z.prompted.isSome →
  (KL.Ends.request (KL.Says.Further.filler Z).1 (KL.Says.Further.filler Z).2).Valid Z

namespace Statements

structure ParsedVerifierDescription.VerdictsAgree {scope} (files : ParsedVerifierDescription scope) : Prop where
  /-- On every request that the room takes, the page's verdict is the implementation's only verdict. -/
  isVerdict : ∀ (p : files.iop.BatchLayout) (w : files.iop.Weights) (g : files.iop.Safeguard)
    (w' : (files.rooms.setup p.1).Weights) (g' : (files.rooms.setup p.1).Safeguard),
    w'.1 = arrayOf w.1 → g'.1 = arrayOf g.1 → ∀ prompt output,
    (KL.Ends.request prompt output).Valid (files.contents p.1).schedules.terms → ∀ v,
    (files.rooms.setup p.1).IsVerdict w' g' prompt output v ↔ v = files.iop.bits p w g prompt output
  /-- In an admitted batch every slot, empty or not, shows the same number. `VerifierDescription.fillerFits` gives the first hypothesis. -/
  verdictAt : (∀ i, Proofs.Verdicts.FillerFits (files.contents i).schedules.terms) → ∀ (p : files.iop.BatchLayout) (w : files.iop.Weights) (g : files.iop.Safeguard)
    (w' : (files.rooms.setup p.1).Weights) (g' : (files.rooms.setup p.1).Safeguard),
    w'.1 = arrayOf w.1 → g'.1 = arrayOf g.1 →
    ∀ places, PlacementEq.Same (files.rooms.setup p.1) p.2 places →
    ∀ texts : List (List Token × List Token), BatchLayout.Admits p.2 (texts.map fun t => ⟨t.1.tail, t.2, 0⟩) →
    ∀ slot < (files.contents p.1).schedules.slots, files.iop.bitsAt p w g texts slot =
      (files.rooms.setup p.1).shownAt slot ((files.rooms.setup p.1).wholeVerdict places w' g' texts slot)

theorem _root_.Proofs.Verdicts.fillerFits_of_planned (S : KL.Final.Setup)
    (h : ∀ F ∈ S.further.map (·.1), S.shared = true → ∃ X most, F.planned S.schedules S.layout S.oneTimeNames S.batchNames S.certificates X true most) :
    Proofs.Verdicts.FillerFits S.schedules.terms := by
  intro some
  obtain ⟨-, no, -⟩ | ⟨sh, z, -, f, -⟩ | ⟨-, -, no, -⟩ := Proofs.Verdicts.route S
  · rw [no] at some; cases some
  swap; · rw [no] at some; cases some
  obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨X, most, ok⟩ := h F.1 (by rw [e]; rfl) sh
  have b : (if S.schedules.spans = 0 then _ else _) = [] :=
    (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2)).1).1
  rw [if_pos z] at b
  simp only [KL.Says.Further.backAt, List.append_eq_nil_iff, and_assoc] at b
  exact (of_decide_eq_true (KL.Even.need_nil.1 b.1)).2.1 some |>.1

theorem _root_.Proofs.Verdicts.fillerFits_of_setup {S : KL.Final.Setup} {X} (ok : S.Planned X) : Proofs.Verdicts.FillerFits S.schedules.terms := by
  refine Proofs.Verdicts.fillerFits_of_planned S ?_
  obtain ⟨⟨_, _ | ⟨F, a⟩, _⟩, _⟩ := S; · nofun
  rintro _ ⟨⟩ ⟨⟩; exact ⟨X, _, ok⟩

theorem _root_.Proofs.Verdicts.fillerFits_of_rooms {kinds} {rooms : KL.Final.Rooms kinds} {X first} (ok : rooms.Planned X first) (i) :
    Proofs.Verdicts.FillerFits (rooms.files i).schedules.terms := by
  refine Proofs.Verdicts.fillerFits_of_planned (rooms.setup i) fun F (m : (rooms.further i).map (·.1) = some F) (sh : kinds i = true) => ⟨X i, 2 ^ 51, ?_⟩
  have := ((KL.Final.Rooms.Proof.sizes ok).2 i).2
  dsimp only at this; rw [m, sh] at this
  replace this := (of_decide_eq_true this).2
  dsimp only at this; split at this
  exacts [absurd rfl (of_decide_eq_true this).2.2.1, this]

theorem ParsedVerifierDescription.fillerFits {scope} (files : ParsedVerifierDescription scope) {X : Fin (files.last + 1) → KL.Klv.Scrolls} {first}
    (accepted : (files.last = 0 ∧ (files.rooms.setup 0).Planned (X 0)) ∨ files.rooms.Planned X first) (i) :
    Proofs.Verdicts.FillerFits (files.contents i).schedules.terms := by
  obtain ⟨one, ok⟩ | ok := accepted
  · obtain rfl : i = 0 := Fin.ext (show i.1 = 0 by omega)
    exact Proofs.Verdicts.fillerFits_of_setup ok
  · exact Proofs.Verdicts.fillerFits_of_rooms ok i

end Statements
