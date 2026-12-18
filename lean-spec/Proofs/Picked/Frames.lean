-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Identifiers
import Proofs.Formats.Alike
import Proofs.Surface.Digests

/-! Checked files whose layouts are written out alike have the same model and the same safeguard. -/

noncomputable section
open scoped Classical
namespace Proofs.Picked
open Statements
open KL.Ends (Lineup)

/-- The string that the implementation hashes into a frame. -/
abbrev readingOf {scope} (files : ParsedVerifierDescription scope) (i : Fin (files.last + 1)) (ofSafeguard : Bool) : Bytes :=
  KL.Bridge.reading (files.contents i).schedules (files.contents i).layout ofSafeguard

section
variable {T T' : KL.Klv.Papers} {L L' : KL.Bridge.Setup}
open KL.Bridge

theorem of_reading (e : reading T L false = reading T' L' false) :
    (L.lineup.afar = L'.lineup.afar → L.lineup.core = L'.lineup.core) ∧ tensorsOf (L.laid.headD []) = tensorsOf (L'.laid.headD []) := by
  obtain ⟨⟨-, -, -, -, o, -⟩, u⟩ := Layout.bytes_apart e
  simp only [Bool.false_eq_true, if_false] at o u
  refine ⟨drawing_core u, ?_⟩
  have k (l : List Entry) : tensorsOf (l.filter (·.n.kind = .weight)) = tensorsOf l := by
    funext m layer name index
    unfold tensorsOf
    rw [List.find?_filter]
    congr 2
    funext x
    by_cases c : x.n = ⟨.weight, layer, name⟩ <;> simp [c]
  have f (l : List (List Entry)) : tensorsOf ((l.map (·.filter (·.n.kind = .weight))).headD []) = tensorsOf (l.headD []) := by
    cases l; exacts [rfl, k _]
  rw [← f, ← f L'.laid]
  exact congrArg (tensorsOf <| ·.headD []) o

theorem of_guard_reading (e : reading T L true = reading T' L' true) :
    T.terms.toManner = T'.terms.toManner ∧ safeguardTensorsOf (L.laid.headD []) = safeguardTensorsOf (L'.laid.headD []) := by
  obtain ⟨⟨-, -, -, -, o, -⟩, u⟩ := Layout.bytes_apart e
  simp only [if_true] at o u
  refine ⟨(asked_inj u).1, ?_⟩
  have f (l : List (List Entry)) : (l.headD []).filter (·.n.kind = .guard) = (l.map (·.filter (·.n.kind = .guard))).headD [] := by
    cases l <;> rfl
  unfold safeguardTensorsOf
  rw [f, f]
  unfold Layout.only at o
  rw [o]
end

section
variable {a b : ParsedVerifierDescription} (same : a.SameLabel b)
include same
open KL.Bridge (hexDigest)

theorem no_collision (i j guard) : hexDigest (readingOf a i guard) = hexDigest (readingOf b j guard) → readingOf a i guard = readingOf b j guard :=
  Proofs.Surface.writtenHash_eq ▸ same.2 (.inl ⟨i, guard, rfl⟩) (.inr ⟨j, guard, rfl⟩)

theorem room_frame (i j) : (a.contents i).schedules.model.frame = (b.contents j).schedules.model.frame := by
  rw [(a.alike i).programs.1, (b.alike j).programs.1]; exact same.1

omit same in
theorem room_guard_frame (e : a.iop.safeguard.label = b.iop.safeguard.label) (i j) :
    (a.contents i).schedules.guard.frame = (b.contents j).schedules.guard.frame := by
  rw [(a.alike i).programs.2.1, (b.alike j).programs.2.1]; exact e

theorem framed_reading (i j) : readingOf a i false = readingOf b j false := no_collision same i j false
  (KL.Bridge.tied_eq (KL.Final.Proof.tie (a.rooms.setup i)) (KL.Final.Proof.tie (b.rooms.setup j)) false (room_frame same i j))

theorem framed_readings (e : a.iop.safeguard.label = b.iop.safeguard.label) (i j) : ∀ guard, readingOf a i guard = readingOf b j guard
  | false => framed_reading same i j
  | true => no_collision same i j true
    (KL.Bridge.tied_eq (KL.Final.Proof.tie (a.rooms.setup i)) (KL.Final.Proof.tie (b.rooms.setup j)) true (room_guard_frame e i j))
end

/-- The models have one ending. -/
abbrev OneEnding (a b : ParsedVerifierDescription) : Prop := (a.contents 0).layout.lineup.afar = (b.contents 0).layout.lineup.afar

variable {a b : ParsedVerifierDescription} {w : a.iop.Weights} {w' : b.iop.Weights} {g : a.iop.Safeguard} {g' : b.iop.Safeguard}

theorem same_model (r : readingOf a 0 false = readingOf b 0 false) (ending : OneEnding a b) : a.model.tokens = b.model.tokens ∧ a.model.logits = b.model.logits :=
  by
  have core := (of_reading r).1 ending
  obtain ⟨⟨-, -, -, -, o, -⟩, -⟩ := KL.Bridge.Layout.bytes_apart r
  have n : (a.contents 0).layout.laid.length = (b.contents 0).layout.laid.length := by simpa [KL.Bridge.Layout.only] using congrArg List.length o
  obtain ⟨P, one, e⟩ := ParsedVerifierDescription.gives_iff.1 a.gives
  obtain ⟨Q, one', e'⟩ := ParsedVerifierDescription.gives_iff.1 b.gives
  have x : (a.variant 0).functions.map (fun P => (P.ends.vocabulary, P.logits)) = (b.variant 0).functions.map fun P => (P.ends.vocabulary, P.logits) := by
    refine (Lineup.core_cards core fun x => (x.2.1, x.2.2.1.1)).trans ?_
    show (Lineup.members _ ((a.contents 0).layout.laid.length == 3) _ _).map _ = _
    rw [n]; exact Lineup.same_weights (·.2)
  rw [show (a.variant 0).functions = [P] from one, show (b.variant 0).functions = [Q] from one'] at x
  obtain ⟨v, l⟩ := Prod.mk.inj (List.cons.inj x).1
  rw [show a.model = ⟨P.ends.vocabulary, P.ends.start, P.logits⟩ from congrArg (·.model) e, show b.model = ⟨Q.ends.vocabulary, Q.ends.start, Q.logits⟩ from congrArg (·.model) e']
  exact ⟨v, l⟩

theorem same_logits (r : readingOf a 0 false = readingOf b 0 false) (ending : OneEnding a b) (e : arrayOf w.1 = arrayOf w'.1) :
    (a.parameters 0).tokens = (b.parameters 0).tokens ∧ (a.parameters 0).logits w = (b.parameters 0).logits w' := by
  refine ⟨(same_model r ending).1, ?_⟩
  show a.model.logits (tensorsOf ((a.contents 0).layout.laid.headD []) (arrayOf w.1)) =
    b.model.logits (tensorsOf ((b.contents 0).layout.laid.headD []) (arrayOf w'.1))
  exact congr (same_model r ending).2 (congr (of_reading r).2 e)

theorem same_outputs (r : readingOf a 0 false = readingOf b 0 false) (ending : OneEnding a b) (e : arrayOf w.1 = arrayOf w'.1) :
    a.iop.nextToken w = b.iop.nextToken w' ∧
      ∀ x y, a.iop.WellFormed x y → b.iop.WellFormed x y → (a.iop.ValidOutput w x y ↔ b.iop.ValidOutput w' x y) := by
  obtain ⟨t, l⟩ := same_logits r ending e
  exact ⟨funext fun x => congrArg₂ (fun n l => some (drawnToken n l x)) t l, fun x y u v => and_congr (iff_of_true u v)
    (iff_of_eq (congrArg₂ (fun n l => (request x y).MeetsScore (gap n l (request x y))) t l))⟩

end Proofs.Picked
