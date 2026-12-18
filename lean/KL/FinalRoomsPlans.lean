-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsPlans.lean: klr's yes gives the premises of the statements for rooms, at the setups that klv keeps. -/
import KL.FinalEntry
import KL.FinalRoomsServe
import KL.KlpRooms
import KL.FinalLong
namespace KL.Final
open KL.Klv KL.Main KL.Hash KL.Klp.Rooms VerifiableInference
open Quick.Run (L)
theorem Proof.long_iff {U V : Ends.Lineup} : (if U.lengthy then [0] else []) ++ U.bytes = (if V.lengthy then [0] else []) ++ V.bytes ↔ U.bytes = V.bytes ∧ U.lengthy = V.lengthy := by
  have no (U : Ends.Lineup) (l) : U.bytes ≠ 0 :: l := by unfold Ends.Lineup.bytes; split <;> simp
  cases U.lengthy <;> cases V.lengthy <;> simp [no, fun U l => (no U l).symm]
theorem Proof.alike_iff {a b : Files} {x y} : a.Alike b ∧ x = y ↔ ground a.schedules a.layout x = ground b.schedules b.layout y := by
  simp only [ground, Klp.Rooms.Ground.mk.injEq, Cards.Rooms.Hull.mk.injEq, Proof.long_iff]
  exact ⟨fun ⟨⟨⟨a, b, d⟩, ⟨e, f⟩, c, ⟨g, h⟩, s⟩, k⟩ => ⟨⟨a, b, c, d, e⟩, f, ⟨g, s⟩, h, k⟩, fun ⟨⟨a, b, c, d, e⟩, f, ⟨g, s⟩, h, k⟩ => ⟨⟨⟨a, b, d⟩, ⟨e, f⟩, c, ⟨g, h⟩, s⟩, k⟩⟩
theorem Proof.settled [Intake] {files : PublicFiles} {pin texts statement tokens} (read : files.Read pin texts statement tokens) : ∀ x ∈ Klp.settings files.schedules files.layout statement tokens, x.map (·.1) = files.further.map (·.1) := fun _ m => by
  have k := read.stated; unfold Klp.settings at m; split_ifs at m k; · rw [k, ← Option.some.inj m]
  obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 m; rw [k.2, u]
/-- klr room gave this line on the pinned texts, which are read as these files. -/
def PublicFiles.Lined (files : PublicFiles) (plans : Option Scrolls) (first : Bool) (line : Line) : Prop := ∃ pin texts statement tokens, files.Read pin texts statement tokens ∧
  room files.certificates files.oneTimeNames files.batchNames plans first statement tokens pin texts = some line
/-- **Behind klr's «alike»** the setups are rooms, unless two shared parts have one digest. -/
theorem roomsChecker_givesRooms {shared : ℕ → Bool} {last} (files : Fin (last + 1) → Files) (further : Fin (last + 1) → Option (Says.Further × String)) (accepted : ∀ room : Fin (last + 1), PublicFiles.Accepted ⟨files room, further room, shared room⟩)
    {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Line} (lined : ∀ room : Fin (last + 1), PublicFiles.Lined ⟨files room, further room, shared room⟩ (plans room) (first room) (lines room)) (yes : Klp.Rooms.alike (List.ofFn lines))
    (noCollision : let bytes room := write (ground (files room).schedules (files room).layout ((further room).map (·.1))); ∀ room, L (blake false (bytes room)) = L (blake false (bytes 0)) → bytes room = bytes 0) :
    ∃ rooms : Rooms shared, rooms.last = last ∧ rooms.files ≍ files ∧ rooms.further ≍ further := by
  choose _ _ _ _ read runs using lined
  obtain ⟨few, apart, same⟩ := (roster_eq (fun i => (read i).read) (fun i => Proof.settled (read i)) runs yes noCollision).1
  exact ⟨⟨last, files, further, accepted, fun i => Proof.listed _ (read i).listed.1, few, fun i j h => apart i j (h.elim (· ▸ List.prefix_rfl) And.right), fun i => (Proof.alike_iff.2 (same i)).1, fun i => (Proof.alike_iff.2 (same i)).2⟩, rfl, .rfl, .rfl⟩
/-- **The setups read by `keep` are these rooms**, if the lines come from the same pins, texts, statements and side files. -/
theorem keptAndLined_giveRooms {last} (setups : Fin (last + 1) → Setup) {pin texts statement tokens : Fin (last + 1) → _} (kept : ∀ room, (setups room).Read (pin room) (texts room) (statement room) (tokens room))
    {shared : ℕ → Bool} (kinds : ∀ room, (setups room).shared = shared room) {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Line}
    (runs : ∀ i, room (setups i).certificates (setups i).oneTimeNames (setups i).batchNames (plans i) (first i) (statement i) (tokens i) (pin i) (texts i) = some (lines i)) (yes : Klp.Rooms.alike (List.ofFn lines))
    (noCollision : let bytes room := write (ground (setups room).schedules (setups room).layout ((setups room).further.map (·.1))); ∀ room, L (blake false (bytes room)) = L (blake false (bytes 0)) → bytes room = bytes 0) :
    ∃ rooms : Rooms shared, rooms.last = last ∧ rooms.setup ≍ setups := by
  have e i : (setups i).toPublicFiles = ⟨(setups i).toFiles, (setups i).further, shared i⟩ := by rw [← kinds]
  obtain ⟨rooms, rfl, same, more⟩ := roomsChecker_givesRooms (shared := shared) (fun i => (setups i).toFiles) (fun i => (setups i).further) (fun i => e i ▸ (setups i).accepted) (plans := plans) (first := first) (lines := lines)
    (fun i => ⟨_, _, _, _, e i ▸ kept i, runs i⟩) yes noCollision
  refine ⟨rooms, rfl, heq_of_eq (funext fun i => ?_)⟩
  have k {a b : Setup} (h : a.toPublicFiles = b.toPublicFiles) : a = b := by cases a; cases b; cases h; rfl
  exact k ((congrArg₂ (⟨·, ·, shared i⟩ : _ → _ → PublicFiles) (congrFun (eq_of_heq same) i) (congrFun (eq_of_heq more) i)).trans (e i).symm)
/-- **Behind its «plans fit»** there is a staff, which renews within the printed numbers, once at least, and the lines' leaves are those of Rooms.anySigns, from which the plans make the signs; on each room's terms there is one total room and at most one first, the checks on tensors pass (a class's are in Rooms.listed), and each language has texts and lacks some. -/
theorem roomsChecker_givesStaff {shared : ℕ → Bool} (rooms : Rooms shared) {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Line} (lined : ∀ room, (rooms.setup room).Lined (plans room) (first room) (lines room))
    (yes : Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines)) :
    ((rooms.setup 0).Unfixed 0 ∨ Nonempty rooms.Weights → ∀ endTokens, ∃ staff : rooms.Staff, ((∀ room, (plans room).map Klp.Rooms.wide = some (staff.plans room)) ∧ staff.first = first ∧ staff.endTokens = endTokens) ∧ (staff.serves = (lines 0).serves ∧
      (∀ room, (lines room).signs = .some ((staff.plans room).signs (rooms.files room).schedules.pair) ∧ (staff.plans room).signed (rooms.files room).schedules.pair) ∧ 1 ≤ (lines 0).links) ∧
      ∀ budget : LinkBudget, budget.links ≤ min (lines 0).links (2 ^ 15) → budget.batches ≤ (lines 0).serves → staff.Renews budget) ∧
    ∀ room, ((∃ total, ¬first total ∧ (rooms.files total).schedules.terms = (rooms.files room).schedules.terms) ∧
      ∀ other, (rooms.files other).schedules.terms = (rooms.files room).schedules.terms → first other = first room → other = room) ∧ ((∀ depth dial, (rooms.files room).layout.lineup ≠ .menu depth dial) → Bridge.pairOnto (rooms.files room).schedules (rooms.files room).layout = []) ∧ let setup := rooms.setup room; ∀ weights,
      (∃ text : List Token × List Token, setup.ValidOutput weights text.1 text.2) ∧ ∃ text : List Token × List Token, setup.WellFormed text.1 text.2 ∧ ¬setup.ValidOutput weights text.1 text.2 := by
  choose _ _ _ _ read runs using lined
  obtain ⟨X, a, b, g, t, c⟩ := (roster_eq (fun i => (read i).read) (fun i => Proof.settled (read i)) runs yes.1 fun i _ => congrArg write (Proof.alike_iff.1 ⟨rooms.alike i, rooms.settings i⟩)).2 yes.2
  refine ⟨fun some e => ?_, fun i => ⟨t i, fun n => (c i).2.1.resolve_left (by replace n : ∀ a b, (rooms.setup i).layout.lineup ≠ .menu a b := n; revert n; cases (rooms.setup i).layout.lineup <;> simp), ?_⟩⟩; swap
  · have k := (c i).2.2.2.2.2.2; exact (Final.nothingIsEmpty (rooms.setup i)).2.2.2.2.1 (of_decide_eq_true k)
  obtain ⟨s, ⟨rfl, u⟩, -⟩ := Rooms.nothingIsEmpty (rooms := rooms) X first ⟨b, fun i => ⟨(c i).1, (read i).kind⟩⟩ some e
  exact ⟨s, ⟨a, u⟩, ⟨(c 0).2.2.1.symm, fun i => (Scrolls.signsRead_some ((c i).2.2.2.2.1 ▸ g i)).imp_left (c i).2.2.2.2.1.trans, (c 0).2.2.2.2.2.1⟩, fun _ x y => ⟨(Nat.mul_le_mul_right _ ((le_min_iff.1 x).1.trans_eq (c 0).2.2.2.1)).trans (Nat.div_mul_le_self ..), (le_min_iff.1 x).2, y.trans_eq (c 0).2.2.1⟩⟩
end KL.Final
