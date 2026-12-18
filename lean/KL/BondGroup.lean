-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondGroup.lean: the check that a group of plans stands under common roots by twins alone, within the counts of the service, and that one vector of weights serves all. -/
import KL.BondCircle
namespace KL.Bond
open KL.Klv KL.Bridge KL.Parse
/-- A plan's line with the digest of its weights' layout, the reach of the shorter tail (two more than its coins), and whether its text fixes no part of the weights. -/
structure Stand where
  seat : Seat
  laid : List UInt8
  reach : ℕ
  loose : Bool
deriving DecidableEq
/-- A twin's or bond's line with the places that it pairs. -/
structure Twin where
  strap : Strap
  pairs : Pairs
deriving DecidableEq
text_of Stand Twin
def Twin.shut (x : Twin) : Twin := { x with strap.told := ({ x.strap.told.1 with part.door := .shut }, x.strap.told.2) }
def standOf (pin : List UInt8) (T : Papers) (X : Scrolls) (loose : Bool) : Stand := ⟨seatOf pin T X, T.model.frame.drop (T.model.frame.length - 64), min T.model.reach T.guard.reach, loose⟩
def twinOf (pin : List UInt8) (guard : Bool) (T : Papers) (R : Root) (both : Scrolls) : Twin := ⟨strapOf pin guard T R both, R.pairs⟩
/-- Bytes ahead of the digests tell the kind of root, and part the twin from all batches. -/
def headed (seats : List Seat) (b : Strap) : Bool := let frame := b.told.1.frame
  (80 ≤ frame.length ∨ ¬frame.take (frame.length - 64) <+: "root: rows alone".toUTF8.toList) ∧ ∀ x ∈ seats, ¬b.describe.take 64 <+: x.describe.take 64 ∧ ¬x.describe.take 64 <+: b.describe.take 64
variable (members : List Stand) (rooms : List Seat) (twins : List (ℕ × ℕ × Twin))
def straps : List Placed := twins.map fun b => (b.1, b.2.1, b.2.2.strap)
/-- **The service's count** of batches a copy: the coins over the places that a batch or the member's twins read, the more of the two, less three. -/
def served (i : ℕ) (x : Stand) : ℕ := (x.reach - 2) / widest (straps twins) i x.seat - 3
/-- **klo group**: a circle of twins alone, the service's count is within the circle's, and heads part each twin from all batches. -/
def group : Bool := circle (members.map (·.seat)) rooms (straps twins) ∧ (∀ x ∈ members.zipIdx, served twins x.2 x.1 ≤ batchesOf (straps twins) x.2 x.1.seat) ∧ ∀ b ∈ twins, b.2.2.strap.guard = false ∧ headed (members.map (·.seat) ++ rooms) b.2.2.strap
/-- **With par=**: a copy serves n batches within the count beside its bonds, or so many fewer than alone that they outweigh the bonds. -/
def within (alone beside n : ℕ) : Bool := n ≤ beside ∨ ∃ less ∈ List.range' 1 64, alone ≤ less * (beside + 1) ∧ n + less ≤ alone
/-- **Its second answer**: members lay their weights alike and fix no part, and twins on one root pair the same places. -/
def level : Bool := (∀ x ∈ members, x.loose ∧ ∀ y ∈ members, y.laid = x.laid) ∧ ∀ b ∈ twins, ∀ a ∈ twins, a.2.1 = b.2.1 → a.2.2.pairs = b.2.2.pairs
variable {rooms} {n m k : ℕ} {stand : Fin n → Stand} {tie : Fin k → Twin} {memberOf : Fin k → Fin n} {rootOf : Fin k → Fin m}
theorem group_gives : let twins : List (ℕ × ℕ × Twin) := List.ofFn fun e => (memberOf e, rootOf e, tie e); let bonds : List Placed := List.ofFn fun e => (memberOf e, rootOf e, (tie e).strap)
    (group (List.ofFn stand) rooms twins → circle (List.ofFn fun i => (stand i).seat) rooms bonds ∧ ∀ i, served twins i.1 (stand i) ≤ batchesOf bonds i.1 (stand i).seat) ∧
    (level (List.ofFn stand) twins → (∀ i, (stand i).loose ∧ ∀ j, (stand j).laid = (stand i).laid) ∧ ∀ e a, rootOf a = rootOf e → (tie a).pairs = (tie e).pairs) := by
  intro twins bonds
  refine ⟨fun yes => ?_, fun yes => let ⟨a, b⟩ := of_decide_eq_true yes; ⟨fun i => (a _ (List.mem_ofFn.2 ⟨i, rfl⟩)).imp_right fun u j => u _ (List.mem_ofFn.2 ⟨j, rfl⟩),
    fun x y u => b _ (List.mem_ofFn.2 ⟨x, rfl⟩) _ (List.mem_ofFn.2 ⟨y, rfl⟩) (congrArg Fin.val u)⟩⟩
  obtain ⟨a, b, -⟩ := of_decide_eq_true yes
  have e : straps twins = bonds := List.map_ofFn
  rw [e] at a b; rw [List.map_ofFn] at a
  exact ⟨a, fun i => b (stand i, i) (List.mem_zipIdx_iff_getElem?.2 (by simp))⟩
end KL.Bond
