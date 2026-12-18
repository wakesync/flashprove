-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.OpenTen
import KL.BlockOnto
/- The checks on a safeguard's raw rows, behind an open door. -/
open KL KL.Even KL.Klv KL.Bridge KL.Spec KL.Ends KL.Says KL.Blocks HashCore.F128
namespace Consts
def rawLaid (L : Setup) : List Entry := [Further.wordRows, Further.stepRows].filterMap fun n => (((Further.widened L).safeguard 0).laid.getD 0 []).find? (·.n = n)
def rawShapes (n : ℕ × ℕ) : Shapes := [(0, "safeguard/word_rows", [7, n.1 - 1]), (0, "safeguard/step_rows", [7, n.2 - 1])]
variable {A : Axes}
theorem total_in (l : List Ex) : A.inside (.total l) = l.all A.inside := by unfold Ex.total; induction l <;> simp_all [Axes.inside]
theorem ops_in (a b : Ex) : A.inside (a * b) = (A.inside a && A.inside b) ∧ A.inside (a - b) = (A.inside a && A.inside b) := ⟨rfl, rfl⟩
theorem off (i k ixs) : A.on ⟨.cell, i, k⟩ ixs ∧ A.on ⟨.data, i, k⟩ ixs := ⟨rfl, rfl⟩
theorem figure (s : ℤ) (n k : ℕ) : ∑ i ∈ Finset.range 5, 2 ^ (16 * i) * (if 5 * k + i = 5 * n then (s + 32896) % 65536 - 32896 else if 5 * k + i = 5 * n + 1 then (s + 32896) / 65536 else 0) = if k = n then s else 0 := by
  split; · subst k; simp [Finset.sum_range_succ]; omega
  exact Finset.sum_eq_zero fun i m => by have := Finset.mem_range.1 m; rw [if_neg (by omega), if_neg (by omega), mul_zero]
theorem rows_on {n : ℕ × ℕ} {x y} (a : x.top ≤ 7) : (y.top ≤ n.1 - 1 → (byLayer 1 (rawShapes n)).on Further.wordRows [x, y]) ∧ (y.top ≤ n.2 - 1 → (byLayer 1 (rawShapes n)).on Further.stepRows [x, y]) := by
  constructor <;> intro b <;> simp [Axes.on, Axes.holds, byLayer, rawShapes, List.range_succ, List.filter, List.lookup, a, b]
theorem raw_reach {S : Ends.Model} (c : S.cards = 8) (n : ℕ × ℕ) (k) : (byLayer 1 (rawShapes n)).Reach (S.rawRules n.1 k n.2) [] := by
  have a := (rows_on (n := n) (x := .on [S.card]) (y := .on [⟨n.1 - 1, 66⟩]) (by simp [Spec.Ix.top, c])).1 (by simp [Spec.Ix.top])
  have b := (rows_on (n := n) (x := .on [S.card]) (y := .on [⟨n.2 - 1, 66⟩]) (by simp [Spec.Ix.top, c])).2 (by simp [Spec.Ix.top])
  generalize byLayer _ _ = A at *
  refine .append ⟨?_, rfl, rfl, rfl⟩ ⟨rfl, rfl, by split <;> simp [a, b], rfl⟩
  simp [Ends.Model.inVocabulary, Ends.Model.limbs, Ends.Model.is, Ends.Model.power, ops_in, total_in, Axes.inside, a, off]
variable {T : Papers} {L : Setup} (door : T.part.door.lets True) (exact : Exact (rawShapes (rawSizes (L.only .guard))) (rawLaid L)) {B} (e : pairAt T L oneSlot = [B]) (cards : B.ends.cards = 8)
include door exact e cards
theorem rows_nil (onto : Onto p128 T.pair.bare (rawLaid L) [] 0 []) : rowFaults T L = [] := by
  simp only [rowFaults, e, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.forall_mem_singleton]
  exact ⟨⟨cards, ((raw_reach cards _ _).append ⟨rfl, rfl, rfl, rfl⟩).within_axes (exact.lie 1)⟩, (Door.spares_open door).2 onto⟩
/-- Where no number, row or pattern is public. -/
theorem further_nil {X : Further} {P once} (facts : X.toFacts = ⟨[], [none], [none], none⟩) (shown : X.steps.shown = []) (onto : Onto p128 T.pair.guard.shape (rawLaid L) [] 0 []) (reads : Reads T L)
    (ok : B.ends.ok ∧ B.ends.question ≠ 0) (fit : X.toFacts.ok B.ends (Further.cut T L)) (room : X.roomy B.ends (Further.cut T L) (rawLength (L.only .guard)) B.ends.channels []) (rules : T.guard.part.rules ≠ []) : X.blankFaults T L P once = [] := by
  have spots : X.spots B.ends (Further.cut T L) = [] := by simp [Facts.spots, Facts.unread, facts]
  have by_door : ontoBy T.part.door p128 T.pair.guard.shape (rawLaid L) [] 0 [] = [] := (Door.spares_open door).2 onto
  have raw := raw_reach cards (rawSizes (L.only .guard)) B.ends.channels
  obtain ⟨⟨-, -, q, big, -, ⟨begins, some⟩, -⟩, -⟩ := of_decide_eq_true room
  simp only [Further.blankFaults, e, List.head?_cons, Option.elim, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.foldl, Nat.zero_max, Further.marked, spots, shown, Door.spares_open door]
  refine ⟨⟨room, (raw.append (.append ⟨?_, rfl, rfl, rfl⟩ ?_)).within_axes (exact.lie 1), rules, nofun, nofun⟩, by_door, ?_⟩
  · have a := (rows_on (n := rawSizes (L.only .guard)) (x := .on [B.ends.card]) (y := .on [(Further.cut T L).place, (Further.cut T L).word]) (by simp [Spec.Ix.top, cards])).1 (by
      have := Nat.div_mul_le_self (rawLength (L.only .guard)) (Further.cut T L).width; change (Further.cut T L).places * _ ≤ (rawSizes _).1 at this
      have p : 0 < (Further.cut T L).places := by
        obtain ⟨-, -, -, -, u, v, -⟩ := fit; refine lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.pos_of_mul_pos_right ((Nat.succ_pos _).trans_le u))) v
      have w := fit.2.2.2.1; simp only [Facts.Cut.place, Facts.Cut.word]; generalize (Further.cut T L).places = a, (Further.cut T L).width = b at *
      cases a; omega; cases b; omega; simp [Spec.Ix.top, tops, volume] at this ⊢; omega)
    simp [Facts.numbers, Facts.known, Facts.zeros, facts, shown, Axes.inside, a, off]
  · have a := (rows_on (n := rawSizes (L.only .guard)) (x := .on [B.ends.card]) (y := .on [⟨rawLength (L.only .guard) - 1, 66⟩]) (by simp [Spec.Ix.top, cards])).1 (by simp [Spec.Ix.top, rawSizes])
    unfold Facts.ahead; cases B.ends.prompted; · exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, rfl, rfl, rfl⟩
    simp [Further.wordAt, Ends.Model.limbs, Ends.Model.is, Ends.Model.power, ops_in, total_in, Axes.inside, a, off]
  obtain ⟨_, e', z⟩ := one T L; cases e.symm.trans e'
  set S := B.ends; let s : ℤ := S.start.getD 0; let n := 3 * S.many + S.question
  let x : Values := ⟨fun _ _ c => if c = 5 * n then (s + 32896) % 65536 - 32896 else if c = 5 * n + 1 then (s + 32896) / 65536 else 0, 0⟩
  have fig (Z : Blocks.Sizes) (k) : Z.figure x k = if k = n then s else 0 := figure ..
  obtain ⟨g, a, -, -, b⟩ := onto_at (X := X) (x := x) e reads ⟨ok, cards, some⟩ (holding cards ((raw.append (R' := {}) ⟨rfl, rfl, rfl, rfl⟩).within_axes (exact.lie 1)) by_door) (absurd shown) (by
    unfold Blocks.Lawful; rw [z, facts, shown]
    refine ⟨⟨fun _ _ _ _ c _ => by simp only [x]; split_ifs <;> omega, fun _ _ _ _ _ _ => by simp only [x, Blocks.Sizes.sunk]; split <;> simp, fun k _ => ⟨fun _ => ?_, fun u t m => ?_⟩⟩, fun j _ => by simp, nofun, nofun⟩ <;> rw [fig]
    · change _ ∧ _ < (S.vocabulary : ℤ); split <;> omega
    · rw [if_pos (by unfold Blocks.Sizes.kind at u; split_ifs at u <;> first | assumption | omega)]; simp only [s, show S.start = t from m]; rfl)
  exact ⟨g, a, b fit (absurd spots)⟩
end Consts
