-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The words of a class, read off its rows. -/
import Direct.Rerun
import Direct.Take
noncomputable section
namespace Readable
open KL Direct
/-- The words on (number, card) that tensor 0 of k has in the matrix u. -/
def Kept.words (k : Kept) (cards run share : ℕ) (u : Values) : Values := let t := k.tensors[0]!
  clip (tops [share, cards]) fun l => u (cellOf k.first k.rows k.parts cards run t.part l[1]! (t.first + l[0]!))
/-- It has room for them among so many rows. -/
def Kept.Holds (k : Kept) (cards run share rows : ℕ) : Prop := let t := k.tensors[0]!
  k.fits cards run 512 ∧ k.tensors ≠ [] ∧ t.rows * t.pitch = share ∧ k.first + cards * k.rows ≤ rows
theorem Kept.Holds.inside {k : Kept} {cards run share rows card j} (h : k.Holds cards run share rows) (a : card < cards) (b : j < share) :
    InBox (cellOf k.first k.rows k.parts cards run k.tensors[0]!.part card (k.tensors[0]!.first + j)) [cards * run, rows] := by
  obtain ⟨fits, some, rfl, room⟩ := h
  have p := Nat.pos_of_mul_pos_left (b.trans_le' (Nat.zero_le _))
  obtain ⟨x, y, -, z⟩ := Kept.room fits (List.length_pos_iff.2 some) (Nat.div_lt_of_lt_mul (b.trans_eq (Nat.mul_comm ..))) (Nat.mod_lt j p)
  rw [add_assoc, Nat.div_add_mod] at x z
  have q := Nat.pos_of_mul_pos_left (z.trans_le' (Nat.zero_le _))
  refine .cons (below a ((Nat.mod_lt _ (Nat.pos_of_mul_pos_left (x.trans_le' (Nat.zero_le _)))).trans_le y)) (.cons ?_ .nil)
  rw [add_assoc]
  exact (Nat.add_lt_add_left (mul_comm k.rows _ ▸ below (Nat.mod_lt _ q) (Nat.div_lt_of_lt_mul (mul_comm cards _ ▸ z))) _).trans_le room
theorem Kept.Holds.congr {k : Kept} {cards run share rows u v} (h : k.Holds cards run share rows) (pos : 0 < cards ∧ 0 < share)
    (e : ∀ l, InBox l [cards * run, rows] → u l = v l) : k.words cards run share u = k.words cards run share v :=
  clip_congr fun | _, .cons a (.cons b .nil) => e _ (h.inside (Nat.lt_of_le_pred pos.1 b) (Nat.lt_of_le_pred pos.2 a))
/-- **The delegation finds the words.** -/
theorem Direct.hasWords [Setting] [Decoding] {o : Oracles.V} {k : Kept} {z : Stack.V} {u run} (m : z ∈ o.stack[k.stack]?) (limbs : 0 < z.limbs)
    (length : z.oracle.code.length = cardCount * run) (h : k.Holds cardCount run Setting.parameters.share z.oracle.rows)
    (words : wordsV = k.words cardCount run Setting.parameters.share u)
    (rows : (∀ row < z.oracle.rows, z.oracle.Good row) → ∀ l, InBox l [cardCount * run, z.oracle.rows] → stackRows z l = u l) :
    HasWords o k.plain wordsLeaf := by
  refine ⟨rfl, show clip _ wordsV = wordsV by rw [words]; exact clip_clip .., z, m, limbs, h.2.2.1, fun good card a j b => ?_⟩
  rw [read_cell, length, Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt a)]
  exact (rows good _ (h.inside a b)).trans ((congrFun words _).trans (if_pos (InBox.in (.cons b (.cons a .nil))))).symm
end Readable
