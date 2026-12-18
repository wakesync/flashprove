-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexPlain.lean: each index's frame names its digest once, and the frames differ in other bytes too. -/
import KL.IndexNamed
namespace KL.Bridge
open Klv
/-- What stands before and after the name in an index's frame. -/
def around (frame : List UInt8) : List UInt8 × List UInt8 := (frame.takeWhile (· ≠ 59), (frame.dropWhile (· ≠ 59)).drop 77)
/-- The frame with these digits for the name. -/
def reindexed (frame digits : List UInt8) : List UInt8 := (around frame).1 ++ 59 :: (" indexed as ".toUTF8.toList ++ digits ++ (around frame).2)
def namesOnce (frame : List UInt8) : Bool := reindexed frame ((indexNames frame).headD []) = frame ∧ (around frame).2.head?.all (· = 59)
/-- **The check.** -/
def plainIndexes (T : Papers) : Bool := (T.index ≠ {} → namesOnce T.indexFrame) ∧ (∀ h ∈ [T.model, T.guard], h.part.near.isSome → namesOnce h.indexFrame ∧ around h.indexFrame ≠ around T.indexFrame) ∧
  (T.model.part.near.isSome → T.guard.part.near.isSome → around T.model.indexFrame ≠ around T.guard.indexFrame)
theorem indexedAs : " indexed as ".toUTF8.toList = [32, 105, 110, 100, 101, 120, 101, 100, 32, 97, 115, 32] := by decide +kernel
theorem around_reindexed {frame digits} (long : List.length digits = 64) : around (reindexed frame digits) = around frame := by
  have k : ∀ x ∈ (around frame).1, decide (x ≠ 59) = true := fun _ => List.mem_takeWhile_imp
  rw [reindexed, around, List.takeWhile_append_of_pos k, List.dropWhile_append_of_pos k, List.takeWhile_cons_of_neg (by decide), List.dropWhile_cons_of_neg (by decide), List.append_nil, List.drop_succ_cons, List.drop_left' (by rw [indexedAs]; simp [long])]
theorem names_reindexed {frame digits} (once : namesOnce frame) (plain : 32 ∉ digits ∧ 59 ∉ digits) : indexNames (reindexed frame digits) = [digits] := by
  have cut {a b : List UInt8} (n : 59 ∉ a) : (a ++ 59 :: b).splitOn 59 = a :: b.splitOn 59 := by
    induction a with
    | nil => rw [List.nil_append, List.splitOn_cons_eq_if_modifyHead, if_pos (beq_self_eq_true _)]
    | cons x a ih => rw [List.cons_append, List.splitOn_cons_eq_if_modifyHead, if_neg (by simpa using (List.ne_of_not_mem_cons n).symm), ih (List.not_mem_of_not_mem_cons n)]; rfl
  have n : 59 ∉ " indexed as ".toUTF8.toList ++ digits := by rw [indexedAs]; simp [plain.2]
  have e : ((reindexed frame digits).splitOn 59).getD 1 [] = " indexed as ".toUTF8.toList ++ digits := by
    rw [reindexed, cut fun m => by simpa using List.mem_takeWhile_imp m]
    have := (of_decide_eq_true once).2; revert this; rcases (around frame).2 with _ | ⟨x, l⟩ <;> intro k
    · rw [List.append_nil, List.splitOn_eq_singleton n]; rfl
    obtain rfl : x = 59 := by simpa using k
    rw [cut n]; rfl
  rw [indexNames, e, if_pos (List.prefix_append ..), List.drop_left' (by rw [indexedAs]; rfl), List.splitOn_eq_singleton plain.1]
theorem reindexed_own {frame digits} (once : namesOnce frame) (named : (indexNames frame).eraseDups = [digits]) : reindexed frame digits = frame := by
  have k := (of_decide_eq_true once).1; revert k named; cases indexNames frame; · exact nofun
  intro e k; rw [List.eraseDups_cons] at e; cases (List.cons.inj e).1; exact k
end KL.Bridge
