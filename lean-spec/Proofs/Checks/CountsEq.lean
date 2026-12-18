-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.TopRules
import Proofs.Earlier.Anchors
import Proofs.Earlier.MasterService
open Statements KL.Klv
namespace Counts
variable (T : Papers) (X : Scrolls)
theorem opened_eq (ms f) : symbolsOpened ms f = KL.asked ms f := by
  unfold symbolsOpened KL.asked KL.queried
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases m <;> try exact Nat.zero_add _
    rename_i g _ _ _ _; by_cases h : g = f <;> simp [h]
theorem opens_eq : batchOpens T = Scrolls.opens T.pair := by
  simp only [batchOpens, opened_eq]; exact congrArg _ (Nat.max_zero _).symm
theorem left_eq (g l f) (small : f < 4294967296) : tailsLeft T X g l f =
    Scrolls.room (listedOneTimeProgram T X g l).data (T.programs (if g then T.guard else T.model)) (listedOneTimeProgram T X g l).moves.1 f := by
  simp only [tailsLeft, Scrolls.room, KL.View.points, KL.View.weight, KL.width, small, if_true, opened_eq, List.countP_eq_length_filter, one_mul]
  rw [Nat.add_comm (KL.asked _ f) (_ * _), Nat.add_comm 2 (Option.getD ..)]; cases g <;> rfl
theorem serves_eq : batchesPerCopy T X = X.serves T.pair := by
  simp only [batchesPerCopy, opens_eq, left_eq T X _ _ 6 (by decide)]; rfl
theorem renews_eq (n m) : AllowsLinks T X n m ↔ honestLinks T X ∧ (n ≤ 2 ^ 15 ∧ n * Scrolls.reads T.pair ≤ X.spare T.pair) ∧ m ≤ X.serves T.pair := by
  have r : Scrolls.reads T.pair = max (KL.asked (listedOneTimeProgram T X false true).moves.1 1) (KL.asked (listedOneTimeProgram T X true true).moves.1 1) := congrArg _ (Nat.max_zero _)
  simp only [AllowsLinks, serves_eq, opened_eq, left_eq T X _ _ 1 (by decide), r]; rfl
end Counts
