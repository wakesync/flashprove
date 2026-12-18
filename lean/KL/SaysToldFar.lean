-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysToldFar.lean: the bit check's rule of long bf16 programs, for card 14. -/
import KL.SaysTold
import KL.FarTop
namespace KL.Says
open KL.Ends Spec Finset
variable (X : Far.Whole)
/-- The tables lie on chunks. -/
def farCells : Model := { X.S with verdictBits := X.ends.verdictBits }
def farSeat : Seat := ⟨X.ends.toTerms, fun said => X.totals "reveal" "verdict" (X.starts * said (.num 0))⟩
variable {X} in
theorem far_reads (ok : X.ok) (flat : X.packed = false) {D} (all : ∀ W, Based D W → Based X.late.data W) : (farSeat X).Reads (farCells X) D X.requests := by
  refine ⟨fun W said e N => by simp [farSeat, Far.Whole.totals, Far.Whole.held, N], fun i lt => ?_⟩
  have B := ok.2.2.1; have p := B.2.2.2.2.1; have n := ok.2.2.2.1.2.1; rw [if_neg (by simp [flat])] at n
  have s := B.seat_lt (n := i * X.B.parts) (by rw [n]; exact Nat.mul_lt_mul_of_pos_right lt p)
  refine ⟨_, _, 0, ⟨s.1, s.2, B.rows_pos⟩, nofun, fun W said x e d he N v => ?_⟩
  obtain ⟨A, h, -⟩ := ok.fixed flat lt (all W d)
  refine (A.totals A.toLaid (h.symm ▸ N) he (fun j => if j = 0 then x else 0) fun y o _ r => ?_).trans (by rw [sum_ite_eq', if_pos (mem_range.2 p)])
  obtain ⟨c, t, -⟩ : y X.S.card < _ ∧ y X.S.slot < _ ∧ _ := A.spot o 0
  obtain ⟨-, y1, y2, -⟩ := A.row ⟨c, t, B.rows_pos⟩ r
  simp only [Ex.val_mul, datum, Ex.val_leaf, Nemotron.vals_each, List.map, (A.pairs ⟨c, t⟩ ⟨c, t⟩).2.2]
  split_ifs with z; swap; · exact zero_mul _
  rw [z, zero_mul, zero_add] at y1 y2
  rw [one_mul]; exact v y _ (y1.trans (by simp [Far.Whole.cardAt])) (y2.trans (by simp [Far.Whole.slotAt])) rfl
end KL.Says
