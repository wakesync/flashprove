-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TransformerTables.lean: eval's tables are those of the functions. -/
import KL.EvalTransformer
import KL.TransformerGlue
namespace KL.Eval.Int
theorem onBits_at (x : ℤ) (cs : List ℤ) : ∀ first, (cs.mapIdx fun i a => a * bitOf x (first + i)).sum = Spec.weigh (Spec.bit x) first cs := by
  induction cs with
  | nil => intro; rfl
  | cons c cs ih =>
    intro f; rw [List.mapIdx_cons, List.sum_cons, Spec.weigh, ← ih (f + 1)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]; rfl
theorem onBits_eq (x : ℤ) (cs) : onBits cs x = Spec.weigh (Spec.bit x) 0 cs := by
  rw [← onBits_at]; simp [onBits]
theorem zip_at (b : ℕ → ℤ) (cs : List ℤ) : ∀ (l : List ℤ) first, (∀ k, l.getD k 0 = b (first + k)) → (List.zipWith (· * ·) cs l).sum = Spec.weigh b first cs := by
  induction cs with
  | nil => intros; rfl
  | cons c cs ih =>
    intro l f h
    rcases l with _ | ⟨x, l⟩
    · have z : ∀ (cs : List ℤ) f, (∀ k, b (f + k) = 0) → Spec.weigh b f cs = 0 := by
        intro cs; induction cs with
        | nil => intros; rfl
        | cons c cs ih => intro f h; rw [Spec.weigh, ih (f + 1) fun k => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (k + 1)]; simpa using .inr (h 0)
      rw [z _ f fun k => by simpa using (h k).symm]; simp
    · rw [List.zipWith_cons_cons, List.sum_cons, Spec.weigh, ih l (f + 1) fun k => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (k + 1)]
      have := h 0; simp at this; rw [this]
theorem cells_eq (c : Ints.Cells) (h : c.coarse.length = c.size) (x : ℤ) : CellCurve.at ⟨c.units, c.gates, c.coarse, c.one, c.low, c.high⟩ c.cell x = c.step x * c.factor x := by
  have hc : ((c.unit x).elim 0 (fun u => (u.1 : ℤ))) = (c.code x : ℤ) := by unfold Ints.Cells.code; cases c.unit x <;> rfl
  unfold CellCurve.at Ints.Cells.step Ints.Cells.factor Ints.Cells.stepAt Ints.Cells.factorAt
  simp only [onBits_eq, h]
  change Spec.weigh (Spec.bit ((c.unit x).elim 0 (fun u => (u.1 : ℤ)))) 0 c.coarse * (c.one + Spec.weigh (Spec.bit (c.gap x / 2 ^ (c.cell - 6))) 0 c.low + (List.zipWith (· * ·) c.high ((List.range c.size).map (bitOf ((c.unit x).elim 0 (fun u => (u.1 : ℤ)))) ++ (if x = 0 then 1 else 0) :: c.gates.map fun g => (g.1 + Spec.weigh (Spec.bit (c.gap x / 2 ^ (c.cell - 6))) 0 g.2) / 2)).sum) = _
  rw [hc]
  refine congrArg _ (congrArg _ (zip_at _ _ _ _ fun k => ?_))
  rw [Nat.zero_add]
  unfold Ints.Cells.upper
  show (List.append _ _).getD k 0 = _
  by_cases a : k < c.size
  · rw [if_pos a]; show (_ ++ _ : List ℤ).getD k 0 = _
    rw [List.getD_append _ _ _ _ (by simpa using a)]
    rw [List.getD_eq_getElem _ _ (by simpa using a)]; simp; rfl
  · rw [if_neg a]; show (_ ++ _ : List ℤ).getD k 0 = _
    rw [List.getD_append_right _ _ _ _ (by simpa using a)]
    simp only [List.length_map, List.length_range]
    by_cases b : k = c.size
    · subst b; simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = c.size + 1 + j := ⟨k - (c.size + 1), by omega⟩
      rw [if_neg b, show c.size + 1 + j - c.size = j + 1 by omega, show c.size + 1 + j - (c.size + 1) = j by omega, List.getD_cons_succ]
      by_cases d : j < c.gates.length
      · rw [List.getD_eq_getElem _ _ (by simpa using d), List.getD_eq_getElem _ _ d]; simp
      · rw [List.getD_eq_default _ _ (by simpa using d), List.getD_eq_default _ _ (by omega)]; rfl
theorem ExpTable.at_cells {T : ExpTable} {C} (h : T.cells = some C) (x) : T.at x = C.step x * C.factor x := by
  rcases T with s | s | B
  · cases h; exact cells_eq (Ints.exp16 s) rfl x
  · cases h; exact cells_eq (Ints.exp18 s) rfl x
  · obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [ExpTable.at, e]; exact cells_eq (B.inCells c) (by simp [BitCurve.inCells, BitCurve.cellCurve, Ints.Cells.size]) x
end KL.Eval.Int
namespace KL.Eval.Transformer
open KL.Eval.Int
def formed (N : Network scheme) : Bool :=
  let E : WeightedEnds := N.ends
  E.formed && !E.unused 0 && N.layers.all fun
    | [.attention A _, .feedForward B ..] =>
      A.formed E.toEnds && B.formed E.toEnds
    | _ => false
end KL.Eval.Transformer
