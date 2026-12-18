-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Norms along any axes, one for each index on further ones. -/
import Dyadic.Norm
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (tok each)
variable [M : Bfloat] (i : ℕ) (key numbers : String) (ixs : List Spec.Ix) (vs : List Var) (z : Spec.Dy)
def wordsOn : Bf16.Words := { Bf16.normWords batch i key with ixs }
def normExact : List Spec.Dy := let f := (wordsOn i key ixs).field
  let given k := Spec.Dy.sum Bf16.piece (weights i numbers [.num k, .on [Bf16.piece]]); let width := given 0 * .two 562
  [f "total" * .two (-266) - .sums vs (z * z) - given 1, f "step" * f "costep" - .two 223, f "mantissa" + f "spare" + 1 - 8192,
    f "factor" - (f "mantissa" + 8192) * f "step", f "low" - f "factor" * f "factor", f "high" - f "low" - (2 * f "factor" + f "step") * f "step",
    width - f "low" * f "total" - f "under", f "high" * f "total" - width - f "over" - 1]
variable [Setting] [Booked] [S : Short] {ixs vs} {D E : Dict} {g h : List Axes} {along group : Axes}
theorem Yields.normOn {name which a u v n} (b : Booked.float s!"{name}/{u}" ⟨.long, i, numbers⟩ [[quantity], [Bfloat.piece]])
    (c : Booked.float s!"{name}/{v}" n h) (V : Dict.Valid ((Bf16.word 108, [wordAxis 108]) :: (Bf16.lane, [bitLane]) :: D))
    (V' : Dict.Valid (E ++ D)) (U : Dict.Valid ((Bf16.number, [quantity]) :: (Bf16.piece, [Bfloat.piece]) :: D)) (p : along.Perm E.axes)
    (sp : Spells D ixs g) (laid : Covers g (tokens ++ group)) (bare : Bare (tokens ++ group)) :
    Yields (fun x => Based (longData M.frame batch) x.W ∧ Equals x (E ++ D) a (z.val x.W)) (norm.V name which a along group u v)
      (·.x = a) (wordNames (wordsOn i key ixs))
      (fun x => (Spec.Both.all [(wordsOn i key ixs).rules, Bf16.exactly (normExact i key numbers ixs (E.map (·.1)) z)]).Hold x.W)
      fun y x => Equals x D y.factor (((wordsOn i key ixs).field "factor").val x.W) ∧ Titled x n h 133 y.gain := by
  unfold norm.V
  refine .mono (.bind (.words (wordsOn i key ixs) (D := D) rfl (by simp [wordsOn, Bf16.normWords]; decide) V sp laid bare)
    (fun x h => h.1.mono fun q m => ?_) (names' := []) (R' := fun x => (Bf16.exactly (normExact i key numbers ixs (E.map (·.1)) z)).Hold x.W ∧ True) ?_)
    (.of_eq (List.append_nil _)) fun x _ => by simp only [both_all, List.forall_mem_cons]; simp
  · simp only [longData, List.mem_append, List.mem_cons] at m ⊢; exact m.elim (by simp +contextual) fun m => .inl (.inl (.inl (.inr m)))
  rintro ⟨t, _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | ⟨y8, _ | ⟨y9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ - <;> try exact .fail
  let f (k : String) (x : Both) := ((wordsOn i key ixs).field k).val x.W
  refine .know (fun x => List.Forall₂ (Equals x D · <| f · x) [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9]
    ["mantissa", "spare", "step", "costep", "factor", "low", "high", "total", "under", "over"]) (fun x h => ?_) (.reading b fun w _ _ => ?_)
  · have := h.2.2
    rw [show (starts _).zip _ = [(0, 1), (1, 1), (2, 7), (9, 7), (16, 8), (24, 15), (39, 15), (54, 18), (72, 18), (90, 18)] by decide] at this
    simp only [List.forall₂_cons, wordsOn, Bf16.normWords, List.forall_mem_cons, Prod.mk.injEq, Nat.reduceEqDiff, false_and, false_imp_iff, true_and,
      and_true, forall_true_left, List.not_mem_nil, implies_true, List.Forall₂.nil] at this ⊢
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := this
    exact ⟨a0.equals sp, a1.equals sp, a2.equals sp, a3.equals sp, a4.equals sp, a5.equals sp, a6.equals sp, a7.equals sp, a8.equals sp, a9.equals sp⟩
  have given (k) (le : k ≤ 1) x (h : Titled x ⟨.long, i, numbers⟩ [[quantity], [Bfloat.piece]] 133 w) :
      Equals x D (Tensor.summed.V (Tensor.fix.V w [quantity] k) [Bfloat.piece])
        ((Spec.Dy.sum Bf16.piece (weights i numbers [.num k, .on [Bf16.piece]])).val x.W) :=
    (Equals.sum _ ((h.equals (ixs := each [Bf16.number, Bf16.piece]) (.one (.head _) (.one (.tail _ (.head _)) .nil))).fix _ U le) U.tail).congr
      fun _ _ _ => by simp [weights, Bf16.long, Dy.val_leaf]
  refine .mono (names := [] ++ []) (.bind (.exacts (V'.sub (List.sublist_append_right ..)) ?_) (fun _ => id) fun _ _ => .reading c fun _ _ _ => .pure rfl fun x h => ⟨?_, h.2⟩) .rfl fun _ _ => .rfl
  swap; · have := h.1.1.1.2; simp only [List.forall₂_cons] at this; exact this.2.2.2.2.1
  unfold normExact; dsimp only
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))) <;> rintro x ⟨⟨⟨⟨-, s⟩, -⟩, k⟩, t⟩ <;>
    simp only [List.forall₂_cons] at k <;> obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, -⟩ := k <;>
    have g0 := given 0 zero_le_one x t <;> have g1 := given 1 le_rfl x t <;>
    have q := Equals.sums E (z := z * z) ((s.mul s).congr fun _ _ _ => by rw [Dy.val_mul]) V' p <;> equals_at η e m <;> simp [f] <;> norm_num
end Readable.Direct.Dy
