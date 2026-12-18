-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WideRanks.lean: the wide frame's router: gaps, ranks, shares and addresses are forced. -/
import KL.WideBounds
namespace KL.Wide
open Finset Function Spec Ints
open Nemotron hiding Layer Row cell
open Llama (shares)
variable {W W' : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data}
def Hot (W : World) (i : ℕ) (key : String) (a s t k n j : ℕ) : Prop := j < n ∧ ∀ l < n, planes W ⟨.cell, i, key⟩ [a, s, t, k, l] 0 = if l = j then 1 else 0
theorem hot_of {key} {u v : Var} (h : (oneHot B i key u v).Hold W) (H : Here B a s t e) (hv : 4 ≤ u.name ∧ 4 ≤ v.name ∧ u.name ≠ v.name ∧ v.top < 256) (k) (hk : k ≤ u.top) :
    ∃ j, Hot W i key a s t k (v.top + 1) j := by
  have H := H.update u hk hv.1
  have b : Bits (fun l => planes W ⟨.cell, i, key⟩ [a, s, t, k, l] 0) (v.top + 1) := fun l m => by
    have H := H.update v (Nat.le_of_lt_succ m) hv.2.1
    have := (h _ H.ok).bitsOf (.head _) 0 one_pos
    values [hot, H.tok, update_other hv.2.2.1] at this; exact this
  have z := (h _ H.ok).zero _ (.head _)
  rw [Ex.val_sub, H.sum v rfl (f := fun l => planes W ⟨.cell, i, key⟩ [a, s, t, k, l] 0) (fun l _ H => by values [hot, H.tok, update_other hv.2.2.1]) hv.2.1, Ex.val_one] at z
  have := b.sum
  exact b.one_hot (sub_eq_zero.1 (zero_of_le z (by omega) (by omega)))
theorem Hot.pick {key} {u v : Var} {j} (h : Hot W i key a s t (e u) (v.top + 1) j) (H : Here B a s t e) (x : Ex) (hv : 4 ≤ v.name ∧ u.name ≠ v.name := by simp) :
    (Ex.sum v ((hot B i key u v).plane 0 * x)).val W e = x.val W (update e v j) :=
  (H.sum v rfl (fun k _ H => by values [hot, H.tok, update_other hv.2]) hv.1).trans (sum_hot h.1 h.2 fun k => x.val W (update e v k))

theorem abs_exp {c : Cell} (h : Bits (c.bits W e) 252) : |(fineExp.argument c).val W e + -1| ≤ 2 ^ 40 + 2 ^ 40 * 2 ^ 12 := Placed.abs_argument (c := fineExp) h (by decide) (by decide)
theorem abs_sigmoid {c : Cell} (h : Bits (c.bits W e) 252) : |(fineSigmoid.argument c).val W e + 2 ^ 39| ≤ 2 ^ 40 + 2 ^ 40 * 2 ^ 12 := Placed.abs_argument (c := fineSigmoid) h (by decide) (by decide)
/-- What the ranks hold. -/
structure Ranked (W : World) (i a s t : ℕ) (L : ℕ → ℤ) : Prop where
  powers : ∀ k < 256, W ⟨.cell, i, "powers"⟩ [a, s, t, k] = powerOf L k ∧ |powerOf L k| ≤ 2 ^ 26
  ranks : ∀ r < 12, let b := planes W ⟨.cell, i, "ranks"⟩ [a, s, t, r]; let p := ranked (W.weights i) L r
    Bits b 284 ∧ Hot W i "picks" a s t r 256 p ∧ spell b 66 12 = sigmoidOf (W.weights i) L p ∧ spell b 78 31 = level (W.weights i) L r + 2 ^ 30 ∧ spell b 109 23 = powerOf L p
end KL.Wide
