-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecBeside.lean: rules that read only some names. -/
import KL.SpecFed
import KL.SpecLateTotal
namespace KL.Spec
open Finset
/-- Cells filled in the second world are those of the first. -/
theorem Fills.beside {N Q} (h : Fills N Q) (hn : ∀ n, N n → n.kind ≠ .long) : Fill N fun L => ∀ W : World, (∀ n, n.kind ≠ .long → L n = W n) → Q W :=
  let ⟨V, s, v⟩ := h; ⟨V, fun n l _ => s n l, fun _ a W b => v W fun n m => (b n (hn n m)).symm.trans (a n m)⟩
/-- All names that the rules read are of this sort. -/
def Rules.only (R : Rules) (p : Nm → Bool) : Bool := (R.zero.all (·.names.all p)) && R.bits.all (p ·.1.table) && R.within.all (p ·.1)
def Both.reads (R : Both) (p : Nm → Bool) : Bool :=
  R.plain.only p && (R.exact.zero.all (·.ex.names.all p)) && (R.exact.sized.all (·.1.ex.names.all p)) && R.exact.limbs.all fun q => p ⟨.long, q.1, q.2.1⟩ && p ⟨.weight, q.1, q.2.1⟩
variable {p : Nm → Bool} {W V : World} (same : ∀ n, p n → V n = W n)
include same
theorem Rules.Hold.alike {R : Rules} (a : R.only p) (h : R.Hold W) : R.Hold V := fun e o => by
  simp only [Rules.only, Bool.and_eq_true, List.all_eq_true] at a
  exact ⟨fun x m => x.val_congr e (fun n k => same n (a.1.1 x m n k)) ▸ (h e o).zero x m, fun q m => by simpa only [Cell.bits, same _ (a.1.2 q m)] using (h e o).bits q m, fun q m => same _ (a.2 q m) ▸ (h e o).within q m⟩
theorem Both.Hold.alike {R : Both} (a : R.reads p) (h : R.Hold W) : R.Hold V := fun e o => by
  simp only [Both.reads, Bool.and_eq_true, List.all_eq_true] at a
  have v (x : Dy) (k : ∀ n ∈ x.ex.names, p n) : x.val V e = x.val W e := by rw [Dy.val, x.ex.val_congr e fun n m => same n (k n m)]; rfl
  exact ⟨Rules.Hold.alike same a.1.1.1 (fun e o => (h e o).plain) e o, fun x m => v x (a.1.1.2 x m) ▸ (h e o).exact.zero x m, fun x m => v x.1 (a.1.2 x m) ▸ (h e o).exact.sized x m,
    fun q m => by rw [same _ (a.2 q m).1, same _ (a.2 q m).2]; exact (h e o).exact.limbs q m⟩
end KL.Spec
