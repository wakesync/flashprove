-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Cb/Gen/CodeListRSAtProofs.lean: the subspaces "agrees on A with a polynomial of degree at most k"
(`onRSSub`). Shortened copy, as Cb/Gen/CodeListRSAt.lean.

This file does not prove the statement on codes. Its
source: Theorem 4.6 of the full version (ePrint 2025/2055) of a paper published at STOC 2026; the
theorem is not in the proceedings, which state the plain form (their Theorem 1.5). (More on the
source, of which no full proof was checked for this library: the head of
Cb/Gen/CodeListRS.lean.)
-/
import Mathlib.FieldTheory.Finite.Extension
import Cb.Gen.CodeListRS
import Mathlib.Algebra.Order.Chebyshev
import Cb.Ld.LdRelRowsEAbsProofs

set_option autoImplicit false

namespace Cb
open Prob Polynomial

/-- The words that agree on A with a polynomial of degree at most k: a subspace. -/
def onRSSub {K : Type} [Field K] {n : ℕ} (x : Fin n → K) (k : ℕ) (A : Finset (Fin n)) :
    Submodule K (Fin n → K) where
  carrier := {u | OnRS x k u A}
  zero_mem' :=
    ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun j _ => by rw [eval_zero]; rfl⟩
  add_mem' := fun {a b} ⟨p, hp, ha⟩ ⟨q, hq, hb⟩ =>
    ⟨p + q, lt_of_le_of_lt (degree_add_le p q) (max_lt hp hq),
      fun j hj => by rw [eval_add, ← ha j hj, ← hb j hj]; rfl⟩
  smul_mem' := fun c a ⟨p, hp, ha⟩ =>
    ⟨c • p, lt_of_le_of_lt (degree_smul_le c p) hp, fun j hj => by rw [eval_smul, ← ha j hj]; rfl⟩
end Cb
