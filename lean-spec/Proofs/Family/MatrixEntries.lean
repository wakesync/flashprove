-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Fixing
import Statements.Code.JudgePrograms
import Statements.Code.Slots
import Statements.Code.Earlier.PlainSlots
import Proofs.Checks.Basics
import Proofs.Checks.TopRules
import Proofs.Earlier.HeldProofs
import Proofs.Earlier.Published

/-! Matrices with the same codeword have the same entries. -/

noncomputable section
namespace Proofs.Family
open Statements Polynomial

theorem blocks_inj {α β} {n} {f g : α → List β} : ∀ {l : List α}, (∀ a, (f a).length = n ∧ (g a).length = n) → l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a
  | [], _, _ => nofun
  | a :: l, len, e => by
    obtain ⟨x, y⟩ := List.append_inj (List.flatMap_cons.symm.trans (e.trans List.flatMap_cons)) ((len a).1.trans (len a).2.symm)
    exact List.forall_mem_cons.2 ⟨x, blocks_inj len y⟩

theorem same_entries {Secret} (S : Encoding Secret) {size : MatrixSize} (few : size.columns ≤ 2 ^ 35) {M M' string}
    (e : (S.ofMatrices size).encode string M () = (S.ofMatrices size).encode string M' ()) : ∀ r < size.rows, ∀ k < size.columns, M r k = M' r k := by
  intro r hr k hk
  have : Fact modulus.Prime := ⟨HashCore.F128.p128_prime⟩
  let p (M : ℕ → ℕ → Scalar) : (ZMod modulus)[X] := ∑ k ∈ Finset.range size.columns, monomial k (M r k)
  have coeffs (M : ℕ → ℕ → Scalar) : (p M).coeff k = M r k := by simp [p, coeff_monomial, hk]
  have deg M : (p M).degree < size.columns := (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k m => (degree_monomial_le ..).trans_lt (by exact_mod_cast Finset.mem_range.1 m))
  have small (x : ZMod modulus) : x.val < 256 ^ 16 := (ZMod.val_lt x).trans (by decide +kernel)
  have at' i : (p M).eval (codePoint i) = (p M').eval (codePoint i) := by
    have := congrArg number (blocks_inj (n := 16) (fun _ => by simp [littleEndian]) (congrFun e i) r (List.mem_range.2 hr))
    rw [PlacementEq.number_le _ _ (small _), PlacementEq.number_le _ _ (small _)] at this
    simpa only [p, eval_finsetSum, eval_monomial, Finset.range_eq_Ico] using ZMod.val_injective _ this
  have inj : Set.InjOn codePoint (Finset.range size.columns) := Proofs.Plans.codePoint_eq ▸ KL.Word.point_distinct.mono fun i m => (Finset.mem_range.1 m).trans_le few
  rw [← coeffs M, ← coeffs M', eq_of_degrees_lt_of_eval_index_eq _ inj (by simpa using deg M) (by simpa using deg M') fun i _ => at' i]

end Proofs.Family
