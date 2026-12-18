-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Exp.lean is sound. -/
import FV.Lower.Exp
namespace FV.Low
open Finset (range)
variable {ν : Values}

theorem Exp.sum_rows {K : Type} [AddCommMonoid K] (f : ℕ → K) (m : ℕ) : ∀ n, ∑ a ∈ range n, ∑ b ∈ range m, f (a * m + b) = ∑ i ∈ range (n * m), f i
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_rows f m n, Nat.succ_mul, Finset.sum_range_add]

theorem Exp.product_eq {I J X k : ℕ} (b c : Val) (lt : k < I * J * X) :
    (Op.Sum.sum .L [b, c] (productWords I J X)).tab .L k = b.tab .L (k / X) * c.tab .L (k / X % J * X + k % X) := by
  have nest : Op.Sum.nestsOf (productWords I J X) = [⟨3, 0, 0, (0, 0, 0, 0), [(I, J * X, J, 0, 0), (J, X, 1, X, 0), (X, 1, 0, 1, 0)]⟩] := by
    simp [Op.Sum.nestsOf, productWords, Op.Sum.readNests, Op.Sum.readNest, Op.Sum.readAt, Op.Sum.readLoop, List.range_succ]
  let f (i : ℕ) := if i = k then b.tab .L (i / X) * c.tab .L (i / X % J * X + i % X) else 0
  refine (Val.tab_table _ lt).trans (.trans (b := ∑ i ∈ range (I * J * X), f i) ?_ (by simp [f, lt]))
  rw [← sum_rows f, ← sum_rows fun r => ∑ x ∈ range X, f (r * X + x), nest]
  simp only [Op.Sum.added, Op.Sum.Nest.val, Op.Sum.through, add_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hj hx
  have row : ((i * J + j) * X + x) / X = i * J + j := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]
  simp only [f, row, Nat.mul_add_mod_of_lt hx, Nat.mul_add_mod_of_lt hj]
  simp [Op.Sum.term, add_mul, mul_assoc]

theorem exponentiated_ok {logs n} : (exponentiated logs n).Post ν fun r => ∀ i < n, (ν r).tab .G i = KL.Gf.exp ((ν logs).tab .L i) := by
  mb M.Post.any => i -
  dsimp only
  generalize i.words.getD 6 0 = I, i.words.getD 10 0 = J, i.words.getD 14 0 = X, i.args.getD 0 0 = b, i.args.getD 1 0 = c
  refine .ite ?_ fun _ => emit_ok.mono fun r e i hi => by rw [e]; exact Val.tab_table (R := .G) (fun i => KL.Gf.exp ((ν logs).tab .L i)) hi
  rintro ⟨-, -, rfl⟩
  mb emit_ok => same product
  mb need_ok => _ rfl
  refine emit_ok.mono fun r e k lt => ?_
  rw [e, product]
  exact (Val.tab_table (R := .G) (fun k => KL.Gf.exp ((ν b).tab .L (k / X) * (ν c).tab .L (k / X % J * X + k % X))) lt).trans
    (congrArg KL.Gf.exp (Exp.product_eq _ _ lt).symm)
end FV.Low
