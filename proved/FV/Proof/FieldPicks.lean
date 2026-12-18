-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- field_picks.rs: sums in the prime field of entries that bytes or bits pick. -/
import FV.Proof.FieldDigits
import FV.Gen.Funs
open Aeneas Aeneas.Std Result Tie fv Finset FV.Field
namespace FV.FieldPicks
open FV.FieldDigits
variable (out : Slice field.F) (o d rows len : Usize) (bytes : field_digits.Rows)

theorem residue_spec {x v} (h : Exact x v) : field_picks.residue x ⦃ r => z r = v ⦄ok := by
  unfold field_picks.residue; ob h.number => ⟨a, b⟩ e; exact e ▸ of_192_spec a b

theorem add_totals_spec {totals : Slice field_digits.Digits} {v : ℕ → ℕ} {g : ℕ → Z} (h : ∀ i x, totals.val[i]? = some x → Exact x (v i)) (e : ∀ i, v i = g i) :
    field_picks.add_totals out o d rows totals ⦃ r => Added out.val r.val (spread o.val d.val rows.val g) ⦄ok := by
  refine accumulate_spec fun i x _ => ?_
  closure; ob (o_sidx _ _) => t ht; ob (residue_spec (h _ _ ht)) => y hy; exact e _ ▸ hy ▸ add_spec x y

@[step] theorem add_picks_spec (size : Usize) (tables : Slice field.F) (first : Usize) :
    field_picks.add_picks out o d rows len size tables first bytes ⦃ r => Added out.val r.val (spread o.val d.val rows.val fun i =>
      ∑ k ∈ range len.val, zs tables.val (first.val + size.val * k + bytes.byte i k % size.val)) ⦄ok := by
  unfold field_picks.add_picks; ob (pick_totals_spec _ _ _ _ _ _) => v h
  exact add_totals_spec _ _ _ _ ((o_deref v).symm ▸ h) fun i => by simp only [Nat.cast_sum, cast_nats]

@[step] theorem add_subsets_spec (w : field_loop.View) :
    field_picks.add_subsets out o d rows len w bytes ⦃ r => Added out.val r.val (spread o.val d.val rows.val fun i =>
      ∑ b ∈ range (8 * len.val), bitAt (bytes.byte i) b * w.z b) ⦄ok := by
  unfold field_picks.add_subsets; ob (subset_totals_spec _ _ _ _) => v h
  exact add_totals_spec _ _ _ _ ((o_deref v).symm ▸ h) fun i => by
    simp only [Nat.cast_sum, Nat.cast_mul, field_loop.View.word, cast_nats, field_loop.View.z]

end FV.FieldPicks
