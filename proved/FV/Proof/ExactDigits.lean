-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- exact_digits.rs computes KL.digitOf. -/
import FV.Gen.Funs
import FV.Op.View
import FV.Proof.CoinLists
open Aeneas Aeneas.Std Result Tie fv
open FV.Field (z zs)
open FV.Op.View (integer)
open KL (digitOf digitOff digitBase)
namespace FV.ExactDigits

/-- What is left above the lowest digit. -/
def next (base offset n : ℤ) : ℤ := (n + offset) / base

theorem digitBase_succ (w c s) : digitBase w (c + 1) s = digitOff w s + 2 ^ w * digitBase w c s := by
  simp only [digitBase, Finset.sum_range_succ', Finset.mul_sum, mul_zero, pow_zero, mul_one]
  rw [add_comm]; congr 2; ext j; ring

theorem digitOf_eq {w s} : ∀ {j c} (n), j < c → digitOf n w c s j = ((next (2 ^ w) (digitOff w s))^[j] n + digitOff w s) % 2 ^ w - digitOff w s
  | 0, c + 1, n, _ => by simp [digitOf, digitBase_succ, ← add_assoc]
  | j + 1, c + 1, n, h => by
    rw [Function.iterate_succ_apply, ← digitOf_eq _ (Nat.lt_of_succ_lt_succ h), digitOf, digitOf, digitBase_succ, ← add_assoc, mul_add_one, add_comm (w * j),
      pow_add, ← Int.ediv_ediv_of_nonneg (by positivity), Int.add_mul_ediv_left _ _ (by positivity), next]

theorem raised_spec (a odd) : exact_digits.raised a odd ⦃ u => (u.val : ℤ) = integer odd (z a) + 2 ^ 127 ⦄ok := by
  unfold exact_digits.raised
  ob Field.value_spec _ => v hv
  have p : HashCore.F128.p128 = 340282366920938463463374607393113505793 := HashCore.F128.p128_eq
  simp only [integer, ZMod.valMinAbs_def_pos, ← hv]
  clear hv
  split
  · step*
  · split <;> rename_i h
    · step*; rw [if_pos (by scalar_tac)]; scalar_tac
    · step*; rw [if_neg (by scalar_tac)]; scalar_tac

theorem spell_spec {out} {first base offset refill : U128} {n q : ℤ} {w s} (c : Usize) (hn : first.val = n + 2 ^ 127) (hq : 2 ^ 127 = base.val * q) (hr : refill.val = 2 ^ 127 - q)
    (hb : base.val = 2 ^ w) (ho : offset.val = digitOff w s) : exact_digits.spell out first base offset refill c ⦃ r =>
      r.val.map z = out.val.map z ++ (List.range c.val).map fun j => (digitOf n w c.val s j : Z) ⦄ok := by
  refine for_inv (fun k t => (t.2.val : ℤ) = (next base.val offset.val)^[k] n + 2 ^ 127 ∧
    t.1.val.map z = out.val.map z ++ (List.range k).map fun j => (digitOf n w c.val s j : Z)) ⟨hn, by simp⟩ ?_
  rintro i ⟨v, u⟩ - le ⟨h, done⟩
  unfold exact_digits.spell_loop.body
  for_next lt
  · ob o_add _ _ => a ha; ob o_rem _ _ => d ⟨-, hd⟩; ob Field.sub_spec _ _ => r e; ob o_push _ _ => v' hv; ob o_div _ _ => b hb'; ob o_add _ _ => u' hu; oend
    have : digitOf n w c.val s i.val = d.val - offset.val := by
      rw [digitOf_eq _ lt, hd, ha, Int.natCast_mod, Nat.cast_add, h, add_right_comm, hq, Int.add_mul_emod_self_left, ho, hb]; simp
    refine ⟨lt, ‹_›, rfl, ?_, by rw [hv, List.map_append, done, List.map_singleton, e]; simp [List.range_succ, this, z]⟩
    rw [Function.iterate_succ_apply', hu, hb'.2, ha]; push_cast
    rw [h, hr, add_right_comm _ _ (offset.val : ℤ), hq, Int.add_mul_ediv_left _ _ (by exact_mod_cast hb'.1), next]
    linear_combination -hq
  · oend; rwa [show c.val = i.val by scalar_tac] at done ⊢

@[step] theorem digits_spec (table : Slice field.F) (n width count : Usize) (signed odd) : exact_digits.digits table n width count signed odd ⦃ r =>
    CoinLists.Has z r.val (n.val * count.val) fun i => (digitOf (integer odd (zs table.val (i / count.val))) width.val count.val signed (i % count.val) : Z) ⦄ok := by
  unfold exact_digits.digits
  ob o_assert _ => _ low
  ob o_assert _ => _ high
  replace low : 0 < width.val := by scalar_tac
  replace high : width.val < 128 := by scalar_tac
  ob o_shl _ _ => base ⟨-, hb⟩
  replace hb : base.val = 2 ^ width.val := hb.trans ((congrArg (· % _) (Nat.one_shiftLeft _)).trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) high)))
  have : exact_digits.offset_of base signed ⦃ o => o.val = digitOff width.val signed ⦄ok := by
    unfold exact_digits.offset_of digitOff; split; swap; · oend; rfl
    refine ospec_mono (o_div _ _) fun o e => ?_
    obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero low.ne'
    simp [e.2, hb, hw, pow_succ]
  ob this => offset ho
  obtain ⟨q, hq⟩ : base.val ∣ 2 ^ 127 := by rw [hb]; exact pow_dvd_pow 2 (by omega)
  ob o_div _ _ => part ⟨some, hp⟩
  ob o_sub _ _ => refill hr
  replace hp : part.val = q := hp.trans ((congrArg (· / _) hq).trans (Nat.mul_div_cancel_left _ (by omega)))
  refine ospec_bind (o_mul _ _) fun _ _ => for_inv (fun k r => CoinLists.Has z r.val (k * count.val)
    fun i => (digitOf (integer odd (zs table.val (i / count.val))) width.val count.val signed (i % count.val) : Z)) (by simp [CoinLists.Has]) ?_
  rintro i v - le h
  unfold exact_digits.spelled_loop.body
  for_next lt; swap
  · oend; rwa [show n.val = i.val by scalar_tac]
  ob o_sidx _ _ => a ha; ob raised_spec _ _ => u hu
  ob spell_spec (q := q) count hu (by exact_mod_cast hq) (by rw [hr.2, Nat.cast_sub hr.1, hp]; exact congrArg (· - (q : ℤ)) (by decide)) hb ho => r e; oend
  refine ⟨lt, ‹_›, rfl, e.trans ?_⟩
  rw [h, add_one_mul, List.range_add, List.map_append, List.map_map]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have := List.mem_range.1 hj
  simp [zs, ha, mul_comm i.val, Nat.mul_add_div (show 0 < count.val by omega), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
end FV.ExactDigits
