-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- points.rs computes FV.Op.Points.eval. -/
import FV.Gen.Funs
import FV.Op.Points
import FV.Proof.Value
import FV.Proof.ExtTable
open Aeneas Aeneas.Std Result Tie fv
open HashCore (bitrev)
open HashCore.F128 (p128)
open FV.Field (z)
namespace FV.Points

/-- The root of unity of order 2 ^ 32. -/
def turn : Z := 3 ^ ((p128 - 1) / 2 ^ 32)
theorem point_eq (i) : KL.Word.point i = 3 ^ (i / 2 ^ 32) * turn ^ bitrev 32 (i % 2 ^ 32) := rfl

/-- b ^ e modulo p, for e < 2 ^ fuel. -/
def power : (fuel b e : ℕ) → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, e => power fuel (b * b % p128) (e / 2) * b ^ (e % 2) % p128
theorem power_eq : ∀ fuel b e, e < 2 ^ fuel → (power fuel b e : Z) = (b : Z) ^ e
  | 0, _, e, h => by simp [power, show e = 0 by omega]
  | fuel + 1, b, e, h => by
    rw [power, ZMod.natCast_mod, Nat.cast_mul, power_eq fuel _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ← sq, ← pow_mul,
      ← pow_add, Nat.div_add_mod]

unseal points.TURNS in
theorem turns_eq {k d} (hk : k < 8) (hd : d < 16) : Field.zs points.TURNS.val (16 * k + d) = turn ^ (bitrev 4 d * 16 ^ (7 - k)) := by
  have : ∀ k < 8, ∀ d < 16, bitrev 4 d * 16 ^ (7 - k) < 2 ^ 32 ∧
      (points.TURNS.val.getD (16 * k + d) 0#u128).val = power 32 (power 96 3 ((p128 - 1) / 2 ^ 32)) (bitrev 4 d * 16 ^ (7 - k)) := by decide +kernel
  obtain ⟨small, same⟩ := this k hk d hd
  rw [Field.zs, z, same, power_eq _ _ _ small, power_eq _ _ _ (by decide +kernel), turn, Nat.cast_ofNat]

theorem prime_point_spec (i : U64) : points.prime_point i ⦃ r => z r = KL.Word.point i.val ⦄ok := by
  unfold points.prime_point
  ob o_shr _ _ => high ⟨-, hh⟩
  simp only [lift, bind_tc_ok]
  ob Field.pow_spec _ _ => coset hc
  refine for_inv (fun k x => z x = 3 ^ (i.val / 2 ^ 32) * turn ^ (bitrev (4 * k) i.val * 16 ^ (8 - k))) ?_ fun k x _ most hx => ?_
  · rw [hc]; simp [bitrev, z, hh, Nat.shiftRight_eq_div_pow]
  have low (a) : bitrev a (i.val % 2 ^ a) = bitrev a i.val := by simpa [show ∀ t, bitrev 0 t = 0 from fun _ => rfl] using (KL.Word.bitrev_add a i.val 0).symm
  unfold points.prime_point_loop.body
  for_next h
  · replace h : k.val < 8 := h
    ob o_mul _ _ => a (ha : _ = 4 * _); ob o_shr _ _ => b ⟨-, hb⟩; ob o_rem _ _ => d ⟨-, (hd : _ = _ % 16)⟩; ob o_mul _ _ => o (ho : _ = 16 * _)
    simp only [lift, bind_tc_ok]
    ob o_add _ _ => j hj; ob o_aidx _ _ => t ht; ob Field.mul_spec _ _ => y hy
    have digit : d.val < 16 := by omega
    rw [ho, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rcases System.Platform.numBits_eq with e | e <;> simp [e] <;> omega)] at hj
    have entry : z t = _ := Eq.trans (by simp [Field.zs, ← hj, ht]) (turns_eq h digit)
    oend
    refine ⟨h, ‹_›, rfl, ?_⟩
    rw [hy, hx, entry, mul_assoc, ← pow_add, mul_add, KL.Word.bitrev_add, low, show 8 - k.val = 7 - k.val + 1 by omega, Nat.add_sub_add_right 7 1]
    have last : bitrev 4 d.val = bitrev 4 (i.val / 2 ^ (4 * k.val)) := by
      simpa [show ∀ t, bitrev 0 t = 0 from fun _ => rfl, hd, hb, ha, Nat.shiftRight_eq_div_pow] using (KL.Word.bitrev_add 4 (i.val / 2 ^ (4 * k.val)) 0).symm
    rw [last]; congr 2; ring
  · oend
    show z x = _
    rw [hx, point_eq, low, show k.val = 8 by scalar_tac]; simp

@[step] theorem run_spec (x : value.Args) (w : Slice Usize) : points.run x w ⦃ v => v.abs = Op.Points.eval x.vals (w.val.map (·.val)) ⦄ok := by
  unfold points.run
  ob Value.get_spec _ _ => v (hv : _ = x.vals.getD 0 _); ob Value.nats_spec _ => places hp
  ob o_sidx _ _ => count (hc : w.val[1]? = _); ob o_sidx _ _ => n (hn : w.val[2]? = _); ob o_sidx _ _ => which (hw : w.val[0]? = _)
  rw [Op.Points.eval, ← hv]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hc, hn, hw, Option.map_some, Option.getD_some]
  have place {s a b : Usize} (ha : places.val[s.val]? = some a) (hb : b.val = a.val % n.val) : (UScalar.cast .U64 b).val = v.abs.nat s.val % n.val := by
    simp [← Value.nat_eq hp, Field.nats, ha, hb]
  split
  · ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨hz, -⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine ospec_bind (Field.update_spec (g := fun s => KL.Word.point (v.abs.nat s % n.val)) fun s _ _ _ => ?_) fun out wrote => ?_
    · closure
      ob o_sidx _ _ => a ha; ob o_rem _ _ => b ⟨-, hb⟩
      exact place ha hb ▸ prime_point_spec _
    oend
    have length : out.val.length = count.val := wrote.length.trans ((congrArg List.length hz).trans List.length_replicate)
    rw [if_pos (by scalar_tac)]
    refine congrArg Val.prime (List.ext_getElem (l₁ := out.val.map _) (by simpa using length) fun i a b => ?_)
    simp only [List.length_map, List.length_range] at b
    simpa [Field.zs, length, b, Base.point] using wrote.entry i b
  · ob Ext.zeros_spec _ => zeros ⟨hz, -⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine ospec_bind (Ext.update_spec (g := fun s => KL.Bin.point (v.abs.nat s % n.val)) fun s _ _ _ => ?_) fun out wrote => ?_
    · closure
      ob o_sidx _ _ => a ha; ob o_rem _ _ => b ⟨-, hb⟩
      exact place ha hb ▸ Ext.point_spec _
    oend
    have length : out.val.length = count.val := wrote.length.trans hz
    rw [if_neg (by scalar_tac)]
    refine congrArg Val.binary (List.ext_getElem (l₁ := out.val.map _) (by simpa using length) fun i a b => ?_)
    simp only [List.length_map, List.length_range] at b
    simpa [Ext.es, length, b, Base.point] using wrote.entry i b
end FV.Points
