-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Wires.lean is sound. -/
import FV.Lower.Wires
import FV.Sound.Bits
namespace FV.Low
variable {R : Base} {ν : Values}

namespace Wires
theorem one_ok {j : Job} {places size row value gone on off} (parts : j.fs.Perm (⟨.wire places size, [row, value]⟩ :: (on ++ off))) :
    (one R j places size row value gone on off).Post ν fun k => k.val R ν = j.val R ν := by
  mb need_ok => _ ⟨ring, pos, least, first, free⟩
  mb scattered_ok => t table
  mb emit_ok => r taken
  replace taken : ν r = Op.Far.taken (R.on ν) (ν t) (ν places) ((row.hi - row.lo).toNat + 1) row.lo.toNat size := by rcases ring with rfl | rfl <;> exact taken
  refine Job.summed_ok (on := _ :: on) parts fun e he => ?_
  refine .trans ?_ ((table e he _ (Nat.mod_lt ((ν places).nat (row.val e).toNat) pos)).trans (KL.sumOver_congr _ he fun e' he' same => ?_))
  · have := Lin.lo_le he row; have := Lin.le_hi he row
    have index : (row.add ⟨row.lo, []⟩ (-1)).val e = row.val e - row.lo := by rw [Lin.val_add]; simp [Lin.val, sub_eq_add_neg]
    rw [product_cons, product_nil, mul_one, Fac.val_table, index, taken, Op.Far.taken, Val.tab_table _ (by omega),
      show row.lo.toNat + (row.val e - row.lo).toNat = (row.val e).toNat by omega]
    simp [KL.flat, KL.tops]
  · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (least.trans (Lin.lo_le he' _))
    have : row.val e' = row.val e := Lin.val_congr fun v hv => same v (free v hv)
    simp only [hy, Nat.cast_inj]
    simp [Fac.val, Kind.val, hy, this]

theorem all_ok : ∀ fuel, (all R fuel).Sound R ν
  | 0, _ => .throw
  | fuel + 1, j => by
    have parts := Bits.divide_perm (j.fs.map (·.kind matches .wire ..)) j.fs
    unfold all
    split; swap; exact .pure (by simp)
    erw [‹Bits.divide _ _ = _›] at parts
    dsimp only; split
    · exact .map ((one_ok (parts.trans ((Bits.divide_perm ..).cons _))).mono fun _ h => by simp [h])
    refine .ite (fun _ => .ite (fun _ => cutAt_ok.andThen (all_ok fuel) j) fun _ => ?_) fun _ => .ite (fun _ => cutAt_ok.andThen (all_ok fuel) j) fun _ => .throw
    mb Contract.table_ok (R := R) (lay := fun n js => (all R fuel).all js >>= layPlain R n)
      (fun _ js => ((all_ok fuel).all js).bind fun _ same => layPlain_ok.mono fun _ h i hi => same ▸ h i hi) (one_mul _).le => r table
    refine .map ((Job.summed_ok (R := R) (on := _ :: _) (parts.trans ((Bits.divide_perm ..).cons _)) fun e he => ?_).mono fun _ h => by simp [h])
    rw [product_cons, product_nil, mul_one, Fac.val_table, Lin.val_radix he]
    exact .trans (by simp) ((table e he 0 one_pos).trans (congrFun (congrArg _ (funext fun _ => if_pos rfl)) e))
end Wires

theorem wires_ok : (wires R).Sound R ν := fun j => .ite (fun _ => Wires.all_ok _ j) fun _ => .pure (by simp)
end FV.Low
