-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Tensor.lean is sound. -/
import FV.Lower.Tensor
import FV.Sound.Contract
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}

theorem tensors_ok : (tensors R).Sound R ν := by
  intro j
  cases R
  case E | late | G | L => exact .pure (by simp)
  rw [tensors]
  split; swap; exact .pure (by simp)
  rename_i m x y z first
  mb need_ok => _ ⟨lo, hi, apart⟩
  extract_lets rest test
  have parts : j.fs.Perm ((⟨.tensor m, [x, y, z]⟩ :: rest.filter test) ++ rest.filter (!test ·)) :=
    (first ▸ List.filter_append_perm Fac.isTensor j.fs).symm.trans ((List.filter_append_perm test rest).symm.cons _)
  generalize rest.filter test = on at *
  mb scattered_ok => w hw
  mb m.times_ok ν w => matrix hm
  refine .map ((Job.summed_ok (R := .F) parts fun e he => ?_).mono fun _ h => by simp [h])
  have entries (t) (ht : t ∈ Finset.range m.depth) : m.entry ν (x.val e).toNat (y.val e).toNat t * (ν w).f t =
      sumOver z.vars (fun a => m.entry ν (x.val e).toNat (y.val e).toNat t * if z.val a = t then product .F ν on a else 0) e := by
    rw [KL.sumOver_mul, ← hw e he t (Finset.mem_range.1 ht)]; simp [KL.flat, KL.tops]
  rw [product_cons, product_nil, mul_one]
  refine (hm (x.val e).toNat (y.val e).toNat).trans ?_
  rw [Finset.sum_congr rfl entries, ← KL.sumOver_sum]
  refine KL.sumOver_congr _ he fun a ha same => ?_
  have := Lin.le_hi ha z; have := Lin.lo_le ha z
  rw [Finset.sum_eq_single_of_mem (z.val a).toNat (Finset.mem_range.2 (by omega)) fun t _ ne => by rw [if_neg (by omega), mul_zero], if_pos (by omega),
    ← Lin.val_congr (a := x) fun v hv => same v fun h => (apart v h).1 hv, ← Lin.val_congr (a := y) fun v hv => same v fun h => (apart v h).2 hv]
  rfl
end FV.Low
