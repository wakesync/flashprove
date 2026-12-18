-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Copies
open KL KL.Spec
namespace Consts
def tallied (H : Tally) : ℤ := volume (tops H.others) * Spec.summed H.digits (fun e => H.base ^ (radix H.digits).val e * (H.base - 1)) 0 ^ 2
#copy tallied
theorem tallied_eq : @Tally.most = @tallied := funext fun H => by
  have c (x : ℤ) (vs : List Var) : ∀ e, Spec.summed vs (fun _ => x) e = volume (tops vs) * x := by
    induction vs with | nil => simp [Spec.summed, volume, tops] | cons v vs ih => simp [Spec.summed, ih, volume, tops, mul_assoc]
  rw [tallied, ← c _ _ 0]
  refine congrArg (Spec.summed _ · _) (funext fun e => congrArg (· ^ 2) (summed_local (ws := []) (fun e e' x => ?_) nofun))
  have r {l : List Var} (h : ∀ v ∈ l, e v = e' v) : (radix l).val e = (radix l).val e' := by induction l <;> simp_all
  rw [r fun v m => x v (List.mem_append_left _ m)]
@[swift] theorem tallied_swift : @Tally.most = @Consts.Ends.Consts.tallied.swift := tallied_eq.trans Consts.Ends.Consts.tallied.swift.eq
#copy Ends.tenLimits
end Consts
