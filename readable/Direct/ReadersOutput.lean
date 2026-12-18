-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The check of a private output as one sum over the holder's places. -/
import Direct.Twins.Output
import Direct.Readers
noncomputable section
namespace Readable.Direct
open KL Model Finset
variable [Setting] [M : Outline] {Q : Seating.V} {x : Output.V} {own : String → Own} {h : Holder} {k : CoinV} {vectors : List (List CoinV)} {sent : LeafV}
omit M in
theorem hold_check {read} : OwnCheck.hold.V (Output.check.V Q x own k vectors sent) read = Output.atHolder.V Q x (read <| own ·) 1 := by
  obtain ⟨u, -, e⟩ := overAll_digits (sizes Q.names)
  have this (n : ℕ) : ∑ i ∈ range (Readable.volume Q.names * n), read (own x.holder) [Readable.volume Q.names * x.first + i] =
      ∑ s ∈ range n, ∑ i ∈ range (Readable.volume Q.names), read (own x.holder) [Readable.volume Q.names * (x.first + s) + i] := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [mul_add, mul_one, sum_range_add, ih, sum_range_one, mul_zero, zero_add, add_assoc]
  refine (this _).trans (sum_congr rfl fun s _ => ?_)
  exact (e fun i _ => read (own x.holder) [Readable.volume Q.names * (x.first + s) + i]).symm.trans (congrArg _ (funext fun _ => (mul_one _).symm))
theorem passes_check (fits : Output.fits.V Q x own) (apart : Output.apart.V x own) (size : k.size = x.parts.length) :
    Passes (own "verdict") (Output.check.V Q x own k vectors sent) h ↔ Output.atHolder.V Q x (h.read <| own ·) (fun s names => h 0 [] +
      (x.parts.zipIdx.map fun p => k p.2 * weighedBy.V ((x.groups.zip vectors).take p.1.2.1) (h (own p.1.1).number)).sum -
      Q.received (x.groups ≠ []) (x.first + s) names fun c i => sent [c, Readable.volume Q.apart * s + i]) = 0 := by
  refine Eq.congr_left ?_
  rw [OwnCheck.whole.V, hold_check]
  simp only [Output.check.V, Output.atHolder.V, ite_self, mul_comm (Finset.sum ..), mul_sum, ← overAll_mul, ← sum_add_distrib, ← overAll_add]
  refine sum_congr rfl fun s _ => congrArg _ (funext fun is => ?_)
  unfold Output.apart.V at apart
  split at apart <;> rename_i bits
  · obtain ⟨⟨_, _, a⟩, e, ⟨⟩⟩ := List.map_eq_singleton_iff.1 (of_decide_eq_true apart)
    simp [bits, e, size, Holder.read, weighedBy.V, CoinV.entry]; ring
  rw [if_neg bits, if_neg bits, if_pos (by rfl), List.map_congr_left (g := fun p => k p.2 * weighedBy.V ((x.groups.zip vectors).take p.1.2.1) (h (own p.1.1).number)) fun p m => ?_]
  · simp only [Holder.read, Pi.one_apply]; ring
  have m := List.fst_mem_of_mem_zipIdx m
  rw [if_pos ⟨(of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true fits).2.2.2.2 _ m)).2.2, of_decide_eq_true (List.all_eq_true.1 apart _ m)⟩]; rfl
end Readable.Direct
