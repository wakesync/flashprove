-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums that summands stand for, and operands of moves. -/
import Direct.Twins.IndexTypes
import Direct.IndexBits
import Prover.Operands
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct
variable [Setting] {α β ι : Type}
abbrev OV := StateT Oracles.V V
abbrev lift (m : V α) : OV α := StateT.lift m
theorem lift_pure (a : α) : lift (pure a) = pure a := rfl
theorem eqAtV_eq : eqAtV = eqBy (·.val 0) := rfl
def eqArr (r : List CoinV) (n : ℕ) : ArrV :=
  ⟨[n], if n = 1 then onFirst fun _ => onNone 1 else clip (tops [n]) (onFirst fun i => onNone (eqAtV r i))⟩
theorem eqArray_eq (r n) : eqArray.V r n = pure (eqArr r n) := by unfold eqArray.V eqArr; split <;> subst_vars <;> rfl
theorem clip_lt {shape l} (f : Values) (h : List.Forall₂ (· < ·) l shape) : clip (tops shape) f l = f l :=
  if_pos (List.forall₂_map_right_iff.2 (h.imp fun _ _ => Nat.le_sub_one_of_lt))
theorem eqArr_at (r : List CoinV) {n i} (h : i < n) : eqArr (r.take (log2 n)) n [i] = eqAtV (r.take (log2 n)) i := by
  unfold eqArr; split
  · subst n; rfl
  · exact clip_lt _ (by simpa)
@[simp] theorem eqArr_size (r n) : Arr.size.V (eqArr r n) = n := mul_one n

/-- The sum that a summand stands for, if its unknown operands have all axes. -/
def worth (s : Summand.V) (ops : List Values) : F := overAll (s.dims.map (·.size)) fun is =>
  (s.known.map fun q => q.2 (q.1.map (is[·]!))).prod * (ops.map (· is)).prod
def atPoint (r : Reduced.V) (x : Values) : F := overAll (r.weights.map Arr.size.V) fun is => (is.mapIdx (Reduced.eq.V r)).prod * x is
/-- What is left of it. -/
def rest (r : Reduced.V) (ops : List Values) : F := (r.coefs.zipWith (· * atPoint r ·) ops).sum
structure Left (point : List CoinV) (s : Summand.V) (r : Reduced.V) : Prop where
  points : r.points = s.dims.map (Dim.point.V · point)
  shapes : r.weights.map (·.shape) = s.dims.map ([·.size])
  weights : ∀ a : ℕ, ∀ d ∈ s.dims[a]?, ∀ i < d.size, Reduced.eq.V r a i = eqAtV (Dim.point.V d point) i
  coefs : r.coefs.length = s.unknown.length
def onSyndromes (most b : ℕ) : Summand.V :=
  ⟨[⟨2, 6 + most⟩, ⟨3, 4 + most⟩, ⟨2 ^ b, 4⟩, ⟨16, 0⟩], [], .replicate 2 (.range 4, 1), false, none, false⟩
/-- The summands of these pages, with the number of their unknown operands. -/
inductive Used : Summand.V → ℕ → Prop
  | syndromes {most b} : b ≤ most → Used (onSyndromes most b) 2
  | byCard {n c shape known} : 2 ≤ n → (∀ q ∈ known, q.1.Sublist (.range (shape.length + 1))) → Used (unknowns.V n (c :: shape) known) n

end Readable.IndexEnd
