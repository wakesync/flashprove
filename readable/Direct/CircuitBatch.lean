-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 2 of the delegation, for both directions. -/
import Direct.Twins.Circuit
import Direct.IndexEndMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct Books
variable [Setting] {known k T} (B : Books known k T) (x : Meanings → F)
local notation "c" => Setting.parameters.cards
theorem boxed_at {s : SecretV} {n card i μ} (h : s.shape = [c, n]) (a : card < c) (b : i < n) : s.boxed μ [card, i] = s.at μ 1 [card, i] :=
  if_pos (by simp [h, a, b])
/-- What the gates are owed. -/
def onGatesOf (X : Circuit) (onCard onGate W : Values) : F :=
  ∑ card ∈ range c, ∑ i ∈ range X.gates, onCard [card] * onGate [i] * X.gate (wiring X) (X.byAddress W) card i
def defect (X : Circuit) (input : ℕ → F) (outputs W : Values) (card j : ℕ) : F :=
  W [card, j] - X.want (wiring X) input (X.byAddress W) Setting.parameters.direct outputs card j
variable (file unit n16 n2 n1 nx last : ℕ)
def circuitOf : Circuit := let U := 2 ^ unit
  ⟨[], 0, file, c, 2 ^ log2 (U * (n16 + n2 + n1 + nx)), U * n16, U * n2, U * n1, U * nx, last + 1, none⟩
local notation "X" => circuitOf file unit n16 n2 n1 nx last
theorem wires_eq : (X).wires = 2 ^ unit * (n16 + n2 + n1 + nx) := by simp only [circuitOf, Circuit.wires]; ring
theorem gates_eq : (X).gates = 2 ^ unit * (16 * n16 + 2 * n2 + n1) := by simp only [circuitOf, Circuit.gates]; ring
theorem batchInWires_owes {W : SecretV} {input outputs : LeafV} {tau : List CoinV} {gamma : CoinV} (hW : known W ∧ W.shape = [c, (X).wires])
    (pos : 0 < c) (fit : last < 2 ^ unit * n16) (len : tau.length = log2 (X).wires + log2 c) :
    B.Owes (fun μ => x μ - W.boxed μ [0, last] - gamma.val 0 * ∑ card ∈ range c, ∑ j ∈ range (X).wires,
        eqAtV tau ((X).cells * card + j) * defect X (input [·]) outputs (W.boxed μ) card j)
      (batchInWires.V unit n16 n2 n1 nx last W input outputs tau gamma)
      fun b y => y = fun μ => x μ + onGatesOf X b.1 b.2 (W.boxed μ) := by
  have wires := wires_eq file unit n16 n2 n1 nx last
  have split := log2_mul unit (show 0 < n16 + n2 + n1 + nx by have := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt fit); omega)
  let ω j := if j ∈ range (X).wires then gamma.val 0 * eqAtV (tau.take (log2 (X).wires)) j else 0
  have onWire (f : ℕ → F) : ∑ a ∈ range (n16 + n2 + n1 + nx), ∑ b ∈ range (2 ^ unit), gamma.val 0 *
      eqArr ((tau.drop unit).take (log2 (n16 + n2 + n1 + nx))) (n16 + n2 + n1 + nx) [a] * eqArr ((tau.drop 0).take (log2 (2 ^ unit))) (2 ^ unit) [b] *
      f (2 ^ unit * a + b) = ∑ j ∈ range (X).wires, ω j * f j := by
    rw [sum_congr (s₁ := range (X).wires) rfl fun j m => by rw [show ω j = _ from if_pos m], wires, split, mul_comm (2 ^ unit), sum_range_mul]
    refine sum_congr rfl fun a u => sum_congr rfl fun b v => ?_
    rw [eqArr_at _ (mem_range.1 u), eqArr_at _ (mem_range.1 v), eqAtV_eq, eqBy_split _ _ _ (mem_range.1 v)]
    simp [List.take_take, List.drop_take, mul_comm, mul_left_comm]
  have same a := (onWire fun j => if j = a then 1 else 0).trans (show _ = ω a by simp [ω]; omega)
  have whole (w : Values) card := onWire (w [card, ·])
  have both card (a : card ∈ range c) j (b : j ∈ range (X).wires) : gamma.val 0 * eqAtV tau ((X).cells * card + j) =
      eqArr ((tau.drop (log2 (X).wires)).take (log2 c)) c [card] * ω j := by
    rw [show ω j = _ from if_pos b, eqArr_at _ (mem_range.1 a), List.take_of_length_le (l := .drop ..) (by simp [len]), eqAtV_eq,
      show (X).cells = 2 ^ log2 (X).wires by rw [wires]; rfl, eqBy_split _ _ _ ((mem_range.1 b).trans_le (le_log2 _))]; ring
  simp only [batchInWires.V, V.define, eqFrom.V, eqArray_eq, lift_pure, pure_bind, same, whole, ← wires]
  simp only [mul_sum, ← mul_assoc (gamma.val 0)]
  replace both (f : ℕ → ℕ → F) := sum_congr rfl fun card a => sum_congr rfl fun j b => congrArg (· * f card j) (both card a j b)
  simp only [both]
  clear both whole same onWire
  generalize eqArr _ c = u
  clear_value ω
  have lt : last < (X).wires := by rw [wires]; simp only [mul_add]; omega
  have start : (X).wires - 2 ^ unit * nx = (X).sixteens + (X).twos + (X).ones := Nat.add_sub_cancel ..
  have boxed μ : -W.at μ 1 [0, last] - ∑ card ∈ range c, ∑ j ∈ range (X).wires, u [card] * (ω j * W.at μ 1 [card, j]) =
      -W.boxed μ [0, last] - ∑ card ∈ range c, u [card] * ∑ j ∈ range (X).wires, ω j * W.boxed μ [card, j] := by
    rw [boxed_at hW.2 pos lt]; simp only [mul_sum]
    exact congrArg _ (sum_congr rfl fun _ a => sum_congr rfl fun _ b => by rw [boxed_at hW.2 (mem_range.1 a) (mem_range.1 b)])
  refine B.cast (B.bind (B.claim _ _ hW.1 (by linear)) fun _ _ e => e ▸ B.bind (B.shown _ _) fun _ _ e => e ▸
    B.bind (B.shown _ _) fun _ _ e => B.pure e) fun μ => ?_
  dsimp only
  cases e : Setting.parameters.direct
  · have gates card : ∑ i ∈ range (X).gates, _ * (X).gate (wiring X) ((X).byAddress (W.boxed μ)) card i = _ := (sum_congr rfl fun i _ =>
      (add_mul ..).trans (congrArg (· + _) (add_mul ..))).trans (sum_add_distrib.trans (congrArg₂ _ (sum_add_distrib.trans (congrArg₂ _
        (sum_fanned (fan := 16) (first := 0) (n := (X).sixteens) (by unfold Circuit.gates; omega) ω _)
        (sum_fanned (fan := 2) (first := 16 * (X).sixteens) (n := (X).twos) (by unfold Circuit.gates; omega) (ω <| (X).sixteens + ·) _)))
        (sum_fanned (fan := 1) (first := 16 * (X).sixteens + 2 * (X).twos) (n := (X).ones) (by unfold Circuit.gates; omega) (ω <| (X).sixteens + (X).twos + ·) _)))
    rw [boxed, onGatesOf, sum_congr rfl fun card _ => (sum_congr rfl fun i m => ?_).trans ((mul_sum ..).symm.trans (congrArg (u [card] * ·) (gates card)))]
    · simp only [defect, Circuit.want, e, mul_assoc, mul_sub, sum_sub_distrib, ← mul_sum _ _ (u _), Bool.false_eq_true, if_false, Circuit.sum_rule, start,
        mul_add (u _), sum_add_distrib, sum_range_one, zero_add, one_mul, add_zero]
      simp only [circuitOf]; ring
    · rw [mul_assoc, clip_lt _ (by simpa [gates_eq] using m)]
      congr 2
      simp only [circuitOf, onFirst_cons, onNone_nil, Bool.false_eq_true, if_false, List.map, List.sum_cons, List.sum_nil, mul_add,
        mul_left_comm (2 ^ unit), add_assoc, mul_zero, zero_add, add_zero]
  · rw [boxed, onGatesOf, sum_eq_zero (s := range c) fun card _ => sum_eq_zero (s := range (X).gates) fun i m => by
      rw [clip_lt _ (by simpa [gates_eq] using m)]; simp]
    simp only [defect, Circuit.want, e, mul_assoc, mul_sub, mul_add (ω _), sum_sub_distrib, ← mul_sum _ _ (u _), if_true, Circuit.sum_rule, start,
      mul_add (u _), sum_add_distrib, mul_ite, mul_zero, sum_below (show (X).handed ≤ _ from lt), Circuit.gate, Circuit.read, Pi.zero_apply, sum_const_zero]
    simp only [circuitOf]; ring
end Readable.IndexEnd
