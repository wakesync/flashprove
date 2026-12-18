-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecRoom.lean: rooms on committed weights, whose sizes follow from the ranges. -/
import KL.SpecOnceFill
namespace KL.Spec
open Finset Function Nemotron

def Ix.top : Ix → ℕ | .on vs => volume (tops vs) - 1 | .num n => n
/-- A bound on the size, if only weights within their ranges are read. -/
def Ex.size (R : ℕ → List Range) : Ex → Option ℕ
  | .num c => c.natAbs
  | .leaf n ixs => ((R n.layer).find? fun r => n.kind = .weight ∧ r.key = n.key ∧ List.Forall₂ (· ≤ ·) (ixs.map Ix.top) (tops r.axes)).map fun r => max r.least.natAbs r.most.natAbs
  | .tie .. => some 1
  | .add a b => (a.size R).bind fun x => (b.size R).map (x + ·)
  | .mul a b => (a.size R).bind fun x => (b.size R).map (x * ·)
  | .sum v a => (a.size R).map ((v.top + 1) * ·)
def Ex.free : Ex → List Var
  | .num _ => [] | .leaf _ ixs => (ixs.flatMap fun | .on vs => vs | .num _ => []) | .tie a b => a.vars ++ b.vars
  | .add a b | .mul a b => a.free ++ b.free | .sum v a => a.free.filter (· ≠ v)
def ofWeights (T : Tensors) : World := fun n => T n.layer n.key
variable {R : ℕ → List Range} {W : World} {T : Tensors}
theorem radix_vars' : ∀ vs, (radix vs).vars = vs | [] => rfl | v :: vs => congrArg (v :: ·) (radix_vars' vs)
theorem Ex.val_free : ∀ (a : Ex) {e e'}, (∀ v ∈ a.free, e v = e' v) → a.val W e = a.val W e'
  | .num _, _, _, _ => rfl
  | .leaf n _, _, _, k => congrArg (W n) (List.map_congr_left fun | .num _, _ => rfl | .on vs, m => Aff.congr _ fun v p => k v (List.mem_flatMap.2 ⟨_, m, by simpa [radix_vars'] using p⟩))
  | .tie a b, _, _, k => by simp only [val, a.congr fun v m => k v (List.mem_append_left _ m), b.congr fun v m => k v (List.mem_append_right _ m)]
  | .add a b, _, _, k | .mul a b, _, _, k => by simp only [val, a.val_free fun v m => k v (List.mem_append_left _ m), b.val_free fun v m => k v (List.mem_append_right _ m)]
  | .sum v a, _, _, k => sum_congr rfl fun _ _ => a.val_free fun u p => by by_cases g : u = v; exacts [by simp [g], by simp [g, k u (List.mem_filter.2 ⟨p, by simpa using g⟩)]]

/-- No entry of a is negative. -/
structure Room where
  key : String
  axes : List Var
  limbs : ℕ
  a : Ex
def Room.rules (i : ℕ) (q : Room) : Rules := room ⟨.cell, i, q.key⟩ q.axes q.limbs q.a
def Room.Holds (q : Room) (T : Tensors) : Prop := ∀ e, Ok e → 0 ≤ q.a.val (ofWeights T) e
def Room.ok (R : ℕ → List Range) (q : Room) : Bool := (∀ v ∈ q.axes, v.name ≠ 26) ∧ q.limbs ≤ 17 ∧ q.a.free ⊆ q.axes ∧ ∃ x ∈ q.a.size R, x < 128 ^ q.limbs
end KL.Spec
