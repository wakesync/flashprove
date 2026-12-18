-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copies for long requests in bf16. -/
import Run.FloatCopies
import Run.Roots
namespace Readable.Kernel
open Lean Meta Elab Term Command Readable.Chain
noncomputable section
def forced {α : Type} (l : List ℕ) : (List ℕ → α) → α := l.rec (· []) fun a _ r k => Quick.force (fun a => r fun l => k (a :: l)) a
theorem forced_eq {α : Type} (l) (k : List ℕ → α) : forced l k = k l := by
  induction l generalizing k with | nil => rfl | cons a l ih => exact (Quick.force_eq (fun a => forced l fun l => k (a :: l)) a).trans (ih _)
def pairsOf (n : ℕ) (f : ℕ → ℕ) (p : ℕ → ℕ → ℕ → ℕ → Bool) : List (ℕ × ℕ) := forced (List.range n) fun i => forced (i.map f) fun c =>
  let z := i.zip c; z.flatMap fun x => (z.filter fun y => p x.1 y.1 x.2 y.2).map (x.1, ·.1)
theorem pairsOf_eq (n f p) : pairsOf n f p = (List.range n ×ˢ List.range n).filter fun x => p x.1 x.2 (f x.1) (f x.2) := by
  have (l : List ℕ) : l.zip (l.map f) = l.map fun a => (a, f a) := by simpa using List.zip_map' (f := id) (g := f) (l := l)
  simp [pairsOf, forced_eq, this, SProd.sprod, List.product, List.filter_flatMap, List.flatMap_map, List.filter_map, Function.comp_def]
def groups [Far] : List (List (ℕ × ℕ)) := let chunk := (seated.flatMap (List.replicate (Model.positions / g))).toArray
  Quick.force (fun n => [pairsOf bands (chunk[·]!) fun a b x y => x = y ∧ b ≤ a, pairsOf bands (chunk[·]!) fun _ _ x y => x / n = y / n ∧ y < x]) parts
set_option Elab.async false in run_meta copies [``groups]
def _root_.Readable.Chain.tileGroups.quick := @groups.quick
theorem _root_.Readable.Chain.tileGroups.quick_eq : @tileGroups = @tileGroups.quick :=
  Eq.trans (b := @groups) (by funext; simp only [groups, Quick.force_eq, pairsOf_eq]; rfl) groups.quick_eq
#plain Far
instance {α} [Control α] : Control (InG α) := control% InG
instance {α} [Control α] [Control.Right α] : Control.Right (InG α) := rightly%
#steer Lot
instance (priority := high + 2) : Control (Array Leaf) := .unread _
instance : Control Tiling := control% Tiling tiles
instance : Control.Right Tiling := rightly%
def farWays [Far] : List Readable.Term → P (List Readable.Term) := List.mapM readStates
#steer Chain.Step Course Chain.Common Third Start Exponents Chain.Trees OnBits OnLevel OnEnds End OnPairs OnCells Switch LateClaim Due Copy AfterRootC Folded LeftOnU Folds Closing Reduced
end
set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta do
  let all := (← getEnv).constants.map₂.toList.filterMap fun (n, i) => if i.type.getForallBody.isAppOf ``Control ∧ i.isDefinition then some n else none
  copies (``Chain.batchText :: ``farWays :: all)
run_meta copies [``Sum.elim] -- once, for both gauges
end Readable.Kernel
