-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layout of the function in bf16. -/
import Direct.LaidInside
import Protocol.Floats.Laid
namespace Readable.Bfloat
open KL
variable [M : Bfloat]
open List in
def fits (words : ℕ → List (String × List Spec.Ix)) (more : List (String × List ℕ)) (oracles : List (String × List Model.Shape)) : Bool := let names := (weightNames words more).map (·.1); let all := (spots words more oracles).map (·.2)
  (all.all (·.fits M.cards (M.rowLength / 4 / M.cards)) ∧ apart all M.cards (M.cards * (stackFrame oracles).rows.sum)) ∧
  names.Nodup ∧ names ~ (outline oracles).flatten.map (·.1)
variable {words more oracles}
theorem laying (h : ∀ i, ∀ q ∈ words i, q.1 ≠ "unused" ∧ q.1 ≠ "tidy") (g : ∀ q ∈ more, q.1 ≠ "unused" ∧ q.1 ≠ "tidy") :
    Laying (weightNames words more) oracles (layout oracles) [4] M.cards (M.rowLength / 4 / M.cards) (laid words more oracles) :=
  ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 (List.forall_mem_append.2 ⟨by simp, fun q m => ⟨rfl, g q m⟩⟩), List.forall_mem_flatMap.2 fun i _ => List.forall_mem_map.2 fun q m => ⟨rfl, h i q m⟩⟩, ((List.perm_insertionSort ..).map _).trans (.of_eq (by simp only [List.map_map]; rfl))⟩
theorem words_named (i) : ∀ q ∈ Bf16.words M.frame i, q.1 ≠ "unused" ∧ q.1 ≠ "tidy" := by
  unfold Bf16.words Bf16.shapes; split <;> split <;> simp [Bf16.firstShapes, Bf16.expertShapes, Bf16.loneShapes, Bf16.farShapes]
theorem mixed_named (S : Bf16.Mix.Sizes) (i) : ∀ q ∈ (S.plan M.frame).shapes i, q.1 ≠ "unused" ∧ q.1 ≠ "tidy" :=
  List.forall_mem_append.2 ⟨fun q m => words_named i q (List.mem_append_left _ m), by
    simp [Bf16.Mix.Sizes.plan, Bf16.Mix.Scan.part, Bf16.Mix.Experts.part, Bf16.Mix.Scan.shapes, Bf16.Mix.Scan.matrices, Bf16.Mix.Experts.shapes]⟩
theorem fitted (fit : fits words more oracles) : Fitting (weightNames words more) oracles (layout oracles) [4] M.cards (M.rowLength / 4 / M.cards) (M.cards * (stackFrame oracles).rows.sum) :=
  let ⟨⟨a, b⟩, c, d⟩ := of_decide_eq_true fit; ⟨List.forall_mem_map.1 (List.all_eq_true.1 a), b, c, d⟩
theorem all_laid : oracles.length ≤ (layout oracles).length := by simp [layout, layOracles]
theorem columns_le : M.cards * [4].prod * (M.rowLength / 4 / M.cards) ≤ M.rowLength := by
  rw [Nat.div_div_eq_div_mul, mul_comm 4]; exact Nat.mul_div_le ..
end Readable.Bfloat
