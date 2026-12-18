-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Integers
import Statements.Code.Matrices
import Statements.Code.Placements
import KL.Bridge
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The tensors of a matrix.** The verifier description has a _tensor layout_, which lists tensors (`Tensors`). Each has terms (`KL.Term`) and, for each of its indices, a list of variables. Index $\ell_i$ stands for the $\ell_i$-th assignment to its variables, in lexicographic order. The entry at $\ell$ is the value of the terms (`valueOfTerms`) at these assignments, where every array is the matrix, read as the integer nearest to $0$. All other entries are $0$. The first tensor of a name counts. -/
def tensorsOf (layout : List KL.Bridge.Entry)
    (matrix : List ℕ → Scalar) : Tensors := fun layer name index =>
  (layout.find? (·.n = ⟨.weight, layer, name⟩)).elim 0 fun tensor =>
    let assignments (group : List KL.Var) : List (List ℕ) :=
      indicesWithin (group.map (·.top))
    if List.Forall₂ (fun group i => i < (assignments group).length)
        tensor.groups index then
      let values := (tensor.groups.zipWith
        (fun group i => (assignments group).getD i []) index).flatten
      (valueOfTerms (fun _ => matrix) 0 tensor.body fun v =>
        values.getD (tensor.groups.flatten.idxOf v) 0).valMinAbs
    else 0

/-! **The tensors of a safeguard.** The tensor layout marks some of its tensors as the safeguard's. They are read off the safeguard's matrix in the same way (`tensorsOf`). -/
def safeguardTensorsOf (layout : List KL.Bridge.Entry)
    (matrix : List ℕ → Scalar) : Tensors :=
  tensorsOf ((layout.filter (·.n.kind = .guard)).map
    fun tensor => { tensor with n.kind := .weight }) matrix

end Statements
