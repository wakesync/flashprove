-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A tensor times a vector in its last index is a matrix. -/
import FV.Lower.Contract
namespace FV.Low

def Fac.isTensor (f : Fac) : Bool := f.kind matches .tensor _

/-- Turns a job's one factor of the kind tensor into a matrix. -/
def tensors : Base → Pass
  | .E, j | .late _, j | .G, j | .L, j => pure [j]
  | .F, j => match j.fs.filter Fac.isTensor with
    | [⟨.tensor m, [x, y, z]⟩] => do
      need (0 ≤ z.lo ∧ z.hi < m.depth ∧ ∀ v ∈ z.vars, v ∉ x.vars ∧ v ∉ y.vars) s!"a tensor's last index isn't its own: {j}"
      let rest := j.fs.filter (!·.isTensor)
      let test (f : Fac) := f.vars.any (· ∈ z.vars)
      let w ← scattered .F (rest.filter test) z.vars [] z m.depth
      let matrix ← m.times w
      ([·]) <$> j.summed z.vars [⟨.matrix matrix, [x, y]⟩] (rest.filter (!test ·))
    | _ => pure [j]
end FV.Low
