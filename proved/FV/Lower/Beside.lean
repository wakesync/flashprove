-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Each job with a check matrix walks the whole matrix. So the leaves beside one are laid, since writing them out would multiply the jobs. -/
import FV.Lower.Terms
namespace FV.Low

def Leaf.isHeavy : Leaf → Bool | .unlaid _ _ js => js.any (·.fs.any Fac.isTensor) | _ => false

def Known.laid (k : Known) (i : ℕ) : M Known := match k.leaves[i]? with
  | some leaf => if (leaf matches .unlaid .F ..) && !leaf.isHeavy then (fun q => k.set i (.table q.1 q.2)) <$> dense leaf else pure k
  | none => pure k

/-- Ops.define -/
def defineBeside (k : Known) (params : List KL.Var) (body : List KL.Term) : M Leaf := do
  let read := KL.ids body
  let k ← (if read.any fun i => k.leaves[i]?.any Leaf.isHeavy then read else []).foldlM Known.laid k
  define .F k params body
end FV.Low
