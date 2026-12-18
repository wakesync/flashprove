-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the gauge of advice needs for long requests. -/
import Run.Advice
import Run.Large
namespace Readable.Advised
twinA Kernel.farWays
end Readable.Advised
namespace Readable.Kernel.Advice
noncomputable instance started : Control Advised.Chain.Start.V := control% Advised.Chain.Start.V
instance : Control.Right Advised.Chain.Start.V := rightly%
noncomputable def onTable {β} (t : Hashed) (l : List (Hashed × β)) := (nearBy (·.1.id) t.id 12 l).filter (·.1 = t)
theorem onTable_eq {β} (t) (l : List (Hashed × β)) : l.filter (·.1 = t) = onTable t l := (filter_nearBy _ _ (fun _ h => congrArg _ (of_decide_eq_true h)) ..).symm
-- As in Run/Roots.
open Lean Meta in set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta do
  let mut rules ← [``mem_times, ``onTable_eq, ``layOut.wide.eq].foldlM (·.addConst · (post := false)) ({} : SimpTheorems)
  let last := [``Chain.repeatTrees, ``Chain.switch, ``Chain.waitingRoot]
  for n in [``commitRoot, ``commitWithFolded, ``foldRoots, ``hashTables, ``Chain.weighGroup, ``Chain.weighGroups] ++ last do
    let c := Advised.here n ++ `V; let d ← getConstInfoDefn c; let wide := c ++ `wide
    let (r, _) ← simp d.value (← Simp.mkContext { Simp.neutralConfig with beta := true } #[rules] (← getSimpCongrTheorems))
    addDecl (.defnDecl { d with name := wide, value := r.expr, all := [wide] })
    addDecl (.thmDecl { name := wide ++ `eq, levelParams := [], type := ← mkEq (mkConst c) (mkConst wide), value := ← r.getProof })
    if n ∉ last then rules ← rules.addConst (wide ++ `eq) else
      copies [wide]
      addDecl (.defnDecl { d with name := c ++ `quick, value := mkConst (wide ++ `quick), hints := .abbrev, all := [c ++ `quick] })
      addDecl (.thmDecl { name := c ++ `quick_eq, levelParams := [], type := ← mkEq (mkConst c) (mkConst (c ++ `quick)), value := ← mkEqTrans (mkConst (wide ++ `eq)) (mkConst (wide ++ `quick_eq)) })
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``Advised.Kernel.farWays.V, ``started, ``Advised.Chain.batchText.V]
end Readable.Kernel.Advice
