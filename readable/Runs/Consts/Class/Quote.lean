-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Reach
/- A class's line-up, one-time rules and lists as closed terms, in pieces of 256. -/
open Lean Elab Command KL KL.Bridge KL.Spec KL.Ends
namespace Consts
deriving instance ToExpr for Spec.Ix
deriving instance ToExpr for Spec.Ex
deriving instance ToExpr for Narrow.Word
deriving instance ToExpr for Narrow.Size
deriving instance ToExpr for Narrow.Place
deriving instance ToExpr for Narrow.Line
/-- key_k_i are the pieces of part k, key_k their list, keys the list of all pieces, and key flattens it. -/
def inParts {α : Type} [ToExpr α] (n : Lean.Name) (key : String) (parts : List (List α)) : CoreM Unit := do
  let T := toTypeExpr (List α); let mut all := []
  for (l, k) in parts.zipIdx do
    let cs ← (l.toChunks 256).zipIdx.mapM fun (c, i) => do let m := n.str s!"{key}_{k}_{i}"; quoted m c; pure (mkConst m)
    define (n.str s!"{key}_{k}") (toTypeExpr (List (List α))) (listOf T cs); all := all ++ cs
  define (n.str (key ++ "s")) (toTypeExpr (List (List α))) (listOf T all)
  define (n.str key) T (mkApp2 (mkConst ``List.flatten [0]) (toTypeExpr α) (mkConst (n.str (key ++ "s"))))
  logInfo m!"{key}: {parts.map (·.length)}"
def chunked {α : Type} [ToExpr α] (n : Lean.Name) (key : String) (l : List α) : CoreM Unit := inParts n key [l]
def manner : Manner := ⟨28, true, 0, 0, 0, true, true, false, none, {}, some 262143⟩
def classData (n : Lean.Name) (P : Menu.Depth) (D : Llama.Dial) (axes : List String) : CoreM Unit := do
  let once := ((Menu.lined D oneSlot).at oneSlot manner).branch.once; let A := (Menu.laws (Menu.families D)).more once
  let fs := Menu.families D; let parts := Menu.common fs :: fs.map (·.once) ++ [(Narrow.more (Menu.levers D) ((Menu.narrowing D).getD [])).rules, (Menu.budgeting P.budgets D).rules]
  let ends := ((Menu.lined D oneSlot).at oneSlot manner).once
  unless once.zero = parts.flatMap (·.zero) ++ ends.zero ∧ once.within = parts.flatMap (·.within) ++ ends.within ∧ once.bits.isEmpty do throwError "parts"
  inParts n "bodyZero" (parts.map (·.zero)); inParts n "bodyWithin" (parts.map (·.within)); quoted (n.str "endsZero") ends.zero; quoted (n.str "endsWithin") ends.within
  chunked n "gated" Cards.gated; chunked n "shape" (Menu.shapes D); chunked n "ungated" (Menu.ungated D)
  chunked n "run" A.runs; chunked n "need" A.needs; quoted (n.str "ones") A.ones; quoted (n.str "line") ((Menu.narrowing D).getD []); chunked n "absorber" (absorbers once)
  for (x, k) in axes.zipIdx do quoted (n.str s!"axes{k}") ((x.splitOn ";").map fun y => let l := y.splitOn; (l.head!, l.tail.map String.toNat!))
end Consts
