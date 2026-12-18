-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lists of constraints that many runs test. -/
import Run.Numbers
namespace Readable.Kernel
open Lean Meta
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in set_option Elab.async false in
run_meta do
  let _ : ToExpr ℕ := ⟨mkRawNatLit, mkConst ``Nat⟩
  let _ : ToExpr ℤ := ⟨fun | .ofNat n => mkApp (mkConst ``Int.ofNat) (toExpr n) | .negSucc n => mkApp (mkConst ``Int.negSucc) (toExpr n), mkConst ``Int⟩
  let all : List (List FormPairs) ← IO.ofExcept (Json.parse (← IO.FS.readFile "Runs/Run/lists.json") >>= fromJson?)
  let add (name : Name) (value : Expr) := do addDecl (.defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }); pure (mkConst name)
  discard <| add `Lists.quick.all (← mkListLit (toTypeExpr (List FormPairs)) (← all.zipIdx.mapM fun (l, i) => add (.num `Lists.quick i) (toExpr l)))
  discard <| (Quick.copy (fun _ => false) `Lists ``rising).run' {}
def lists : MetaM (List Expr) := return ((← getConstInfoDefn `Lists.quick.all).value.listLit?.map (·.2)).getD []
elab "#rise " i:num " / " n:num : command => Elab.Command.liftTermElabM <| withOptions (fun o => Elab.async.set (maxHeartbeats.set o 0) false) do
  for (l, k) in (← lists).zipIdx do if k % n.getNat = i.getNat then
    addDecl (.thmDecl { name := l.constName! ++ `ok, levelParams := [], type := ← mkEq (mkApp (mkConst `Lists.Readable.rising.quick) l) (toExpr true), value := ← mkEqRefl (toExpr true) })
    Quick.note s!"{l} {← IO.monoMsNow}"
end Readable.Kernel
