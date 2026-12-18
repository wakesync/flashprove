-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Mark.lean: the mark of a build, which kept files and lines carry. Not proved. -/
import Lean
namespace KL.Main
open Lean Meta
/-- A checksum of a term and of the definitions that it reaches outside Lean and Mathlib, without their names, types and proofs. -/
partial def checksum (own : Name → Bool) (here : Bool) (depth : Nat) (e : Expr) : StateRefT (Std.HashMap (Expr × Nat × Bool) UInt64) MetaM UInt64 := do
  let key := if e.isConst || e.isFVar then (e, 0, false) else (e, depth, here)
  if let some h := (← get)[key]? then return h
  let all (d : Nat) (h : UInt64) (a : Array Expr) := a.foldlM (fun h x => do let y ← checksum own here d x; pure (if y = 0 then h else if h = 0 then y else mixHash h y)) h
  let gone (e : Expr) : MetaM Bool := do let t ← inferType e; isProp t <||> isTypeFormerType t
  let h : UInt64 ← if ← gone e then pure (0 : UInt64) else match e with
    | .lam .. | .letE .. => lambdaLetTelescope e fun xs b => do
      let xs ← xs.filterM (not <$> gone ·)
      for (x, i) in xs.zipIdx depth do modify (·.insert (x, 0, false) (mixHash 1 (hash i)))
      all (depth + xs.size) 0 (xs ++ (← xs.filterMapM (·.fvarId!.getValue? true)).push b)
    | .app .. => all depth 0 (#[e.getAppFn] ++ e.getAppArgs)
    | .proj _ i b => all depth (mixHash 3 (hash i)) #[b]
    | .mdata _ b => checksum own here depth b
    | .const n l => if !own n then pure (hash n) else do
      modify (·.insert key 4); let env ← getEnv
      let fast := ((Compiler.CSimp.ext.getState env).map.find? n).map (mkConst ·.toDeclName l)
      match (env.find? (Compiler.mkUnsafeRecName n)).getD (← getConstInfo n) with
      | .ctorInfo c => pure (mixHash 5 (hash (c.cidx, c.numFields)))
      | .recInfo r => pure (mixHash 6 (hash (r.rules.map (·.nfields))))
      | c => if fast.isSome && isNoncomputable env n then all 0 0 fast.toArray else all 0 (← checksum own (env.getModuleIdxFor? n).isNone 0 (c.instantiateValueLevelParams! l true)) fast.toArray
    | .lit (.strVal s) => pure (if here then 7 else hash s)
    | .lit (.natVal n) => pure (mixHash 8 (hash (toString n)))
    | _ => pure 9
  modify (·.insert key h); return h
/-- The checksum of a program, but for the texts in its own file. Builds with the same definitions share it. -/
elab "checksum% " f:ident : term => withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 100000 }) do
  let (env, beats, fresh) := (← getEnv, ← IO.getNumHeartbeats, ← getNGen)
  let own (n : Name) := (env.getModuleIdxFor? n).all (env.header.moduleNames[·]!.getRoot.toString ∉ ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient"])
  let h ← (checksum own true 0 (mkConst (← realizeGlobalConstNoOverload f))).run' {}
  IO.setNumHeartbeats beats; setNGen fresh; resetCache; return mkStrLit (toString (mixHash (hash Lean.versionString) h))
/-- The checksum that a program is given. -/
class Built where sum : String
end KL.Main
