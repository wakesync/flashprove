-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Read
/- The weights' entries of a class's layout. They have code. -/
open Lean KL KL.Bridge KL.Spec
namespace Consts
namespace Places
/-- A number with w bits of length ahead of it, and what follows. -/
def first (w n : ℕ) : ℕ := (n.shiftRight w).mod (Nat.pow 2 (n.mod (Nat.pow 2 w)))
def rest (w n : ℕ) : ℕ := n.shiftRight (w.add (n.mod (Nat.pow 2 w)))
def put (w x y : ℕ) : ℕ := let b := if x = 0 then 0 else x.log2 + 1; b + (x + y <<< b) <<< w
/-- A list in one number. The kernel evaluates each number before it goes on. -/
noncomputable def cut {α : Type} (w : ℕ) (f : ℕ → α) (fuel : ℕ) : ℕ → List α :=
  fuel.rec (fun _ => []) fun _ ih n => n.rec [] fun k _ => ((first w k).add 1).rec (f 0) (fun x _ => f x) :: ih (rest w k)
def cut' {α : Type} (w : ℕ) (f : ℕ → α) : (fuel n : ℕ) → List α
  | fuel + 1, k + 1 => f (first w k) :: cut' w f fuel (rest w k)
  | _, _ => []
@[csimp] theorem cut_eq : @cut = @cut' := by
  funext α w f fuel; induction fuel <;> funext n <;> cases n <;> first | rfl | exact congrArg _ (congrFun ‹_› _)
def list {α : Type} (w : ℕ) (f : α → ℕ) (l : List α) : ℕ := l.foldr (fun x n => put w (f x) n + 1) 0
def lines (q : String × List ℕ) := (q.1, q.2.map (cut 7 id 99))
/-- Layer, indices at 96 bits each, groups and terms. -/
def entry : String × List ℕ → Entry
  | (key, [layer, all, groups, body]) =>
    let index (i : ℕ) : Var := ⟨(all.shiftRight (i.mul 96)).mod (2 ^ 32), (all.shiftRight ((i.mul 96).add 32)).mod (2 ^ 64)⟩
    let aff (n : ℕ) : Aff := ⟨first 7 n, cut 7 (fun x => (x.div 4096, index (x.mod 4096))) 99 (rest 7 n)⟩
    let factor (n : ℕ) : Factor := ((n.mod 2).casesOn (.tie 0) fun _ => .leaf wts, cut 12 aff 9 (n.div 2))
    let term (n : ℕ) : KL.Term := ⟨.subNatNat (first 7 n) (first 7 (rest 7 n)), cut 4 index 999 (first 16 (rest 7 (rest 7 n))), cut 12 factor 999 (rest 16 (rest 7 (rest 7 n)))⟩
    ⟨⟨.weight, layer, key⟩, cut 12 (cut 4 index 99) 99 groups, cut 20 term 9999 body⟩
  | _ => ⟨⟨.weight, 0, ""⟩, [], []⟩
def written (x : Entry) : String × List ℕ :=
  let all := (x.groups.flatten ++ x.body.flatMap fun t => (t.bound ++ varsOf t.fs).eraseDups).eraseDups; let index := (Std.HashMap.ofList (all.map fun v => (v.top, v.name)).zipIdx).getD
  let index (v : Var) := index (v.top, v.name) 0; let aff (a : Aff) := put 7 a.c (list 7 (fun q => 4096 * q.1 + index q.2) a.ms)
  (x.n.key, [x.n.layer, all.foldr (fun v n => v.top + v.name <<< 32 + n <<< 96) 0, list 12 (list 4 index) x.groups,
    list 20 (fun t => put 7 t.coef.toNat (put 7 (-t.coef).toNat (put 16 (list 4 index t.bound) (list 12 (fun f => (f.1 matches .leaf _).toNat + 2 * list 12 aff f.2) t.fs)))) x.body])
end Places
/-- Pieces key_0_i of 256, with code; keys lists them, and key flattens it. -/
def compiled (n : Lean.Name) (key : String) (l : List (String × List ℕ)) : CoreM Unit := withOptions (·.setBool `compiler.extract_closed false) do
  let α := toTypeExpr (String × List ℕ); let T := toTypeExpr (List (String × List ℕ))
  let cs ← (l.toChunks 256).zipIdx.mapM fun (c, i) => do let m := n.str s!"{key}_0_{i}"; quoted m c true; pure (mkConst m)
  define (n.str (key ++ "s")) (mkApp (mkConst ``List [0]) T) (listOf T cs) true
  define (n.str key) T (mkApp2 (mkConst ``List.flatten [0]) α (mkConst (n.str (key ++ "s")))) true
def placeData (n : Lean.Name) (file : System.FilePath) (share : ℕ) : CoreM Unit := do compiled n "place" ((Packed.filed 3144 share (← IO.FS.readFile file)).map (Places.written ·.1))
theorem mapped_cons {α β γ : Type} {f : α → γ} {g : β → γ} {a b l l'} (h : a.map f = b.map g) (t : l.flatten.map f = l'.flatten.map g) : (a :: l).flatten.map f = (b :: l').flatten.map g :=
  List.map_append.trans (h ▸ t ▸ List.map_append.symm)
open Meta Elab in
/-- l.flatten.map f = l'.flatten.map g: the kernel compares piece by piece. -/
elab "piecewise" : tactic => Tactic.liftMetaFinishingTactic fun goal => do
  let some (T, x, y) := (← instantiateMVars (← goal.getType)).eq? | throwError "no equation"
  let cut (e : Expr) : MetaM (List Expr) := do
    let mut e ← whnfD e.appArg!.appArg!; let mut out := []
    while e.isAppOfArity ``List.cons 3 do out := e.appFn!.appArg! :: out; e ← whnfD e.appArg!
    pure out
  let refl (a b : Expr) := withOptions (Elab.async.set · false) do mkAuxTheorem (← mkEq a b) (← mkEqRefl a) (cache := false)
  let none (e : Expr) := mkApp e.appFn! (mkApp e.appArg!.appFn! (listOf (mkApp T.appFn! e.appArg!.appFn!.appArg!) []))
  let pf ← ((← cut x).zip (← cut y)).foldlM (init := ← refl (none x) (none y)) fun pf (a, b) => do mkAppM ``mapped_cons #[← refl (mkApp x.appFn! a) (mkApp y.appFn! b), pf]
  goal.assign (← mkAuxTheorem (← goal.getType) pf (cache := false))
end Consts
