-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Doors
/- The tests of a site in small pieces, dealt to several modules and joined in one. -/
open Lean Elab Meta Command KL KL.Bridge KL.Spec KL.Lots
namespace Consts
theorem equal_piece {α : Type} {l l' : List α} (a k b : ℕ) (e : Nat.beq (a + k) b = true) (h : (l.drop a).take k = (l'.drop a).take k) (t : l.drop b = l'.drop b) : l.drop a = l'.drop a := by
  cases Nat.eq_of_beq_eq_true e; rw [← List.take_append_drop k (l.drop a), h, List.drop_drop, t, ← List.drop_drop, List.take_append_drop]
theorem all_flat {α : Type} {p : α → Bool} {l : List α} {ls} (a : l.all p = true) (b : ls.flatten.all p = true) : (l :: ls).flatten.all p = true := by rw [List.flatten_cons, List.all_append, a, b]; rfl
/-- The pieces so far, each a = b. -/
abbrev J := ReaderT Lean.Name (StateRefT (Array (Expr × Expr × Expr)) MetaM)
def job (t a b : Expr) : J Expr := do let k := (← get).size; modify (·.push (t, a, b)); pure (mkConst ((← read).str s!"piece{k}"))
def truth (b : Expr) : J Expr := job (mkConst ``Bool) b (mkConst ``true)
def so : Expr := reflBoolTrue
partial def overTree (α p T : Expr) : J Expr := do
  if let .const c _ := T then if let (``Lots.Tree.node, #[_, l@(.const _ []), x, r]) := (← getConstInfo c).value!.getAppFnArgs then
    return mkAppN (mkConst ``Lots.Tree.all_node) #[α, p, l, r, x, ← overTree α p l, ← truth (mkApp p x), ← overTree α p r]
  truth (mkApp3 (mkConst ``Lots.Tree.all) α p T)
def cut (α l : Expr) (a : ℕ) (k : Option ℕ := none) : Expr := let d := mkApp3 (mkConst ``List.drop [0]) α (mkRawNatLit a) l; k.elim d fun k => mkApp3 (mkConst ``List.take [0]) α (mkRawNatLit k) d
def overRuns (α p l : Expr) (sizes : List ℕ) : J Expr := do
  let all x := mkApp3 (mkConst ``List.all [0]) α x p
  (sizes.zip (sizes.scanl (· + ·) 0)).foldrM (fun (k, a) pf => return mkAppN (mkConst ``piece) #[α, l, p, mkRawNatLit a, mkRawNatLit k, mkRawNatLit (a + k), so, ← truth (all (cut α l a k)), pf]) (← truth (all (cut α l sizes.sum)))
def equal (α l l' : Expr) (n k : ℕ) : J Expr := do
  let T := mkApp (mkConst ``List [0]) α
  (List.range n).foldrM (fun j pf => return mkAppN (mkConst ``equal_piece) #[α, l, l', mkRawNatLit (j * k), mkRawNatLit k, mkRawNatLit (j * k + k), so, ← job T (cut α l (j * k) k) (cut α l' (j * k) k), pf]) (← job T (cut α l (n * k)) (cut α l' (n * k)))
partial def members (l : Expr) : List Expr := match l.getAppFnArgs with | (``List.cons, #[_, x, t]) => x :: members t | _ => []
/-- Pieces of about so much weight. -/
def overFlat (α p : Expr) (ls : Lean.Name) (most : ℕ) (weight : Expr → ℕ) : J Expr := do
  let T := mkApp (mkConst ``List [0]) α
  Prod.fst <$> (members (← getConstInfo ls).value!).foldrM (init := (so, listOf T [])) fun l (pf, t) => do
    let sizes := (members (← getConstInfo l.constName!).value!).foldl (fun (done, k, w) x => if 0 < k ∧ most < w + weight x then (k :: done, 1, weight x) else (done, k + 1, w + weight x)) ([], 0, 0)
    pure (mkAppN (mkConst ``all_flat) #[α, p, l, t, ← overRuns α p l sizes.1.reverse, pf], mkApp3 (mkConst ``List.cons [0]) T l t)
def facts : J (List (String × Expr × Expr)) := do
  let n ← read; let c (k : String) := mkConst (n.str k); let C := c "site"; let m := mkConst ``HashCore.F128.p128
  let types ← forallTelescope (← inferType (mkApp4 (mkConst ``Site.Passes.mk) C m (c "ones") (c "gated"))) fun xs _ => xs.mapM fun x => return (← inferType x).appFn!.appArg!
  let tree (i : ℕ) (k : String) := let t := types[i]!; overTree (t.getArg! 0) (t.getArg! 1) (c k)
  let list (t : Expr) (n k : ℕ) := overRuns (t.getArg! 0) (t.getArg! 2) (t.getArg! 1) (.replicate n k)
  let flat (t : Expr) (k : String) (most : ℕ) (w : Expr → ℕ) := overFlat (t.getArg! 0) (t.getArg! 2) (n.str k) most w
  let passes := mkAppN (mkConst ``Site.Passes.mk) #[C, m, c "ones", c "gated", ← truth types[0]!, ← tree 1 "lots_", ← flat types[2]! "gateds" 99 fun x => (members x.appArg!.appArg!).length ^ 3,
    ← tree 3 "marks_", ← list types[4]! 9 50, ← list types[5]! 25 3, ← list types[6]! 6 100]
  let own := mkApp (mkConst ``Site.demands) C; let all (l : String) (p : Expr) := mkAppM ``List.all #[c l, p]; let yes t := mkEq t (mkConst ``true)
  let loose := mkApp2 (mkConst ``Site.ordered) (mkApp (mkConst ``Site.loose) C) (listOf (mkConst ``Nm) [])
  let lie ← all "axes" (mkApp2 (mkConst ``seated) (c "seats_") (c "fileds")); let filed ← all "filed" (mkApp2 (mkConst ``Site.filed) C m); let dark ← all "filed" (mkApp (mkConst ``dark) (c "sketches"))
  let free ← withLocalDeclD `q (← inferType (c "ungated")).appArg! fun q => do all "ungated" (← mkLambdaFVars #[q] (mkApp2 (mkConst ``Site.free) C (← mkAppM ``Nm.mk #[mkConst ``Kind.weight, ← mkAppM ``Prod.fst #[q], ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[q]]])))
  pure [("passes", mkApp4 (mkConst ``Site.Passes) C m (c "ones") (c "gated"), passes), ("demands_eq", ← mkEq own (c "demands"), ← equal (mkConst ``Lots.Demand) own (c "demands") 99 5), ("lying", ← yes lie, ← list lie 48 2),
    ("loosely", ← yes loose, ← truth loose), ("freed", ← yes free, ← list free 5 250), ("alike", ← yes filed, ← flat filed "fileds" 12000 (·.sizeWithoutSharing)), ("darkened", ← yes dark, ← flat dark "fileds" 256 fun _ => 1)]
elab "#pieces " n:ident i:num of:num : command => liftTermElabM do
  let (_, all) ← (facts.run n.getId).run #[]
  for ((t, a, b), k) in all.zipIdx do if k % of.getNat = i.getNat then
    try addDecl (.thmDecl { name := n.getId.str s!"piece{k}", levelParams := [], type := mkApp3 (mkConst ``Eq [1]) t a b, value := mkApp2 (mkConst ``Eq.refl [1]) t a })
    catch _ => logError m!"piece {k}: {a}"
elab "#joined " n:ident : command => liftTermElabM do
  for (k, type, value) in (← (facts.run n.getId).run #[]).1 do addDecl (.thmDecl { name := n.getId.str k, levelParams := [], type, value })
end Consts
