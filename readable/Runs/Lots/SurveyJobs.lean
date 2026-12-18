-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Jobs
import Lots.Read
import Lots.SurveyLines
/- A survey as closed terms, and its tests in small pieces. -/
open Lean Elab Meta Command KL KL.Bridge KL.Spec KL.Lots
namespace Consts
deriving instance ToExpr for Live
deriving instance ToExpr for Yard
deriving instance ToExpr for Lots.Book
deriving instance ToExpr, Hashable for Lots.Rule
deriving instance ToExpr, Hashable for Sum
def Gives {α β : Type} (f : α → List (Option β)) (g : ℕ → Option β) (l : List α) (k : List ℕ) : Prop := l.flatMap f = (k.filterMap g).map some
theorem gives_flat {α β : Type} {f : α → List (Option β)} {g l k ls ks} (a : Gives f g l k) (b : Gives f g ls.flatten ks.flatten) : Gives f g (l :: ls).flatten (k :: ks).flatten := by
  rw [Gives, List.flatten_cons, List.flatten_cons, List.flatMap_append, List.filterMap_append, List.map_append, a, b]
/-- keys are pieces of 128. Returns the numbers that lie behind the last entry. -/
def inShort {α : Type} [ToExpr α] (n : Lean.Name) (key : String) (l : List (List α)) : CoreM (List ℕ) := do
  define (n.str key) (toTypeExpr (List (List α))) (listOf (toTypeExpr (List α)) (← l.zipIdx.mapM fun (c, i) => do let m := n.str s!"{key}_{i}"; quoted m c; pure (mkConst m)))
  pure ((List.range (128 * l.length)).drop l.flatten.length)
def surveyData (n : Lean.Name) (S : Survey) (file : System.FilePath) (share : ℕ) : CoreM Unit := do
  let text ← IO.FS.readFile file; let heard := ((Packed.filed S.row share text).toChunks 256).map (·.flatMap (told S.row) |>.filterMap id)
  let want := (S.rules ++ S.yards.flatMap Yard.rules).map .inl ++ (heard.flatten.filterMap (·.getRight?)).mergeSort.eraseReps.map .inr
  let at' := Std.HashMap.ofList want.zipIdx; let said := Std.HashSet.ofList heard.flatten
  unless heard.flatten.all at'.contains ∧ want.all said.contains ∧ at'.size = want.length do
    logError m!"{toExpr ((heard.flatten.filter (!at'.contains ·)).take 9, (want.filter (!said.contains ·)).take 9)}"
  discard <| inShort n "heard" (heard.map (·.map (at'.getD · 0)) ++ [← inShort n "wants" (want.toChunks 128)])
  let mates (kind : Char) (i : ℕ) (l : List ℕ) := (((records text kind).map (·.2)).mergeSort (· ≤ ·)).map (l.idxOf ·[i]!)
  quoted (n.str "yardAt") (mates 'G' 7 (S.yards.map (·.hot))); quoted (n.str "yardPast") (← inShort n "yards" (S.yards.toChunks 128))
  quoted (n.str "bookAt") (mates 'P' 1 (S.books.map (·.words))); quoted (n.str "bookPast") (← inShort n "books" (S.books.toChunks 128))
  chunked n "rule" S.rules; quoted (n.str "masks") S.masks
  let flat (t : Lean.Name) (k : String) := mkApp2 (mkConst ``List.flatten [0]) (mkConst t) (mkConst (n.str k))
  define (n.str "survey") (mkConst ``Survey) (mkApp5 (mkConst ``Survey.mk) (toExpr S.row) (mkConst (n.str "masks")) (flat ``Yard "yards") (flat ``Lots.Book "books") (mkConst (n.str "rule")))
theorem surveyed {C : Site} {row masks yards books rule filed wants} {heard : List (List ℕ)} {y y' b b' : List ℕ} : let S : Survey := ⟨row, masks, yards.flatten, books.flatten, rule⟩
    Gives (told row) (entryAt wants) filed heard.flatten → (C.regions.zip y).all (mated C.yard yards) = true → (C.pages.zip b).all (mated C.book books) = true →
    wanted C S = wants.flatten → masks = C.marks.toList.map (fun g => (g.1.c, g.1.top + 1)) →
    (reachAll wants heard.flatten && C.labelled.all (·.length ≤ 4096) && (reachAll yards (y ++ y') && reachAll books (b ++ b')) && ((y'.filterMap (entryAt yards)).isEmpty &&
      (b'.filterMap (entryAt books)).isEmpty) && (C.regions.length == y.length && C.pages.length == b.length)) = true →
    Lined C S filed ∧ ∀ g ∈ C.marks.toList, (g.1.c, g.1.top + 1) ∈ S.masks := fun u v w x z k => by
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at k
  exact ⟨lined u x k.1.1.1.1 k.1.1.1.2 (mated_ok v k.2.1 k.1.1.2.1 k.1.2.1) (mated_ok w k.2.2 k.1.1.2.2 k.1.2.2), fun _ m => z ▸ List.mem_map_of_mem m⟩
def surveyFacts (n : Lean.Name) : J Expr := do
  let c (k : String) := mkConst (n.str k); let parts (k : String) : J _ := return members (← getConstInfo (n.str k)).value!
  let head := mkAppN (mkConst ``surveyed) ((["site", "masks", "yards", "books", "rule", "filed", "wants", "heard", "yardAt", "yardPast", "bookAt", "bookPast"].map c).insertIdx 1
    ((← getConstInfo (n.str "survey")).value!.getArg! 0)).toArray
  let types ← forallBoundedTelescope (← zetaReduce (← inferType head)) (some 6) fun xs _ => xs.mapM (inferType ·)
  let same (t : Expr) := job (t.getArg! 0) (t.getArg! 1) (t.getArg! 2)
  let list (n k : ℕ) (t : Expr) := let t := t.getArg! 1; overRuns (t.getArg! 0) (t.getArg! 2) (t.getArg! 1) (.replicate n k)
  let gives (t : Expr) : J Expr := do
    let a := t.getAppArgs.take 4; let T := mkApp (mkConst ``List [0]) a[0]!; let N := toTypeExpr (List ℕ); let ks ← parts "heard"
    let one (l k : Expr) : J Expr := do same (← unfoldDefinition (mkApp2 t.appFn!.appFn! l k))
    let last := listOf N [ks.getLast!]
    Prod.fst <$> ((← parts "fileds").zip ks).foldrM (init := (← one (listOf a[0]! []) (← mkAppM ``List.flatten #[last]), listOf T [], last)) fun (l, k) (pf, ls, ks) =>
      return (mkAppN (mkConst ``gives_flat) (a ++ #[l, k, ls, ks, ← one l k, pf]), mkApp3 (mkConst ``List.cons [0]) T l ls, mkApp3 (mkConst ``List.cons [0]) N k ks)
  return mkAppN head #[← gives types[0]!, ← list 19 4 types[1]!, ← list 40 10 types[2]!, ← same types[3]!, ← same types[4]!, ← same types[5]!]
elab "#surveyed " n:ident i:num of:num : command => liftTermElabM do
  for ((t, a, b), k) in (← ((surveyFacts n.getId).run (n.getId.str "survey")).run #[]).2.zipIdx do if k % of.getNat = i.getNat then
    addDecl (.thmDecl { name := (n.getId.str "survey").str s!"piece{k}", levelParams := [], type := mkApp3 (mkConst ``Eq [1]) t a b, value := mkApp2 (mkConst ``Eq.refl [1]) t a })
/-- lined: the survey's lines are the published ones, and it has all masks. -/
elab "#surveyed " n:ident : command => liftTermElabM do
  let value := (← ((surveyFacts n.getId).run (n.getId.str "survey")).run #[]).1
  addDecl (.thmDecl { name := n.getId.str "lined", levelParams := [], type := ← inferType value, value })
end Consts
