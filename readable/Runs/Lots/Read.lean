-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Raw
import Lots.Afford
import Consts.Class.Quote
/- A class's layout and its normal form, from a packed file, as closed terms. A line is a key, a count of records, and their columns in runs first*count*step. -/
open Lean Elab Meta KL KL.Bridge KL.Spec KL.Ends KL.Even KL.Lots
namespace Consts
deriving instance ToExpr for Lots.Spot
deriving instance ToExpr for Lots.Lot
deriving instance ToExpr for Lots.Mark
deriving instance ToExpr for Lots.Axis
deriving instance ToExpr for Lots.Piece
deriving instance ToExpr for Lots.Pages
deriving instance ToExpr for Lots.Tiled
deriving instance ToExpr for Lots.Region
deriving instance ToExpr for Lots.Tree
deriving instance ToExpr for Lots.Count
deriving instance ToExpr for Lots.Demand
deriving instance ToExpr for Menu.Mask
deriving instance ToExpr for Menu.Afford.Fact
deriving instance ToExpr for Menu.Afford.Kit
def records (text : String) (kind : Char) : List (String × List ℕ) := (text.splitOn "\n").flatMap fun line => match line.splitOn with
  | key :: n :: columns => if key.front ≠ kind then [] else
    let columns := columns.map fun c => ((c.splitOn ",").flatMap fun r => match (r.splitOn "*").map String.toNat! with | a :: k :: d => List.range' a k (d.headD 0) | l => l).toArray
    (List.range n.toNat!).map fun i => ((key.drop 1).toString, columns.map fun c => c.getD i (c.getD 0 0))
  | _ => []
namespace Packed
abbrev R := StateM (List ℕ)
def nat : R ℕ := modifyGet fun l => (l.headD 0, l.tail)
def many {α : Type} (f : R α) : R (List α) := do (List.range (← nat)).mapM fun _ => f
def int : R ℤ := return (1 - 2 * (← nat)) * (← nat)
def aff (vs : List Var) : R Aff := return ⟨← nat, ← many (return (← nat, vs.getD (← nat) ⟨0, 0⟩))⟩
def named (first step : ℕ) (tops : List ℕ) : List Var := tops.mapIdx fun i t => ⟨t, first + step * i⟩
def piece : R Lots.Piece := return ⟨← nat, ← many (return ⟨← nat, ← nat, ← do if (← nat) = 0 then pure none else pure (some (← nat, ← nat))⟩)⟩
variable (row share : ℕ)
/-- A tie, a leaf, or the four factors that read a word. -/
def factors (vs : List Var) : R (List Factor) := do
  let kind ← nat
  if kind < 2 then return [(if kind = 0 then .tie 0 else .leaf wts, [← aff vs, ← aff vs])]
  let i ← nat; let v j := vs.getD (i + j) ⟨0, 0⟩; let card ← nat; let u : Aff := ⟨0, [(512, v 0), (1, v 1)]⟩
  pure [(.tie 0, [← aff vs, u]), (.tie 0, [u, ⟨0, [(share, v 2), (1, v 3)]⟩]), (.tie 0, [var (v 2), ⟨0, [(1, v 4), (1, v 5)]⟩]), (.leaf wts, [shift (2 ^ 25 * card) (v 3), ⟨row, [(8, v 5), (1, v 4)]⟩])]
def term (free : List Var) : R KL.Term := do
  let c ← int; let bound := named (← nat) (← nat) ((← many nat).flatMap fun n => if n = 0 then [share / 512 - 1, 511, 0, share - 1, 7, 0] else [n - 1])
  pure ⟨c, bound, (← many (factors row share (free ++ bound))).flatten⟩
/-- The published entries of the weights, with hints for their test. -/
def filed (text : String) : List (Entry × ℕ × Cuts) := let var' (n : ℕ) : R Var := return ⟨← nat, n + (← nat)⟩
  let all := ((records text 'E').map fun (key, l) => StateT.run' (s := l) (m := Id) do
      let i ← nat; let layer ← nat; let k ← nat; let groups ← many (many (var' 0)); pure (i, (⟨⟨.weight, layer, key⟩, groups, ← many (term row share groups.flatten)⟩ : Entry), k, ([] : Cuts))) ++
    (records text 'Y').map fun (_, l) => StateT.run' (s := l) (m := Id) do
      let i ← nat; let layer ← nat; let k ← nat; let free ← many (var' 0); let cs ← many (return (free.getD (← nat) ⟨0, 0⟩, ← many (var' (2 ^ 55))))
      pure (i, (⟨⟨.weight, layer, "tidy"⟩, [], ← many (term row share free)⟩ : Entry), k, cs)
  (all.mergeSort (·.1 ≤ ·.1)).map (·.2)
def lot (key : String) : R Lots.Lot := do
  let n : Nm := ⟨.weight, ← nat, key⟩; let rank ← nat; let rule ← nat; let tops ← many (many nat); let vs := named (2 ^ 44) 1 tops.flatten
  let spots ← many do
    let c ← nat; let bound := named (2 ^ 50) 1 (← many nat); let a := aff (vs ++ bound)
    pure (0, (c : ℤ), (⟨bound, (← many (factors 0 0 (vs ++ bound))).flatten, ← many (return (.leaf wts, [← a, num row])), ← a, ← a, ← do if (← nat) = 0 then pure none else pure (some (← nat, ← nat, ← many a))⟩ : Lots.Spot))
  let body ← many do let c ← int; let bound := named (2 ^ 50) 1 (← many nat); pure (⟨c, bound, (← many (factors 0 0 (vs ++ bound))).flatten⟩ : KL.Term)
  pure ⟨n, (tops.map (·.length)).splitLengths vs, spots, body, Lots.code n, 0, rank, if rule = 0 then none else some (rule - 1), none, [], false⟩
end Packed
instance {α} : Inhabited (Lots.Tree α) := ⟨.nil⟩
partial def planted {α : Type} (a : Array α) : Lots.Tree α := let k := a.size / 2; a[k]?.elim .nil (.node (planted (a.extract 0 k)) · (planted (a.extract (k + 1) a.size)))
/-- Subtrees of up to so many entries have names of their own. -/
partial def quotedTree {α : Type} [ToExpr α] (n : Lean.Name) (leaf : ℕ) (a : Array α) : CoreM Unit := do
  if a.size ≤ leaf then quoted n (planted a) else
    let k := a.size / 2
    let some x := a[k]? | throwError "empty"
    quotedTree (n.appendAfter "l") leaf (a.extract 0 k); quotedTree (n.appendAfter "r") leaf (a.extract (k + 1) a.size)
    define n (toTypeExpr (Lots.Tree α)) (mkApp4 (mkConst ``Lots.Tree.node) (toTypeExpr α) (mkConst (n.appendAfter "l")) (toExpr x) (mkConst (n.appendAfter "r")))
def hints {α : Type} (pieces : List (List α)) : List (α × ℕ) := pieces.zipIdx.flatMap fun (l, i) => l.zipIdx.map fun (x, j) => (x, 4096 * i + j)
def grouped {α β : Type} [BEq α] [Hashable α] (l : List (α × β)) : Std.HashMap α (List β) := l.foldr (fun q h => h.insert q.1 (q.2 :: h.getD q.1 [])) {}
def placesOf (ts : List KL.Term) : List Plot := let o := (bare ts).flatMap fun t => (Ev.grow quick ([] : List _) none 99 [] t).map Ev.tidy
  (o.head?.bind (leaves · |>.head?)).elim [] fun (a, b) => (a.vars.findSome? fun y => (o.mapM (Site.run a b y)).map (·.map fun q => ⟨[], a.sub (Function.update var y (shift q.1 q.2)), b⟩)).getD [⟨[], a, b⟩]
open Packed in
def siteOf (P : Menu.Depth) (D : Llama.Dial) (A : Laws) (text : String) (row share : ℕ) (filed : List (Entry × ℕ × Cuts)) : Site := Id.run do
  let fs := Menu.families D; let parts := Menu.common fs :: fs.map (·.once) ++ [(Narrow.more (Menu.levers D) ((Menu.narrowing D).getD [])).rules, (Menu.budgeting P.budgets D).rules]
  let ends := ((Menu.lined D oneSlot).at oneSlot manner).once; let W := 2 ^ 25
  let zero := parts.flatMap (·.zero.toChunks 256) ++ [ends.zero]; let within := parts.flatMap (·.within.toChunks 256) ++ [ends.within]
  let heads := grouped ((hints zero).filterMap fun | (.add (.leaf n _) _, k) => some (n, k) | _ => none); let ranges := grouped ((hints within).map fun (q, k) => (q.1, q.2.1, k))
  let abs := grouped ((hints zero).flatMap fun (a, k) => (absorbers ⟨[a], [], []⟩).map fun u => (u.1, u.2.1, k))
  let mut lots : Array Lots.Lot := #[]; let mut k := 0
  for x in ((records text 'T').map fun (key, l) => (lot row key).run' l).toArray.qsort (·.code < ·.code) do
    let y : Entry := ⟨x.n, x.groups, []⟩; let gated : Bool := x.spots.any fun s => s.2.2.masks ≠ [] ∨ s.2.2.tile.isSome; let a := abs.getD x.n []
    let under := if gated then (a.find? (y.spans ·.1)).elim [] fun q => (a.filter (·.1.map affOf = q.1.map affOf)).map (·.2) else []
    lots := lots.push { x with first := k, spots := x.spots.zipIdx.map fun (s, j) => (k + j, s.2), rule := x.rule.bind ((heads.getD x.n [])[·]?), range := ((ranges.getD x.n []).find? (y.spans ·.1)).map (·.2), under, used := gated ∧ under = [] }
    k := k + x.spots.length
  let spots := lots.toList.flatMap (·.spots); let runs := A.runs.toChunks 256; let needs := A.needs.toChunks 256
  let seat := Std.HashMap.ofList (lots.toList.filterMap fun x => x.spots.head?.map fun s => (x.n, s.2.2.a.c, s.1)); let next := grouped ((hints needs).filterMap fun (q, k) => seat[q.2]?.map (q.1, ·.1, k))
  let marks := ((hints runs).filterMap fun (q, h) => seat[q.1]?.map fun s => let l := next.getD q.1 []; ((⟨s.1, q.2, q.1, l.map (·.1), s.2⟩ : Mark), h, l.map (·.2))).toArray.qsort (·.1.c < ·.1.c)
  let owner := Std.HashMap.ofList (spots.filterMap fun s => s.2.2.tile.map fun t => ((t.1, t.2.1), s.1))
  let sorted (kind : Char) := ((records text kind).map (·.2)).mergeSort (· ≤ ·); let under (kind : Char) := grouped ((sorted kind).map fun l => (l.headD 0, l.tail))
  let shapes := under 'S'; let pieces := under 'Q'; let mut base := 3160; let mut regions : Array Region := #[]
  for l in sorted 'G' do
    let mut own := #[]
    for s in shapes.getD regions.size [] do own := own.push (⟨s[1]!, Packed.piece.run' (s.drop 2), base, owner.getD (regions.size, s[0]!) 0⟩ : Tiled); base := base + 2 ^ s[1]!
    regions := regions.push ⟨l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!, own.toList, (many (return (← many nat, ← int, ← int))).run' (l.drop 10)⟩
  let C : Site := ⟨2 ^ 28 - 1, 3151, row, W, share, base, k, A.ones.filterMap (seat[·]?.map (·.1)), planted marks, .nil, regions.toList,
    (sorted 'P').map fun l => ⟨l[1]!, l[2]!, l[3]!, l[4]!, (pieces.getD l[0]! []).map (Packed.piece.run' ·.tail)⟩, planted lots, zero, within, runs, needs⟩
  let H := C.H; let hulls (k : ℕ) (s : Plot) := ((H.P.pieces s).getD []).map fun q => let x := Estates.piece s q.1; let h := H.P.hull x.1 x.2; (h.1, h.2.1, k)
  let padded := filed.flatMap fun (y, _, cs) => if y.n.key ≠ "tidy" ∨ y.n.layer = 0 ∨ cs ≠ [] then [] else (placesOf y.body).flatMap (hulls 1)
  let all := (spots.map (H.plot ·.2.2) ++ H.labels.map (·.1)).zipIdx.flatMap (fun (s, k) => hulls (k + 2) s) ++ padded ++ regions.toList.zipIdx.flatMap fun (R, j) =>
    ((List.range R.rows).map fun r => let x := W * R.dealt (R.first + r); (x, x + W - 1, k + H.labels.length + j + 2)) ++ R.shapes.map fun x => (W * x.base, W * (x.base + 2 ^ x.bits) - 1, x.item + 2)
  return { C with estates := planted ((all.mergeSort (·.1 ≤ ·.1)).foldl (fun a x => match a.back? with
    | some y => if x.1 ≤ y.2.1 ∨ x.1 = y.2.1 + 1 ∧ x.2.2 = y.2.2 then a.pop.push (y.1, max x.2.1 y.2.1, max x.2.2 y.2.2) else a.push x | none => a.push x) #[]) }
open Menu Menu.Afford in
def siteData (n : Lean.Name) (P : Menu.Depth) (D : Llama.Dial) (file : System.FilePath) (share : ℕ) (off : List String) : CoreM Unit := do
  let text ← IO.FS.readFile file; let fs := families D; let A := (Menu.laws fs).more ((Menu.lined D oneSlot).at oneSlot manner).branch.once
  let filed := Packed.filed 3144 share text; let C := siteOf P D A text 3144 share filed
  quoted (n.str "last") C.last; quoted (n.str "items") C.items; quoted (n.str "lit") C.ones; chunked n "region" C.regions; chunked n "page" C.pages; chunked n "filed" filed
  quotedTree (n.str "marks_") 200 C.marks.toList.toArray; quotedTree (n.str "estates_") 1000 C.estates.toList.toArray; quotedTree (n.str "lots_") 64 C.lots.toList.toArray
  let at' := Std.HashMap.ofList ((hints (filed.toChunks 256)).map fun (q, k) => (q.1.n, k)); quotedTree (n.str "seats_") 1000 (C.lots.toList.toArray.map fun x => (x.code, at'.getD x.n 0))
  let few := ((narrowing D).getD []).filter fun l => l.shown.startsWith "off [mask/start/super/family mask/d0"
  let Z : Kit := ⟨(List.range (Menu.layers + 1)).map (masksAt fs), switches fs 0, switches fs 1, [], []⟩; let facts := base Z.maskAt fs off few
  let Z : Kit := { Z with facts, cases := fs.map fun F : Family => (casesAt fs (kits fs) facts (F.key "family") 0, casesAt fs (kits fs) (facts ++ needs A (Z.firsts ++ Z.keys) 1) (F.key "family") 1) }
  let given := (rawLines Z.keysAt P.budgets).zipIdx.map fun (l, k) => let t := l.costs.filterMap (paid' Z.maskAt); (t, l.most, Afford.span t, k)
  let jobs := par (fun d : Demand => let t := d.terms.map (asked' Z.maskAt Z.keysAt); let r := Afford.span t; let near := given.filter fun l => l.2.2.1.1 ≤ r.1 ∧ r.2 ≤ l.2.2.1.2
    (d, Z.cases.map fun C => ((([], 0, r, given.length) :: near).find? fun l => let c := d.most / l.2.1; (beyond (Kit.at' C) c t.length t l.1).any (c * l.2.1 + · ≤ d.most)).elim 0 (·.2.2.2))) C.demands
  quoted (n.str "kit") Z; quoted (n.str "few") few; quoted (n.str "jobs") jobs
end Consts
