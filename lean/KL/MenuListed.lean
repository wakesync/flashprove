-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuListed.lean: shapes from a list. -/
import KL.MenuShapes
import KL.MenuLine
deriving instance Inhabited for KL.Ints.Cells
namespace KL.Menu.Shape
/-- A line of words LAYER:SWITCH and LAYER:MASK=LIVE ENTRIES, and LAYER#VALUE#KEY for further words. -/
def ofLine (line : String) : Shape := let (set, all) := (line.splitOn " ").partition (·.contains '#'); let set : List (ℕ × String × ℤ) := set.filterMap fun w => match w.splitOn "#" with | [i, x, k] => some (i.toNat?.getD 0, k, match (x.splitOn ",").eraseDups with | [y] => y.toInt?.getD 0 | _ => (0 : ℤ)) | _ => none
  let set := set.flatMap fun (i, k, x) => match k.splitOn "/" with
    | [l, f, k] => if ¬l.startsWith "layer" then [(i, s!"{l}/{f}/{k}", x)] else let h := if f = "wide" then "wide/" else ""
      if f = "super" then [(256 + i, k, x)] else [(i, h ++ "ints/" ++ k, x), (i, h ++ "ints/" ++ k ++ "/low", x % 2 ^ 48), (i, h ++ "ints/" ++ k ++ "/high", x / 2 ^ 48), (i, "first " ++ h ++ "words/" ++ k, x)]
    | _ => [(i, k, x)]
  let all := all.map fun w => (w.replace "=" ":").splitOn ":"
  let on := all.filterMap fun | [i, k] => some (i.toNat!, k) | _ => none; let live := all.filterMap fun | [i, k, n] => some (i.toNat!, k, n.toNat!) | _ => none
  let on (i : ℕ) := (on.filter (·.1 = i)).map (·.2); let live (i : ℕ) := (live.filter (·.1 = i)).map (·.2)
  ⟨on, live, fun i => let own := (set.filter (·.1 = i)).map (·.2); own ++ List.filter (fun q => own.all ("first " ++ ·.1 ≠ q.1)) ((if "ints/near" ∈ on 1 ∨ "ints/far" ∈ on 1 then [("words/warm", 2048), ("words/q_length", 12)] else []) ++ suited ((on 0).headD "") (((live 0).lookup "d0").getD 0) i)⟩
@[noinline] def names [Depth] (fs : List Family) : Std.HashSet String := .ofList ((List.range (layers + 1)).flatMap (fun i => (switches fs i).map (s!"{i}:{·.drop 5}")) ++ (masks fs).map fun m => s!"{m.layer}:{m.key.drop 5}=")
/-- Each word names a switch or a mask of the class, once. -/
@[noinline] def placed (names : Std.HashSet String) (lines : List String) : Bool :=
  lines.all fun line => let l := ((line.splitOn " ").filter (!·.contains '#')).map fun w => if w.contains '=' ∧ w.back.isDigit then (w.dropEndWhile Char.isDigit).toString else w.replace "=" " "; l.all names.contains && l.Nodup
/-- The lines of a list. chosen, below: the usual shapes, or those of a list. A class that brings a sample has no usual ones. -/
def lines (P : Depth) (list : Option String) : List String := list.elim [] fun l => let l := (l.splitOn "\n").filter (· ≠ ""); if placed (names (families ⟨if P.far then some default else none⟩)) l then l else []
def chosen (P : Depth) (list : Option String) : List Shape := if list = none ∧ P.spec = "" then usual P else (lines P list).map ofLine
end KL.Menu.Shape
