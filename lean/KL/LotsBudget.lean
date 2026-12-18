-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsBudget.lean: the test that all weights in a class's format ask no more tiles and pages than its layout has. -/
import KL.LotsKit
import KL.MenuBudget
import KL.NarrowRun
namespace KL.Menu.Afford
open Spec Budget _root_.KL.Even
abbrev Sizes := List (Mask × ℕ)
/-- A number times sizes, each divided and rounded up, if these switches of the layer are on. -/
structure Mono where
  (coef layer : ℕ) (kinds : List String) (sizes : Sizes)
/-- An entry that is 1, or 0. -/
abbrev Lit := Nm × ℕ × Bool
/-- Behind the gate, the product of the sizes lies in this range. With lean set: parts and groups, in the fewest parts. -/
structure Fact where
  (gate : List Lit) (masks : List Mask) (least most : ℕ) (lean : Bool := false)
def fewest (p g : ℕ) : Bool := ∀ q < p, 0 < q → q ∣ p * g → 64 * q < p * g
def paired : List Mask → Bool | [x, y] => ((0 < x.layer ∧ x.layer ≤ 64) ∧ x.key ∈ ["mask/dense", "mask/wide/dense"]) ∧ x = ⟨x.layer, x.key, Parts.part, 1⟩ ∧ y = ⟨x.layer, x.key ++ "_groups", Parts.group, 1⟩ | _ => false
def lits : Ex → Option (List Lit)
  | .leaf n [.num j] => some [(n, j, true)] | .num 1 => some [] | .add (.num 1) (.mul (.num (-1)) (.leaf n [.num j])) => some [(n, j, false)]
  | .add (.leaf n [.num j]) (.mul (.num (-1)) (.mul (.leaf n' [.num j']) (.leaf g [.num k]))) => if n = n' ∧ j = j' then some [(n, j, true), (g, k, false)] else none
  | .mul a b => (lits a).bind fun x => (lits b).map (x ++ ·) | _ => none
def tidy (l : Sizes) : Sizes := Even.sorted (fun q => hash (q.1.layer, q.1.key, q.2)) l
section
variable (ms : ℕ → List Mask) (sw : ℕ → List String)
def maskAt (n : Nm) : Option Mask := (bytes :: ms n.layer).find? fun m => n = ⟨.weight, m.layer, m.key⟩
/-- Not all of these hold. -/
def factOf (l : List Lit) : Fact := (l.findSome? fun x => ((maskAt ms x.1).filter (x.2.1 ≤ ·.coarse.top)).map fun m => ⟨l.erase x, [m], if x.2.2 then 0 else x.2.1 + 1, if x.2.2 then x.2.1 else m.coarse.top + 1, false⟩).getD ⟨l, [], 0, 0, false⟩
/-- A mask that is a switch times its first two places, plus b: the last is on only with b. -/
def short (a : Ex) : Option Fact := let go (a : Ex) (g : List Lit) : Option Fact := match a with
    | .add (.leaf n [.on [v]]) (.mul _ (.mul _ (.add (.tie x y) (.tie x' y')))) => if [x, y, x', y'] = [var v, num 0, var v, num 1] ∧ 2 ≤ v.top then ((ms n.layer).find? fun m => m.name = n ∧ m.axis.top = v.top).map (⟨g, [·], 0, v.top, false⟩) else none | _ => none
  match a with | .add a (.mul _ (.leaf b [.num 0])) => go a [(b, 0, false)] | _ => go a []
def times (x : Lots.Count) (t : Mono) : Mono := match x.mask with
  | none => { t with coef := (x.top + 1) * t.coef }
  | some n => if x.top = 0 then (if x.first = 0 ∧ n.kind = .weight ∧ n.key ∈ sw n.layer ∧ (t.kinds = [] ∨ n.layer = t.layer) then { t with layer := n.layer, kinds := n.key :: t.kinds } else t) else
    match (maskAt ms n).filter fun m => x.first = 0 ∧ 0 < x.step ∧ x.step * x.top ≤ m.coarse.top with | some m => { t with sizes := (m, x.step) :: t.sizes } | none => { t with coef := (x.top + 1) * t.coef }
def asked (t : List Lots.Count) : Mono := let u := t.foldr (times ms sw) ⟨1, 0, [], []⟩; { u with sizes := tidy u.sizes }
def paid [Depth] (q : ℕ × Cost) : Option Mono := let k := q.2.kind
  (q.2.sizes.mapM fun s => (maskIn ms q.1 k s.1).map (·, s.2)).map fun l => if k = .stream then ⟨q.2.factor, 0, [], tidy l⟩ else ⟨q.2.factor, q.1 + 1, [switchKey k], tidy l⟩
def grains (m : Mask) : Ex := .sum m.coarse (m.raw (.on [m.coarse]))
/-- Words are switches, or count a mask's grains. -/
def sizeOf : List Narrow.Word → Option (List Lit × List Mask)
  | [] => some ([], []) | x :: l => (sizeOf l).bind fun r => match (x.ex.names.head?.bind (maskAt ms)).filter (x.ex = grains ·) with | some m => some (r.1, m :: r.2) | none => (lits x.ex).map (· ++ r.1, r.2)
def bounding (lean : Bool) (g : Narrow.Gate) (a : Narrow.Size) (low high : ℕ) : Option Fact := (g.mapM (lits ·.ex)).bind fun l => if 0 < a.unit ∧ high < 2 ^ 99 then
  ((a.words.head?.bind (·.ex.names.head?.bind (maskAt ms))).filter fun m => a.words.map (·.ex) = [grains m + 1 - m.raw (.num 0)] ∧ a.unit * (m.coarse.top + 2) < 2 ^ 99).map (⟨l.flatten, [·], 0, high / a.unit, false⟩) <|>
  ((sizeOf ms a.words).filter fun s => a.unit * (s.2.map (·.coarse.top + 1)).prod < 2 ^ 99).map fun s => ⟨l.flatten ++ s.1, s.2, low / a.unit, high / a.unit, lean ∧ paired s.2⟩ else none
def lineFacts (lean : Bool) (lines : List Narrow.Line) : List Fact := lines.filterMap fun
  | .off g => (g.mapM (lits ·.ex)).map (factOf ms ·.flatten)
  | .most g high a => bounding ms lean g a 0 high | .same g a ⟨n, []⟩ => bounding ms lean g a n n
  | .same g a ⟨step, [x]⟩ => lines.findSome? fun | .word name low high => if x = Narrow.own name then bounding ms lean g a (step * low) (step * high) else none | _ => none
  | _ => none
end
def Fact.void (f : Fact) : Bool := f.masks = [] ∧ f.most = 0
def under (facts : List Fact) (p : String) : List Fact := let x : Lit := (⟨.weight, 0, p⟩, 0, true); (facts.filter (x ∈ ·.gate)).map fun f => { f with gate := f.gate.erase x }
/-- What holds under each of a line's picks holds behind its gate. -/
def joined (facts : List Fact) : Narrow.Line → List Fact
  | .one g picks => let all := picks.map (under facts); (g.mapM (lits ·.ex)).toList.flatMap fun l => all.flatten.filterMap fun f =>
      (all.mapM (List.find? fun h => h.gate ⊆ f.gate ∧ (h.masks = f.masks ∨ h.void))).map fun hs => ⟨l.flatten ++ f.gate, f.masks, ((hs.filter (!·.void)).map (·.least)).foldr min f.least, (hs.map (·.most)).foldr max 0, f.lean⟩
  | _ => []
/-- What holds whether a bit is 0 or 1. -/
def either (bit : Nm → Bool) (facts : List Fact) : List Fact := let l := facts.filter (·.gate.any (bit ·.1))
  l.flatMap (fun f => (f.gate.filter fun x => bit x.1 ∧ x.2.1 = 0).filterMap fun x => let g := f.gate.filter (· ≠ x)
    (l.find? fun h => (x.1, 0, !x.2.2) ∈ h.gate ∧ h.gate ⊆ (x.1, 0, !x.2.2) :: g ∧ (h.masks = f.masks ∨ h.void)).map fun h => ⟨g, f.masks, if h.void then f.least else min f.least h.least, max f.most h.most, f.lean⟩) ++ facts
def bitsIn (once : Rules) : Std.HashSet Nm := .ofList (once.within.filterMap fun q => if q.1.kind = .weight ∧ q.2.1.map Ix.top = [0] ∧ q.2.2 = (0, 1) then some q.1 else none)
def within (act : List Fact) (m : Mask) : List ℕ := let own := act.filter (·.masks = [m]); (List.range (m.coarse.top + 2)).filter fun a => own.all fun f => f.least ≤ a ∧ a ≤ f.most
def boxed (act : List Fact) (k : Sizes) : ℕ := (k.map fun q => Budget.up ((within act q.1).foldr max 0) q.2).prod
def bound (act : List Fact) (k : Sizes) : ℕ := act.foldr (fun f b => match f.masks with
  | [x, y] => let both := k.filter (·.1 ∈ [x, y]); if both = [] then b else let ys := within act y; min b (((within act x).flatMap fun a => (ys.filter fun c => f.least ≤ a * c ∧ a * c ≤ f.most ∧ (f.lean → fewest a c)).map fun c =>
      (both.map fun q => Budget.up (if q.1 = x then a else c) q.2).prod).foldr max 0 * boxed act (k.filter (!·.1 ∈ [x, y])))
  | _ => b) (boxed act k)
def weight (k : Sizes) (l : List Mono) : ℕ := ((l.filter (·.sizes = k)).map (·.coef)).sum
/-- By how much the first sum may pass c times the second. -/
def excess (act : List Fact) (c : ℕ) : ℕ → List Mono → List Mono → ℕ
  | n + 1, x :: d, l => let a := weight x.sizes (x :: d) - c * weight x.sizes l; (if a = 0 then 0 else a * bound act x.sizes) + excess act c n (d.filter (·.sizes ≠ x.sizes)) (l.filter (·.sizes ≠ x.sizes))
  | _, d, _ => (d.map fun x => x.coef * bound act x.sizes).sum
/-- A layer's switches of one family, and their settings with what holds then. -/
abbrev Cases := List String × List (List String × List Fact)
def beyond (cases : ℕ → List Cases) (c : ℕ) : ℕ → List Mono → List Mono → Option ℕ
  | _, [], _ => some 0 | 0, _, _ => none
  | n + 1, x :: d, l => ((cases x.layer).find? (x.kinds ⊆ ·.1)).bind fun K => let own (y : Mono) : Bool := y.layer = x.layer ∧ y.kinds ⊆ K.1; let d' := (x :: d).filter own; let l' := l.filter own
    (beyond cases c n (d.filter (!own ·)) (l.filter (!own ·))).map (· + (K.2.map fun s => excess s.2 c d'.length (d'.filter (·.kinds ⊆ s.1)) (l'.filter (·.kinds ⊆ s.1))).foldr max 0)
variable [Depth] (fs : List Family)
def keysOf (G : Family) : List String := ((G.whole :: G.parts.flatMap (·.2)).map G.key).dedup
def states (G : Family) : List (List String) := (keysOf G).sublists.filter fun s => G.parts.all fun q => G.key q.1 ∈ keysOf G → (if G.key q.1 ∈ s then 1 else 0) = q.2.countP (G.key · ∈ s)
/-- In a model of the family whose switch is f, with these of the keys on in layer i. -/
def truth (f : String) (firsts : List String) (i : ℕ) (whole : String) (keys s : List String) (x : Lit) : Bool := (x.1.kind = .weight ∧ x.2.1 = 0) ∧ if x.1.layer = 0 then x.1.key ∈ firsts ∧ decide (x.1.key = f) = x.2.2
  else x.1.layer = i ∧ x.1.key ∈ keys ∧ decide (x.1.key ∈ s) = x.2.2 ∨ x.1.layer < i ∧ x.2.2 ∧ x.1.key = whole ∧ whole ∈ s
def active (facts : List Fact) (t : Lit → Bool) (s : List String) : Option (List String × List Fact) := let act := facts.filter (·.gate.all t); if act.any (·.void) then none else some (s, act)
def casesAt (kits : List (String × List String × List (List String))) (facts : List Fact) (f : String) (i : ℕ) : List Cases := let firsts := switches fs 0
  if i = 0 then [(firsts, (active facts (truth f firsts 0 "" [] []) [f]).toList)] else if layers < i then [] else
    let near := facts.filter (·.gate.all (·.1.layer ≤ i)); kits.map fun G => (G.2.1, G.2.2.filterMap fun s => active near (truth f firsts i G.1 G.2.1 s) s)
def factsOf (lean : Bool) (ms : ℕ → List Mask) (once : Rules) (lines : List Narrow.Line) : List Fact := let bits := lines.filterMap fun | .word name _ 1 => some name | _ => none
  let bit := bitsIn once; let all := once.zero.filterMap fun a => lits (match a with | .add (.leaf n [.on [_]]) (.num 0) => .leaf n [.num 0] | _ => a)
  (lines.filter fun | .one _ picks => picks ⊆ bits | _ => false).foldr (fun x l => joined l x ++ l) <| either bit.contains <| either bit.contains
    (once.zero.filterMap (short ms) ++ (all.filter (·.length = 1)).map (⟨·, [], 0, 0, false⟩) ++ fs.map (fun F => ⟨[(⟨.weight, 0, F.key "family"⟩, 0, true)], [bytes], 0, F.head.length, false⟩) ++ all.map (factOf ms) ++ lineFacts ms lean lines)
def span (l : List Mono) : ℕ × ℕ := ((l.filter (·.layer ≠ 0)).map (·.layer)).foldr (fun i r => (min i r.1, max i r.2)) (99, 0)
/-- **The test.** In each family a demand stays under a multiple of a require line, or of none, with what its worst case adds. -/
def faults (bounds : List (List ℕ)) (once : Rules) (lines : List Narrow.Line) (demands : List Lots.Demand) : List String := let all := Array.range (layers + 1)
  let ms := stored (all.map (masksAt fs)) fun _ => []; let sw := stored (all.map (switches fs)) (switches fs); let facts := factsOf fs bounds.isEmpty ms once lines
  let kits := fs.map fun G => (G.key G.whole, keysOf G, states G); let given := (budgetLines bounds sw).map fun l => let t := l.costs.filterMap (paid ms); (t, l.most, span t)
  (parAll (fun F => let cases := stored (all.map (casesAt fs kits facts (F.key "family"))) fun _ => []
    if (cases 0).all (·.2 = []) then [] else (par (fun d => let t := d.terms.map (asked ms sw); let r := span t; let near := given.filter fun l => l.2.2.1 ≤ r.1 ∧ r.2 ≤ l.2.2.2
      need ((near.filter (fun l => l.2.2 = r ∧ l.2.1 ∣ d.most) ++ ([], 0, r) :: near).any fun l => let c := d.most / l.2.1; (beyond cases c t.length t l.1).any (c * l.2.1 + · ≤ d.most)) fun _ =>
        s!"{F.name} may ask {beyond cases 0 t.length t []} of {d.most} in layers {r}") demands).flatten) fs).flatten
/-- Own neurons lie in the fewest parts. -/
def Lean (w : Tensors) : Prop := ∀ x ∈ masks fs, ∀ y ∈ masks fs, paired [x, y] → fewest (x.live w / x.grain) (y.live w / y.grain)
end KL.Menu.Afford
