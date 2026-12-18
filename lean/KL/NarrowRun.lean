-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NarrowRun.lean: from a spec and the views of a frame to the lines of its commit program (statement/narrow.py). -/
import KL.Narrow
import KL.EvalCore
import KL.DslWalkKit
namespace KL.Narrow
open Spec
open Dsl (Value Model)
/-- A refusal ends the walk. Without the mark, text and view just share no value. -/
abbrev Tried (α := List Line) := Except (Bool × String) α
def refuse {α} (path why : String) : Tried α := .error (true, s!"{path}: {why}")
def apart {α} (path why : String) : Tried α := .error (false, s!"{path}: {why}")
def need (ok : Bool) (path why : String) : Tried Unit := if ok then .ok () else refuse path why
def soft : Tried → Tried (Option (List Line)) | .ok l => .ok (some l) | .error (false, _) => .ok none | .error e => .error e
def hard {α} (x : Tried α) : Tried α := x.mapError fun e => (true, e.2)
/-- A size of the frame: its words, least and most, the bits of its one mask, and the public numbers that the masks can make. -/
structure Count where
  (size : Size) (least most : ℕ) (bit : Option (ℕ → Word) := none) (makes : ℕ → Bool := fun _ => true)
/-- What a frame holds, in the spec's words. A free place turns its value, beside the constructor that owns it, into lines. once marks what the frame has once for the model. -/
inductive View
  | atom (t : Value) | node (name : String) (fields : List (String × View)) | list (items : List View) | count (c : Count)
  | cases (pairs : List (Word × View)) | free (takes : (owner s : Value) → Gate → (path : String) → Tried) | once (home : String) (view : View)
deriving Inhabited
/-- What stands for a variable. -/
inductive Role | home (name : String) | size (e : Size) | word (step : ℕ)
deriving DecidableEq
/-- A family's path and its variables. A probe finds where sizes stand. -/
structure Scope where
  (family : ℕ) (roles : List (String × Role)) (probe : Bool := false)
def Scope.named (X : Scope) (x : String) : String := s!"{top}/var/f{X.family}/{x}"
/-- Behind a switch only the pick stays, and what tells a layer's first block. -/
def enter (g : Gate) (h : Word) : Gate := if h.shown.startsWith "mask/" then g.filter (fun x => x.shown.startsWith top ∨ x.shown.endsWith "/state_space" ∨ x.shown.endsWith "/through") ++ [h] else g ++ [h]
/-- One of these alternatives. -/
def pick {α} (l : List (α × String)) (try' : α → Gate → Tried) (g : Gate) (none : Tried) : Tried := do
  match (← l.mapM fun q => (soft (try' q.1 [own q.2])).map (·.map (q, ·))).filterMap id with
  | [] => none | [q] => try' q.1.1 g
  | left => pure (left.map (fun q => .word q.1.2 0 1) ++ .one g (left.map (·.1.2)) :: left.flatMap (·.2))
namespace Count
variable (c : Count) (low high step : ℕ) (g : Gate)
def serves : Bool := (0 < c.size.unit ∧ c.most < 2 ^ 40) ∧ (0 < step ∧ c.size.unit ∣ step ∧ step ∣ low ∧ step ∣ high) ∧ c.least ≤ low ∧ low ≤ high ∧ high ≤ c.most
/-- No word is needed. -/
def plain : Bool := step = c.size.unit ∧ (c.bit.isSome ∨ low = c.least)
def bounded : List Line := match c.bit with
  | some b => (if high < c.most then [.off (g ++ [b (high / step)])] else []) ++ if c.least < low then [.off (g ++ [(b (low / step - 1)).not])] else []
  | none => if high < c.most then [.most g high c.size] else []
def worded (name : String) : List Line := [.word name (low / step) (high / step), .same g c.size ⟨step, [own name]⟩]
def offered : String := s!"offered: {c.least} to {c.most} in steps of {c.size.unit}"
end Count
variable (X : Scope)
def counted (c : Count) (s : Value) (g : Gate) (path : String) : Tried := match s with
  | .int n => if c.least ≤ n ∧ n ≤ c.most ∧ c.most < 2 ^ 40 ∧ c.size.unit ∣ n.toNat ∧ c.makes n.toNat then .ok [.same g c.size ⟨n.toNat, []⟩] else apart path s!"{n} isn't offered; {c.offered}"
  | .upTo low high step => if ¬c.serves low high step then refuse path s!"{s.gist} isn't offered; {c.offered}" else .ok (if c.plain low step then c.bounded low high step g else c.worded low high step g (path ++ "/n"))
  | .size x low high step => if ¬c.serves low high step then refuse path s!"{s.gist} isn't offered; {c.offered}" else if X.probe then .ok [.same [] c.size ⟨step, own x :: if c.plain low step then [] else [own x]⟩]
    else if X.roles.lookup x = some (.size c.size) ∧ c.plain low step then .ok (c.bounded low high step g) else if X.roles.lookup x = some (.word step) then .ok (c.worded low high step g (X.named x)) else refuse path s!"the variable {x} isn't offered here"
  | _ => refuse path s!"{s.gist} isn't offered; {c.offered}"
omit X in
/-- Untrusted: the miss that lies deepest in the text. -/
def deepest (l : List Tried) : Tried := let depth : Tried → ℕ := fun | .error e => (e.2.takeWhile (· ≠ ':')).toString.length | _ => 0
  match l.foldl (fun a b => if depth a < depth b then b else a) (.ok []) with | .error e => .error (false, e.2) | x => x
/-- The text may mean this value. -/
def near (t : Value) : Value → Bool
  | .node name _ => t.isNode name | .once _ body => near t body | .choice a b => near t a ∨ near t b | .list _ => (t matches .list _) | .atom a => t = .atom a | _ => true
/-- **The lines under which the frame holds what s admits**, where the gate is on. The first number bounds the depth. -/
def run : ℕ → (owner s : Value) → View → Gate → (path : String) → Tried
  | 0, _, _, _, _, path => refuse path "too deep"
  | d + 1, up, s, v, g, path => let among (_ : Unit) := pick (s.alternatives.zipIdx.map fun q => (q, s!"{path}/p{q.2}")) (fun q g => run d up q.1 v g s!"{path}/a{q.2}") g (apart path s!"{s.gist} isn't offered"); match v, s with
    | .cases l, s => do
      let tried ← l.zipIdx.mapM fun q => (soft (run d up s q.1.2 (enter g q.1.1) s!"{path}/c{q.2}")).map (q.1.1, ·)
      if tried.all (·.2.isNone) then deepest (l.map (run d up s ·.2 g path)) *> apart path s!"{s.gist} isn't offered" else pure (tried.flatMap fun q => q.2.getD [.off (enter g q.1)])
    | .free takes, .choice .. => (match takes up s g path with | .ok l => .ok l | _ => among ())
    | _, .choice .. => among ()
    | .once home v, .once x body => if X.roles.lookup x = some (.home home) then run d up body v g path else (if (X.roles.lookup x).any fun | .home h => h.toList.dropLast = home.toList.dropLast | _ => false then apart else refuse) path s!"the variable {x} isn't offered here"
    | .once _ v, s => if s.isPublic then run d up s v g path else refuse path "the circuit has one value for the model; a variable or a public value is due"
    | .count c, .once x body => if X.probe then .ok [.same [] c.size ⟨0, [own x]⟩] else if X.roles.lookup x = some (.size c.size) then run d up body v g path else refuse path s!"the variable {x} isn't offered here"
    | .count c, s => counted X c s g path
    | .atom t, s => if s = t ∧ t.parts.all (· matches .atom _ | .node .. | .list _) then .ok [] else (if s.isPublic ∨ ¬near t s then apart else refuse) path (((s.apart "" t).getD "").dropWhile (· ∈ [':', ' '])).toString
    | .free takes, s => takes up s g path
    | .node a fields, .node b l => if a = b ∧ fields.map (·.1) = l.map (·.1) then ((fields.zip l).mapM fun q => run d s q.2.2 q.1.2 g s!"{path}/{q.1.1}").map .flatten else apart path s!"{b} isn't offered; offered: {a}"
    | .list items, .list l => if items.length = l.length then ((items.zip l).zipIdx.mapM fun q => run d up q.1.2 q.1.1 g s!"{path}/{q.2}").map .flatten else apart path s!"{l.length} entries aren't offered"
    | _, .once x _ => refuse path s!"the variable {x} isn't offered here; the circuit has a value for each layer"
    | _, s => (if s.isPublic then apart else refuse) path s!"{s.gist} isn't offered"
/-- The value with one choice made, in all ways. -/
def decided : ℕ → Value → List Value
  | d + 1, s@(.choice ..) => s.alternatives.flatMap fun a => a :: decided d a
  | d + 1, .node n l => l.zipIdx.flatMap fun q => (decided d q.1.2).map fun a => .node n (l.set q.2 (q.1.1, a))
  | d + 1, .list l@(.node .. :: _) | d + 1, .list l@(.choice .. :: _) => l.zipIdx.flatMap fun q => (decided d q.1).map fun a => .list (l.set q.2 a)
  | d + 1, .once x a => (decided d a).map (.once x)
  | _, _ => []
/-- The same, where no choice may be left out. -/
def whole (s : Value) (v : View) (g : Gate) (path : String) : Tried := hard ((decided 16 s).forM (fun a => discard (run X 32 default a v g path)) *> run X 32 default s v g path)
/-- A family of the frame: its scheme and switch, its layers under their switches, the other fields of the model, and by field what it has once. -/
structure Host where
  (scheme : Dsl.Scheme) (on : Word) (places : List (Word × View)) (ends : List (String × View)) (homes : List (String × List String))
variable (H : Host)
def idle (n : ℕ) (g : Gate) : List Line := H.places[n]?.toList.map fun q => .off (enter g q.1)
def busy (n : ℕ) (g : Gate) : List Line := if n ≤ 1 then [] else H.places[n - 1]?.toList.map fun q => .off (g ++ [q.1.not])
def stack (s : Value) (g : Gate) (path : String) : Tried := match s with
  | .list l => if l = [] ∨ H.places.length < l.length then refuse path s!"{l.length} layers aren't offered" else
    ((l.zip H.places).zipIdx.mapM fun q => whole X (q.1.1.inLayer q.2) q.1.2.2 g s!"{path}/{q.2}").map (busy H l.length g ++ idle H l.length g ++ ·.flatten)
  | .times _ low high step layer => if step = 1 ∧ low ≤ high ∧ high ≤ H.places.length then
    ((H.places.take high).zipIdx.mapM fun q => whole X (layer.inLayer q.2) q.1.2 (enter g q.1.1) s!"{path}/{q.2}").map (busy H low g ++ idle H high g ++ ·.flatten) else refuse path s!"{s.gist} isn't offered"
  | _ => refuse path "layers are due"
def field (key : String) (s : Value) (g : Gate) (path : String) : Tried :=
  if key = "layers" then (if s matches .choice .. then pick (s.alternatives.zipIdx.map fun q => (q, s!"{path}/p{q.2}")) (fun q g => stack X H q.1 g s!"{path}/a{q.2}") g (refuse path "no layers") else stack X H s g path)
  else match H.ends.lookup key with
    | some v => if s.parts.any (· matches .byLayer _) then refuse path "by_layer isn't offered here" else whole X s v g path
    | none => refuse path "the field isn't offered"
def fields (m : Model) (g : Gate) : Tried := let keys := m.fields.map (·.1); let path := s!"{top}/f{X.family}"
  if keys.Nodup ∧ "layers" :: H.ends.map (·.1) ⊆ keys then (m.fields.mapM fun q => field X H q.1 q.2 g s!"{path}/{q.1}").map .flatten else refuse path "fields are missing"
/-- Untrusted: what stands for the variables. -/
def roles (j : ℕ) (m : Model) : List (String × Role) := let all := (m.layers.alternatives.flatMap fun | .list l => l.eraseDups | x => [x]).flatMap (·.parts.filter (· matches .node ..))
  let known := H.homes.flatMap fun q => (((all.flatMap (·.field q.1 |>.alternatives)).filterMap fun | .once x _ => some x | _ => none).eraseDups.zip q.2).map fun r => (r.1, .home r.2)
  let found := ((fields ⟨j, known, true⟩ H m [H.on]).toOption.getD []).filterMap fun | .same [] e ⟨step, x :: l⟩ => some (x.shown, e, step, l.isEmpty) | _ => none
  known ++ found.eraseDups.map fun q => (q.1, if found.all fun r => r.1 = q.1 → r.2.1 = q.2.1 ∧ r.2.2.2 then .size q.2.1 else .word q.2.2.1)
def scope (j : ℕ) (m : Model) : Scope := ⟨j, roles H j m, false⟩
def Word.ok (x : Word) : Bool := x.ex.free = [] ∧ ∀ n ∈ x.ex.names, n.kind = .weight
def Line.ok : Line → Bool
  | .word .. => true | .off g | .one g _ | .lever _ _ g _ => g.all (·.ok) | .same g a b => (g ++ a.words ++ b.words).all (·.ok) | .most g high a => (g ++ a.words).all (·.ok) ∧ high < 2 ^ 40
def hosted (families : List Model) (k : ℕ) : Tried := pick (((families.zipIdx 1).filter (·.1.scheme = H.scheme)).map fun q => ((q.1, scope H q.2 q.1), s!"{top}/c{k}/p{q.2}")) (fun q => fields q.2 H q.1) [H.on] (.ok [.off [H.on]])
def rawLines (hosts : List Host) (families : List Model) : Tried := (hosts.zipIdx.mapM fun q => hosted q.1 families q.2).map .flatten
/-- **The compiler.** -/
def compile (hosts : List Host) (families : List Model) : Except String (List Line) := Except.mapError (·.2) do
  (families.zipIdx 1).forM fun m => need (hosts.any (·.scheme = m.1.scheme)) "numerics" s!"{m.1.scheme.word} isn't offered here" *>
    (hosts.filter (·.scheme = m.1.scheme)).forM fun H => discard (fields { scope H m.2 m.1 with probe := true } H m.1 [H.on])
  let l := (← rawLines hosts families).eraseDups
  need (l.all (·.ok) ∧ (l.filterMap fun | .word name .. => some name | _ => none).Nodup) top "the words clash"
  pure l

/-! ## What lines and views say -/
def On (w : Tensors) (g : Gate) : Prop := ∀ b ∈ g, b.val w = 1
section
variable (levers : List Lever) (w : Tensors)
/-- What a line shows. -/
def Line.Holds : Line → Prop
  | .word name low high => low ≤ w 0 name [0] ∧ w 0 name [0] ≤ high | .off g => ¬On w g | .one g picks => On w g → prime ∣ 1 - (picks.map (w 0 · [0])).sum
  | .same g a b => On w g → prime ∣ a.val w - b.val w | .most g high a => On w g → |a.val w| ≤ 2 ^ 100 → a.val w ≤ high | .lever name p g s => On w g → Means levers w name p s
abbrev Hold (l : List Line) : Prop := ∀ x ∈ l, x.Holds levers w
/-- The size is n, and the bits behind the first tell it. -/
def Count.Is (c : Count) (w : Tensors) (n : ℕ) : Prop := c.size.val w = n ∧ (c.least ≤ n ∧ n ≤ c.most) ∧ ∀ b ∈ c.bit, c.size.unit ≤ c.least ∧ ∀ k, 0 < k → c.size.unit * k < c.most → (b k).val w = if c.size.unit * k < n then 1 else 0
variable (held : String → Value)
/-- **The value t is what the words w hold under a view**, with all numbers. -/
inductive Is : View → Value → Prop
  | atom {t} : Is (.atom t) t
  | node {name fields ts} : fields.map (·.1) = ts.map (·.1) → (∀ q ∈ fields.zip ts, Is q.1.2 q.2.2) → Is (.node name fields) (.node name ts)
  | list {items ts} : items.length = ts.length → (∀ q ∈ items.zip ts, Is q.1 q.2) → Is (.list items) (.list ts)
  | count {c : Count} {n : ℕ} : c.Is w n → Is (.count c) (.int n)
  | cases {pairs q t} : q ∈ pairs → q.1.val w = 1 → Is q.2 t → Is (.cases pairs) t
  | free {takes t} : (∀ up s g path l, takes up s g path = .ok l → Hold levers w l → On w g → ∀ σ, Eval.Admits σ s t) → Is (.free takes) t
  | once {home v} : Is v (held home) → Is (.once home v) (held home)
/-- The words hold a model of this family, with these layers and other fields. -/
structure Host.Is (H : Host) (layers : List Value) (ends : List (String × Value)) : Prop where
  on : H.on.val w = 1
  deep : 0 < layers.length ∧ layers.length ≤ H.places.length
  live : ∀ i (h : i < H.places.length), H.places[i].1.val w = if i < layers.length then 1 else 0
  layers : ∀ q ∈ H.places.zip layers, Narrow.Is levers w held q.1.2 q.2
  ends : ∀ x ∈ ends, x.1 ≠ "layers" ∧ ∃ v ∈ H.ends.lookup x.1, Narrow.Is levers w held v x.2
end
end KL.Narrow
