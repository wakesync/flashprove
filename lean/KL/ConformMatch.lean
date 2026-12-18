-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The search for hints: which arrays of the text equal which of the description. Untrusted. -/
import KL.ConformCheck
namespace Readable.Conform
open KL Std
deriving instance Hashable for KL.Term
instance : Inhabited Ops := ⟨.reject⟩

/-- One step with nothing behind it, and the rest. -/
def peel : Ops → Option (Ops × Ops)
  | .draw a b c o => some (.draw a b c .reject, o) | .send a b o => some (.send a b .reject, o)
  | .commit a b c o => some (.commit a b c .reject, o) | .query a b c d e f o => some (.query a b c d e f .reject, o)
  | .define a b c o => some (.define a b c .reject, o) | .ghost a b o => some (.ghost a b .reject, o)
  | _ => none
/-- A program's messages and its definitions, each with its round. -/
structure Parts where
  moves : Array (ℕ × Ops) := #[]
  entries : Array (ℕ × Entry) := #[]
def partsOf (right : Bool) (o : Ops) : Parts := Id.run do
  let mut o := o; let mut now := 0; let mut out : Parts := {}
  for _ in [0 : 2 ^ 40] do
    let some (x, rest) := peel o | break
    o := rest
    match x with
    | .define id ps ts _ => out := { out with entries := out.entries.push (now, .define right id ps ts) }
    | .ghost id g _ => out := { out with entries := out.entries.push (now, .ghost right id g) }
    | _ => out := { out with moves := out.moves.push (now, x) }; if x matches .draw .. then now := now + 1
  return out
/-- The arrays that two like messages fill. -/
def aligned : Ops → Ops → Option (List (ℕ × ℕ))
  | .draw _ counts made _, .draw _ counts' made' _ => if counts ≠ counts' then none else
      made'.mapM fun q => (made.find? (·.2 = q.2)).map (·.1, q.1)
  | .send i s _, .send j s' _ => if s = s' ∧ width i = width j then some [(i, j)] else none
  | .commit i n r _, .commit j n' r' _ => if n = n' ∧ r = r' ∧ width i = width j then some [(i, j)] else none
  | .query i f _ a b c _, .query j f' _ a' b' c' _ => if [a, b, c, width f] = [a', b', c', width f'] then some [(i, j)] else none
  | _, _ => none

/-- What unfolding leaves alone: the last round read, and two weighted degrees. -/
structure Trait where
  (latest : ℕ := 0) (a b : UInt64 := 0)
deriving BEq, Hashable, Inhabited
def Trait.atom (latest : ℕ) (h : UInt64) : Trait := let h := mixHash h 11; ⟨latest, h &&& 0xFFFFFFFF, h >>> 32⟩
def Trait.sealed (k : Trait) (kind : ℕ) : Trait := .atom k.latest (hash (k, kind))
def Trait.round (k : Trait) : Trait := ⟨k.latest, 1, 0⟩
def Entry.shape : Entry → List ℕ | .define _ _ ps _ => tops ps | .ghost _ _ g => g.shape

def Rule.isPart (r : Rule) : Bool := match r.body with
  | [⟨1, _, fs⟩] => (fs.filter (!isTie ·) matches [(.leaf _, _)])
  | _ => false

structure Found extends Hints where
  entries : Array Entry := #[]
  rules : Array Rule := #[]
  keys : HashMap ℕ Trait := {}
  /-- The first messages that differ. -/
  parted : Option (ℕ × Option Ops × Option Ops) := none
  /-- Places of the text's live entries without a match, and of pairs made by name. -/
  (alone guessed : Array ℕ := #[])
  /-- Given arrays that only the text has; the place of its first entry; each entry's round. -/
  (strange : List ℕ := []) (text : ℕ := 0) (rounds : Array ℕ := #[])
namespace Found
variable (F : Found)
def key (x : ℕ) : Trait := F.keys.getD x (.atom 0 (hash x))
@[noinline] def keyOf (F : @& Found) (i : ℕ) : Trait := let r := F.rules[i]!
  let constant (a : ℕ) : Bool := r.field.two ∧ a ∈ [5, 6]
  let read (a : ℕ) : Trait := let x := if r.field = .prime then a else a / 8
    if constant a then {} else if F.place[x]?.any fun j => F.rules[j]!.id = a ∧ F.rules[j]!.field = r.field then F.key x else
    (F.key x).sealed (if r.field = .prime then 8 else a % 8)
  let coin (k : KL.Name) : Trait := if r.field = .prime then .atom (k.1 + 1) (hash k) else read k.2
  let factor : Head → Trait
    | .leaf a => read a | .power a => if constant a then {} else (read a).sealed 9 | .vec k | .bit k _ => coin k | .tie _ => {}
    | .pow k n => let c := coin k
      if n = 0 then {} else if n < 1000 then ⟨c.latest, c.a * n.toUInt64, c.b * n.toUInt64⟩ else c.sealed n
  match F.entries[i]! with
  | .ghost b _ (.bits a _) => (F.key (F.of (joint b a))).sealed 10
  | _ => (r.body.filter fun t => r.field.modulus ≠ 2 ∨ t.coef % 2 ≠ 0).foldl (init := {}) fun k t =>
    let u := t.fs.foldl (init := ({} : Trait)) fun u f => let v := if f matches (.power _, ⟨0, []⟩ :: _) then {} else factor f.1
      ⟨max u.latest v.latest, u.a + v.a, u.b + v.b⟩
    ⟨max k.latest u.latest, max k.a u.a, max k.b u.b⟩
@[noinline] def add (e : Entry) : Found := let r := e.rule F.of
  { F with place := F.place.insert e.id F.entries.size, entries := F.entries.push e, rules := F.rules.push r }
/-- The normal form of entry i. A deep one has no arrays that are single products. -/
def form (i : ℕ) (deep := false) : List KL.Term := let r := F.rules[i]!; let ps := r.params.mapIdx fun n v => (⟨v.top, n⟩ : Var)
  if r.field = .exact ∧ r.body.isEmpty then F.entries[i]!.reads.map fun x => one (leaf (F.of x) []) else
  let S : Scope := ⟨F.rules, i, r.field⟩; let fuel := 100 * r.body.length + 2000
  let x := F.opened (S := S) ⟨Hints.difference ⟨0, ps, [], .exact⟩ r, .refl⟩ [] ps.length fuel
  if deep then (x.normal (fun a => (F.ruleOf S a).filter fun j => let y := F.rules[j]!
    y.body.length = 1 ∧ y.params ≠ [] ∨ !F.shared.contains F.entries[j]!.id) ps.length fuel).1 else x.1
/-- Large powers of two must not collide. -/
def print (form : List KL.Term) : UInt64 := hash (form.map fun t => { t with coef := t.coef % (2 ^ 61 - 1) })
/-- Entry i points to the earlier entry j. A part of a given array is still unfolded. -/
@[noinline] def point (i j : ℕ) : Found :=
  let x := F.entries[i]!.id; let y := F.entries[j]!.id; let r := F.rules[i]!; let z := F.rules[j]!.id
  let cut := (F.key y).latest = 0 ∧ F.rules[j]!.isPart
  { F with rep := F.rep.insert x y, rules := F.rules.set! i { r with body := [one (leaf z r.params)] }
           shared := if cut then F.shared.erase x else (F.shared.erase x).insert y }
def open' (j : ℕ) : Bool := let y := F.entries[j]!.id; !F.shared.contains y ∧ !F.rep.contains y
/-- Entry i only copies another array, so it may as well be unfolded. -/
def copies (i : ℕ) : Bool := F.rules[i]!.body matches [⟨1, [], [(.leaf _, _)]⟩]
/-- The entries of the description that seem to equal entry i, among those of its key or else its round.
forms keeps hashes of normal forms. -/
@[noinline] def equals (F : @& Found) (i : ℕ) (all near : Array ℕ) (fixed : Option ℕ) (free : Bool) (forms : HashMap ℕ UInt64) :
    Array ℕ × HashMap ℕ UInt64 := Id.run do
  if let some j := fixed.bind (F.place[F.of ·]?) then return (#[j], forms)
  let tried (l : Array ℕ) := (((l.filter F.open').take 3).find? (F.agree F.entries F.rules i)).toArray
  if all.isEmpty then return (if F.rules[i]!.body.length > 1 then tried near else all, forms)
  if all.size = 1 ∧ free ∧ F.open' all[0]! then return (all, forms)
  let form := F.form i; let h := print form; let mut forms := forms
  if let [⟨_, [], [(.leaf y, _)]⟩] := form then
    if let some j := all.find? fun j => F.rules[j]!.id = y ∧ F.agree F.entries F.rules i j then return (#[j], forms)
  for again in [false, true] do
    for j in all do if !forms.contains j ∨ again ∧ all.size < 64 ∧ F.open' j then forms := forms.insert j (print (F.form j))
    let same := all.filter (forms[·]? == some h)
    unless same.isEmpty do return (same, forms)
  if F.copies i then return (#[], forms)
  for j in all do if !forms.contains (j + 2 ^ 40) ∨ all.size < 16 then forms := forms.insert (j + 2 ^ 40) (print (F.form j true))
  let h := print (F.form i true); let deep := all.filter (forms[· + 2 ^ 40]? == some h)
  return (if deep.isEmpty then tried all else deep, forms)
@[noinline] def nearest (F : @& Found) (i : ℕ) (k : Trait) (named : @& Array ℕ) : Option ℕ :=
  let latest (j : ℕ) := (F.key F.entries[j]!.id).latest
  (List.range (if F.rules[i]!.body.length > 1 then 30 else 1)).findSome? fun d => named.find? fun j =>
    (latest j + d = k.latest ∨ latest j = k.latest + d) ∧ F.open' j ∧ F.rules[j]!.field = F.rules[i]!.field
@[noinline] def settle (i : ℕ) (k : Trait) (same : Array ℕ) (guess : Option ℕ) : Found := match same.toList, guess with
  | j :: l, _ => (i :: l).foldl (·.point · j) F
  | _, some j => { F with guessed := F.guessed.push i }.point i j
  | _, _ => let x := F.entries[i]!.id; { F with keys := F.keys.insert x k, alone := F.alone.push i }
end Found

/-- The definitions that count, and the arrays that are read and never written. -/
def Parts.live (p : Parts) (b : Bool) (J : Job) (all : Bool) : Parts × List ℕ := Id.run do
  let pick {α} (q : α × α) := if b then q.2 else q.1
  let claims := pick J.checks ++ pick J.reads ++ if b then [] else J.facts
  let mut live := HashSet.ofList ((J.equal.map pick ++ claims.flatMap (ids ·.terms)).map (joint b))
  let mut moved := HashSet.ofList (J.own.map (joint b <| pick ·)); let mut kept := #[]
  for (_, m) in p.moves do
    if let .query _ _ M .. := m then live := live.insert (joint b M)
    moved := moved.insertMany (((aligned m m).getD []).map (joint b ·.2))
  for (now, e) in p.entries.reverse do if (live.contains e.id ∨ all) ∧ !moved.contains e.id then
    live := (live.erase e.id).insertMany e.reads; kept := kept.push (now, e)
  return ({ p with entries := kept.reverse }, (live.toList.filter (!moved.contains ·)).map (· / 2))
def startsOf (J : Job) (l r : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let table := l.mergeSort.foldl (fun m i => m.alter (J.print false i) fun a => some (i :: a.getD []))
    ({} : HashMap UInt64 (List ℕ))
  r.flatMap fun j => let all := (table.getD (J.print true j) []).filter (J.given · j); all.map (·, j, all.headD 0)

/-- name gives the first words of an array's name; banned are text arrays that must not be paired without proof. -/
def search (J : Job) (name : ℕ → String) (banned : HashSet ℕ) (twins : HashMap ℕ ℕ) (whole : Bool) :
    Found := Id.run do
  let (l, given) := (partsOf false J.left).live false J false; let (r, given') := (partsOf true J.right).live true J !whole
  let starts := startsOf J given given'
  let mut F : Found := { starts, effort := 2, strange := given'.filter (· ∉ starts.map (·.2.1)), text := l.entries.size
                         rounds := (l.entries ++ r.entries).map (·.1) }
  for (i, j, i') in starts do
    F := { F with rep := F.rep.insert (joint true j) (joint false i') }
    if i ≠ i' then F := { F with rep := F.rep.insert (joint false i) (joint false i') }
  let mut stop := 2 ^ 40
  for (now, m) in l.moves do
    for (i, _) in (aligned m m).getD [] do F := { F with keys := F.keys.insertIfNew (joint false i) (.atom (now + 1) (hash i)) }
  for n in [0 : max l.moves.size r.moves.size] do
    let some pairs := (do aligned (← l.moves[n]?).2 (← r.moves[n]?).2) |
      stop := (r.moves[n]?.map (·.1)).getD stop
      let now := ((l.moves[n]? <|> r.moves[n]?).map (·.1)).getD 0
      F := { F with parted := some (now, l.moves[n]?.map (·.2), r.moves[n]?.map (·.2)) }
      break
    unless l.moves[n]!.2 matches .commit .. do
      for (i, j) in pairs do F := { F with rep := F.rep.insert (joint true j) (joint false i) }
  let mut seen : HashMap (Field × List Var × List KL.Term) ℕ := {}
  let mut classes : HashMap (Trait × List ℕ × Field) (Array ℕ) := {}
  let mut named : HashMap (String × List ℕ) (Array ℕ) := {}
  let last := l.moves.countP (·.2 matches .draw ..)
  for (now, e) in l.entries do
    F := F.add e; let i := F.entries.size - 1
    let x := F.rules[i]!; let text := (x.field, x.params, x.body)
    if let some j := (if x.field = .exact then none else seen[text]?) <|> twins[i]? then
      F := { F with rep := F.rep.insert e.id F.entries[j]!.id }; continue
    let k := F.keyOf i
    seen := seen.insert text i; F := { F with keys := F.keys.insert e.id k }
    if now = last then F := { F with rounds := F.rounds.set! i k.latest }
    for k in [k, k.round] do classes := classes.alter (k, e.shape, x.field) fun a => some ((a.getD #[]).push i)
    if name e.id ≠ "" then named := named.alter (name e.id, e.shape) fun a => some ((a.getD #[]).push i)
  let mut forms : HashMap ℕ UInt64 := {}
  let fixed := HashMap.ofList (J.equal.map fun q => (joint true q.2, joint false q.1))
  for (now, e) in r.entries do
    F := F.add e; let i := F.entries.size - 1
    if stop < now then continue
    let k := F.keyOf i; let kind := (k, e.shape, F.rules[i]!.field); let free := !banned.contains e.id && k.latest ≠ 0
    let (same, more) := F.equals i (classes.getD kind #[]) (classes.getD (k.round, kind.2) #[]) fixed[e.id]? free forms
    forms := more
    if same.size > 1 then classes := classes.modify kind (·.filter fun j => j = same[0]! ∨ !same.contains j)
    let guess := if same.isEmpty ∧ free ∧ !F.copies i then F.nearest i k (named.getD (name e.id, e.shape) #[]) else none
    F := F.settle i k same guess
  F := { F with rep := F.rep.map fun _ y => F.of (F.of y) }
  return { F with effort := 12, rules := F.entries.map (·.rule F.of) }
/-- The places that fail a test, on all cores. -/
def failing (places : Array ℕ) (ok : ℕ → Bool) : Array ℕ := let n := 4096
  (((Array.range n).map fun k => Task.spawn fun _ =>
    ((Array.range ((places.size + n - 1 - k) / n)).map (places[· * n + k]!)).filter (!ok ·)).flatMap
    (·.get)).qsort (· < ·)
/-- Those that read no other of them. -/
def Found.roots (F : Found) (bad : Array ℕ) : Array ℕ := Id.run do
  let mut doubted := HashSet.ofArray (bad.map (F.entries[·]!.id)); let mut later : HashSet ℕ := {}
  for e in F.entries do if e.reads.any doubted.contains then
    later := later.insert e.id; unless F.rep.contains e.id do doubted := doubted.insert e.id
  return bad.filter (!later.contains F.entries[·]!.id)
/-- Pairs that fail are dropped, and the search runs again while their number halves. -/
def prove (J : Job) : (most : ℕ := 300) → (banned : HashSet ℕ := {}) → (twins : HashMap ℕ ℕ := {}) → Bool
  | 0, _, _ => false
  | n + 1, banned, twins => let F := search J (fun _ => "") banned twins true
    F.parted.isNone &&
      let target (i : ℕ) := F.place.getD (F.of F.entries[i]!.id) 0
      let pairs := (Array.range F.entries.size).filter (F.rep.contains F.entries[·]!.id)
      let bad := failing pairs fun i => F.agree F.entries F.rules i (target i)
      if bad.isEmpty then check J F.toHints else bad.size ≤ n && prove J (min n ((bad.size + 1) / 2)) (banned.insertMany ((F.roots bad).map (F.entries[·]!.id)))
        (.ofList ((pairs.filter fun i => i < F.text ∧ !bad.contains i).toList.map fun i => (i, target i)))
end Readable.Conform
