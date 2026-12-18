-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The check of a job. Arrays of both programs are numbered together, and each points to an equal one (its representative). -/
import KL.ConformAlike
import KL.ConformNormal
namespace Readable.Conform
open KL Std

def joint (right : Bool) (i : ℕ) : ℕ := 2 * i + right.toNat
/-- A definition of one of the programs. -/
inductive Entry
  | define (right : Bool) (id : ℕ) (params : List Var) (body : List KL.Term)
  | ghost (right : Bool) (id : ℕ) (g : Ghost)
deriving Inhabited
def Entry.id : Entry → ℕ | .define b id .. | .ghost b id _ => joint b id
def Entry.reads : Entry → List ℕ | .define b _ _ ts => (ids ts).map (joint b) | .ghost b _ g => g.ids.map (joint b)
/-- Renaming under the views of the other fields, where a coin is an array. -/
def viewed (r : ℕ → ℕ) (i : ℕ) : ℕ := if i % 8 ∈ [5, 6] then i % 8 else 8 * r (i / 8) + i % 8
def viewedTerm (r : ℕ → ℕ) (t : KL.Term) : KL.Term :=
  ⟨t.coef, t.bound, t.fs.map fun f => ((f.1.reid (viewed r)).recoin fun k => (0, viewed r k.2), f.2)⟩
/-- What an entry says, in terms of representatives. Other entries have an empty rule. -/
def Entry.rule (rep : ℕ → ℕ) : Entry → Rule
  | .define b id ps ts => ⟨joint b id, ps, ts.map (.reid (rep <| joint b ·)), .prime⟩
  | .ghost b id (.sum ps ts) => ⟨8 * joint b id + 2, ps, ts.map (viewedTerm (rep <| joint b ·)), .binary⟩
  | .ghost b id (.residue q ps ts) => ⟨8 * joint b id, ps, ts.map (viewedTerm (rep <| joint b ·)), .residue (rep (joint b q))⟩
  | .ghost b _ (.digits ps ts ..) => ⟨0, ps, ts.map (viewedTerm (rep <| joint b ·)), .exact⟩
  | .ghost b id (.sumG ps ts) => ⟨8 * joint b id + 2, ps, ts.map (viewedTerm (rep <| joint b ·)), .third⟩
  | .ghost b _ (.exp ps ts) => ⟨0, ps, ts.map (viewedTerm (rep <| joint b ·)), .exponents⟩
  | _ => ⟨0, [], [], .exact⟩

/-- Untrusted: representatives; places of entries; arrays that both sides have; the text's match of given arrays. -/
structure Hints where
  rep : HashMap ℕ ℕ := {}
  place : HashMap ℕ ℕ := {}
  shared : HashSet ℕ := {}
  /-- (i, j, i'): the left arrays i and i' both equal the right array j. -/
  starts : List (ℕ × ℕ × ℕ) := []
  /-- How long to try. -/
  effort : ℕ := 12
namespace Hints
variable (H : Hints)
def of (x : ℕ) : ℕ := H.rep.getD x x
def ruleOf (S : Scope) (a : ℕ) : Option ℕ := (H.place[if S.field = .prime then a else a / 8]?).filter fun i =>
  i < S.before ∧ S.rules[i]!.id = a ∧ S.rules[i]!.field = S.field ∧ S.field.defines
/-- Unfolds these arrays and all that one side alone has. -/
def opened {S a} (x : Sum S a) (more : List ℕ) (n fuel : ℕ) (most := 0) : Sum S a := let more := HashSet.ofList more
  x.normal (fun a => if more.contains a ∨ !H.shared.contains (if S.field = .prime then a else a / 8)
    then H.ruleOf S a else none) n fuel most
/-- While terms are left, further arrays are unfolded: single products first, then the latest sum. -/
def deeper {S a} (n fuel : ℕ) : ℕ → Sum S a → Sum S a
  | 0, x => x
  | rounds + 1, x => if x.1.isEmpty ∨ (x.1.map (·.fs.length + 8)).sum > fuel / 4 then x else
    let known := ((HashSet.ofList (ids x.1)).toList.filterMap fun a => (H.ruleOf S a).map (a, ·)).filter fun q =>
      x.1.any (·.fs.any (·.1 = .leaf q.1))
    let apart := known.filter fun q => !x.1.all (·.fs.any (·.1 = .leaf q.1))
    let known := if apart.isEmpty ∧ rounds % 2 = 0 then known else apart
    let single := known.filter fun q => S.rules[q.2]!.body.length ≤ 1
    let last := known.filter fun q => known.all (·.2 ≤ q.2)
    deeper n fuel rounds (H.opened x ((if single.isEmpty then last else single).map (·.1)) n fuel
      (if known.isEmpty ∧ rounds < 8 then 8 else 2))
/-- What is left of a sum: at first, and at last. -/
def left (S : Scope) (ts : List KL.Term) (more : List ℕ) : Sum S ts × Sum S ts :=
  let n := above (ts.flatMap (·.free)); let fuel := 32 * H.effort * (ts.length + 50)
  let x := H.opened ⟨ts, .refl⟩ more n fuel; (x, H.deeper n fuel H.effort x)
def vanishes (S : Scope) (ts : List KL.Term) (more : List ℕ := []) : Bool := (H.left S ts more).2.1.isEmpty
/-- The difference of two bodies, at the parameters of the first. -/
def difference (x y : Rule) : List KL.Term :=
  y.body.map (.inst (y.params.zip (x.params.map var)) (above (x.params ++ y.params))) ++ x.body.map .neg
def sums (rules : Array Rule) (i : ℕ) (x y : Rule) : Bool := let ps := y.params.zip (x.params.map var)
  (x.field = y.field ∧ tops x.params = tops y.params) && ((x.params = y.params && x.body = y.body) ||
    (y.params.map (subBy ps) = x.params.map var ∧ ∀ v ∈ x.params, v.name < above (x.params ++ y.params)) &&
      H.vanishes ⟨rules, i, x.field⟩ (difference x y) [y.id])
/-- The entry at place i equals that at the earlier place j. -/
def agree (entries : Array Entry) (rules : Array Rule) (i j : ℕ) : Bool :=
  let x := entries[i]!; let y := entries[j]!; let sums (_ : Unit) := H.sums rules i rules[i]! rules[j]!
  j < i && match x, y with
  | .define .., .define .. | .ghost _ _ (.sum ..), .ghost _ _ (.sum ..)
  | .ghost _ _ (.residue ..), .ghost _ _ (.residue ..) | .ghost _ _ (.sumG ..), .ghost _ _ (.sumG ..)
  | .ghost _ _ (.exp ..), .ghost _ _ (.exp ..) => sums ()
  | .ghost _ _ (.digits _ _ a b c d), .ghost _ _ (.digits _ _ a' b' c' d') => (a = a' ∧ b = b' ∧ c = c' ∧ d = d') && sums ()
  | .ghost _ _ (.bits _ s), .ghost _ _ (.bits _ s') => s = s' && x.reads.map H.of = y.reads.map H.of
  | _, _ => false
/-- All ways to give each of the variables vs one of ws of its size. -/
def namings : List Var → List Var → List (List (Var × Aff))
  | [], _ => [[]]
  | v :: vs, ws => if v.top = 0 then (namings vs ws).map ((v, num 0) :: ·) else
      (ws.filter (·.top = v.top)).flatMap fun w => (namings vs (ws.erase w)).map ((v, var w) :: ·)
/-- If the sum us is 0 at all indices, so is ts. -/
def follows (S : Scope) (us ts : List KL.Term) : Bool :=
  let free (l : List KL.Term) := (l.flatMap (·.free)).eraseDups; let n := above (free ts ++ free us)
  (namings (free us) (free ts)).any fun ps =>
    ((∀ q ∈ ps, q.2.most ≤ q.1.top) ∧ ∀ t ∈ us, ∀ u ∈ t.free, ∀ v ∈ (subBy ps u).vars, v.name < n) &&
    let vs := us.map (.inst ps n); (H.vanishes S (ts ++ vs.map .neg) || H.vanishes S (ts ++ vs))
def equivalent (S : Scope) (l r : List (List KL.Term)) : Bool :=
  let from' (l : List (List KL.Term)) (c) := [{ H with effort := 1 }, H].any fun H => l.any (H.follows S · c)
  l.all (from' r) && r.all (from' l)
/-- A claim on the left: a rule as it stands, or a consequence. -/
def states (S : Scope) : List KL.Term → Bool
  | [] => true
  | t :: rest =>
    let t := t.reid (joint false); let ts := t :: rest.map (.reid (H.of <| joint false ·)); let a := (ids [t]).headD 0
    (H.place[a]?.any fun i => S.rules[i]?.any fun r => (i < S.before ∧ r.field = S.field ∧ r.field.defines) ∧
      ts = (equal (leaf r.id r.params) r.body).terms) ||
      H.vanishes S ts [a]
end Hints

/-! ## Both programs side by side -/
def Entry.closed (now : ℕ) : Entry → Bool
  | .define _ _ ps ts => closedIn now ps [] ts ∧ ps.Nodup
  | .ghost _ _ (.sum ps ts) | .ghost _ _ (.residue _ ps ts) | .ghost _ _ (.digits ps ts ..)
  | .ghost _ _ (.sumG ps ts) | .ghost _ _ (.exp ps ts) => (∀ t ∈ ts, t.free ⊆ ps) ∧ ps.Nodup
  | _ => true
/-- The definitions so far; the arrays that must not change any more; pairs of equal arrays. -/
structure Walk where
  (left right : Array Entry := #[])
  kept : HashSet ℕ := {}
  links : HashSet (ℕ × ℕ) := {}
  now : ℕ := 0
  oracles : List (ℕ × ℕ)
def Walk.keep (W : Walk) (l : List ℕ) : Walk := { W with kept := W.kept.insertMany l }
def Walk.link (W : Walk) (l : List (ℕ × ℕ)) : Walk :=
  { W with links := W.links.insertMany l, kept := W.kept.insertMany (l.flatMap fun q => [joint false q.1, joint true q.2]) }
def Walk.free (W : Walk) (l r : List ℕ) : Bool := (∀ i ∈ l, joint false i ∉ W.kept) ∧ ∀ j ∈ r, joint true j ∉ W.kept
def Walk.push (W : Walk) (b : Bool) (e : Entry) : Walk :=
  if b then { W with right := W.right.push e } else { W with left := W.left.push e }
/-- A definition without a place is not used. -/
def Walk.note (W : Walk) (H : Hints) (b : Bool) (e : Entry) : Option Walk := if e.id ∈ W.kept then none else
  if !H.place.contains e.id then some W else
  if e.id ∉ e.reads ∧ e.closed W.now then some ((W.keep (e.id :: e.reads)).push b e) else none
def defining (b : Bool) : Ops → Option (Entry × Ops)
  | .define id ps ts o => some (.define b id ps ts, o) | .ghost id g o => some (.ghost b id g, o) | _ => none
def walk (H : Hints) : ℕ → Ops → Ops → Walk → Option Walk
  | 0, _, _, _ => none
  | n + 1, l, r, W => match defining false l with
    | some q => (W.note H false q.1).bind (walk H n q.2 r)
    | none => match defining true r with
      | some q => (W.note H true q.1).bind (walk H n l q.2)
      | none => match l, r with
        | .check [], .check [] => some W
        | .send i s l, .send j s' r =>
          if (s = s' ∧ width i = width j) ∧ W.free [i] [j] then walk H n l r (W.link [(i, j)]) else none
        | .commit i a b l, .commit j a' b' r => if a = a' ∧ b = b' ∧ width i = width j then
            walk H n l r { W with oracles := (i, j) :: W.oracles } else none
        | .query i f M a b c l, .query j f' M' a' b' c' r => let W := W.keep [joint false M, joint true M']
          if (a = a' ∧ b = b' ∧ c = c' ∧ width f = width f') ∧ W.free [i] [j] ∧ H.of (joint false M) = H.of (joint true M') ∧
            (W.oracles.map (·.1)).idxOf f = (W.oracles.map (·.2)).idxOf f' then walk H n l r (W.link [(i, j)]) else none
        | .draw now counts made l, .draw now' counts' made' r =>
          if (now = now' ∧ counts = counts' ∧ W.now ≤ now) ∧ W.free (made.map (·.1)) (made'.map (·.1)) then
            let pairs := (made'.map fun q => (H.of (joint true q.1) / 2, q.1)).filter fun q =>
              (made.lookup q.1).isSome ∧ made.lookup q.1 = made'.lookup q.2
            walk H n l r ({ W with now := now + 1 }.link pairs) else none
        | _, _ => none

/-- A test of all numbers under n, on all cores. -/
def everywhere (n : ℕ) (ok : ℕ → Bool) : Bool :=
  (((List.range 4096).map fun k => Task.spawn fun _ =>
    (List.range (n / 4096 + 1)).all fun i => n ≤ 4096 * i + k || ok (4096 * i + k)).map (·.get)).all id
def Hints.rank (H : Hints) (x : ℕ) : ℕ := H.place[x]?.elim 0 (· + 1)
/-- Why x may point to y. -/
def Hints.grounded (H : Hints) (W : Walk) (entries : Array Entry) (rules : Array Rule) (x y : ℕ) : Bool :=
  match H.place[x]?, H.place[y]? with
  | some i, some j => (i < entries.size ∧ entries[i]!.id = x ∧ entries[j]!.id = y) && H.agree entries rules i j
  | _, _ => y % 2 = 0 ∧ if x % 2 = 1 then (y / 2, x / 2) ∈ W.links else
      ∃ q ∈ H.starts, (x / 2, q.2.1) ∈ W.links ∧ (y / 2, q.2.1) ∈ W.links
def Hints.claims (H : Hints) (own : List (ℕ × ℕ)) (b : Bool) (cs : List Claim) : List (List KL.Term) :=
  cs.map (·.terms.map (.reid fun i => (own.find? (·.2 = i)).elim (H.of (joint b i)) (joint false ·.1)))
def Hints.settled (H : Hints) (J : Job) (W : Walk) : Bool :=
  let entries := W.left ++ W.right; let rules := entries.map (·.rule H.of); let S : Scope := ⟨rules, rules.size, .prime⟩
  let pairs := H.rep.toList.toArray; let facts := J.facts.toArray
  (everywhere entries.size (fun i => ∀ y ∈ entries[i]!.reads, H.rank y ≤ i) &&
    everywhere pairs.size fun i => H.grounded W entries rules pairs[i]!.1 pairs[i]!.2) &&
  (everywhere facts.size (facts[·]?.all (H.states S ·.terms)) &&
    J.equal.all fun q => H.of (joint false q.1) = H.of (joint true q.2)) &&
  (H.equivalent S (H.claims [] false J.checks.1) (H.claims [] true J.checks.2) &&
    H.equivalent S (H.claims [] false J.reads.1) (H.claims J.own true J.reads.2)) && W.free (J.own.map (·.1)) (J.own.map (·.2))
/-- **The check.** -/
def check (J : Job) (H : Hints) : Bool := let given := (H.starts.map fun q => (q.1, q.2.1)).filter fun q => J.given q.1 q.2
  (walk H (2 ^ 40) J.left J.right (Walk.link { oracles := J.oracles } given)).any (H.settled J)
end Readable.Conform
