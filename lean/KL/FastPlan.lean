-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FastPlan.lean: a plan's run at real size, with the check on hopes in the same pass. -/
import KL.SwiftTop
import KL.Tail
set_option linter.unusedSectionVars false
namespace KL

/-- An act, or the coefficients of claim i of side d, as it stands. -/
inductive Cue | act (a : Act) | coefs (id d i D : ℕ)
def Cue.at (claim : ℕ → ℕ → Option Claim) : Cue → Act
  | .act a => a
  | .coefs id d i D => .own id (match claim d i with | some ⟨k :: rest, ts⟩ => .coefs k rest (ts.filter (!·.rides k)) D | _ => .stack [])
def State.claim (z : State) (d i : ℕ) : Option Claim := z.sides[d]?.bind (·.todo.claims[i]?)
def expand (cfg : Config) : List Cue → List Move → State → List Act
  | [], _, _ => []
  | .act (.next keep a) :: cs, m :: ms, z => .next keep a :: expand cfg cs ms ((step cfg z m).getD z)
  | c :: cs, ms, z => c.at z.claim :: expand cfg cs ms z
def Heap.Sub (b : Heap) (P : Props) : Prop := (∀ c, b.has c → c ∈ P.claims) ∧ ∀ d, b.debts.contains d → d ∈ P.debts
def setOf (l : List ℕ) : Std.HashSet ℕ := l.foldl .insert {}
def loadAll {α : Type} (t : Std.HashMap ℕ α) (l : List (ℕ × α)) : Std.HashMap ℕ α := l.foldr (fun q t => t.insert q.1 q.2) t
/-- What stays the same along a plan. -/
structure Job where
  cfg : Config
  owed : Heap
  base : Std.HashSet ℕ
  (maskParams : List Var) (maskBody : List Term) (slots size : ℕ)
  tails : List Hope
  marks : Std.HashSet ℕ
def Job.of (cfg : Config) (owed : Props) (ps : List Var) (body : List Term) (slots size : ℕ) (ts : List Hope) : Job :=
  ⟨cfg, .add {} owed, setOf (wts :: cfg.book.base ++ cfg.own), ps, body, slots, size, ts, setOf (ts.flatMap (·.marks))⟩
structure Brain where
  x : Swift
  left : List Move
  made : Std.HashMap ℕ How
  dep : Std.HashMap ℕ ℕ
  facts : List Fact
  found : Std.HashSet Fact
  (all mine : Heap)
  /-- True claims that moves are changing. -/
  flow : List Claim

namespace Brain
variable (J : Job) (b : Brain)
def of (h : Mind) : Brain := ⟨.of h.z, h.left, loadAll {} h.made, loadAll {} h.dep, h.facts, h.facts.foldl .insert {}, .add {} h.all, .add {} h.mine, []⟩
def look : Look := ⟨(b.made[·]?), (b.dep[·]?), (b.x.fixed[·]?), b.x.oracles⟩
def has (i : ℕ) : Bool := b.x.fixed.contains i || b.made.contains i
def knows (mine : Bool) (c : Claim) : Bool := b.all.has c || c ∈ b.flow || mine && b.mine.has c
def holds (mine : Bool) (P : Props) : Bool := P.claims.all (b.knows mine) && P.debts.all fun d => b.all.debts.contains d || mine && b.mine.debts.contains d
def claim (d i : ℕ) : Option Claim := b.x.lanes[d]?.bind (·.claims[i]?.map (·.1))
def derive (mine : Bool) : Why → Option Props
  | .trust _ => none
  | .rule P ps => if J.owed.holds P ∧ P.names = [] ∧ reidBy ps wts = wts ∧ ∀ i ∈ P.ids, if J.base.contains i then reidBy ps i = i ∧ i ≠ mask
      else b.made[reidBy ps i]? = some (.witness i) then some (P.reid (reidBy ps)) else none
  | .infer r => (r.quick J.cfg.book b.found).bind fun q => if b.holds mine q.1 then some q.2 else none
  | .prove c why => if asks b.x.now (b.knows mine) c why then some ⟨[c], []⟩ else none
  | .twin u v vs => if b.made[u]?.any fun how => b.made[v]? = some how ∧ (match how with | .witness _ => true | _ => false : Bool) then some ⟨[same u v vs], []⟩ else none
  | .swap c like => if b.knows mine c ∧ (∀ q ∈ like, q.2.2.Nodup ∧ b.knows mine (same q.2.1 q.1 q.2.2)) ∧
        ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ j ∈ f.1.ids, ∀ q ∈ like.lookup j, f.1 = .leaf j ∧ inShape f.2 (tops q.2)
      then some ⟨[c.reid fun j => ((like.lookup j).map (·.1)).getD j], []⟩ else none
  | .seal => if mine ∧ mask ∈ J.cfg.own ∧ closedIn 0 J.maskParams [] J.maskBody ∧ b.x.fixed[mask]? = some (tops J.maskParams) ∧ ∀ i ∈ KL.ids J.maskBody, i ≠ mask ∧
        (i ∈ J.cfg.book.base ++ J.cfg.own ∨ b.made[i]?.any fun | .random .. => true | _ => false)
      then some ⟨[equal (leaf mask J.maskParams) J.maskBody], []⟩ else none
  | .back r => (r.apply (b.made[·]?) b.found).bind fun q => if b.holds mine q.1 then some q.2 else none
/-- The side of a step or merge, the claims that it changes, and those that it uses. -/
def rests (a : ℕ) : Move → Option (ℕ × List Claim × List Claim)
  | .claim d i y => (b.x.lanes[d]?.bind (pull i ·.claims)).bind fun q => if b.knows true q.1.1 then
      (match y with | .round sent => b.made[a]?.bind (roundRests a q.1.1 sent) | _ => some y.uses).map (d, [q.1.1], ·) else none
  | .merge d i j _ => (b.x.lanes[d]?.bind (pull i ·.claims)).bind fun q => (pull j q.2).map fun q' => (d, [q.1.1, q'.1.1], [])
  | _ => none
def gains (m : Move) : List (Props × Props) := let z : State := ⟨0, [], [], [], {}, [], [], [], match m with | .choose .. => b.x.lanes.map (·.side) | _ => []⟩
  match m with
  | .learn r => (r.quick J.cfg.book b.found).toList | .pay _ r => (r.turned.bind (·.quick J.cfg.book b.found)).toList | .query id f M s i r => if b.found.contains (.oneHot M (s.top + 1) (i.top + 1)) then [({}, ⟨[picked id (leaf M [s, i]) f s i [r]], []⟩)] else []
  | _ => Mind.gains J.cfg ⟨z, [], [], [], [], {}, {}, []⟩ 0 z m
def first (d : ℕ) : List Claim := ((b.claim d 0).filter (!·.terms.isEmpty)).toList
def move (m : Move) : Option Brain := (b.x.step J.cfg m).map fun x => { b with x, left := b.left.tail }
def step : Act → Option Brain
  | .own id how => (b.look.needs how).bind fun d => if ¬b.has id ∧ how.ok b.x.now J.slots J.size then some { b with
      made := b.made.insert id how, dep := b.dep.insert id d, facts := how.facts id ++ b.facts, found := (how.facts id).foldl .insert b.found, all := b.all.add ⟨how.claims id, []⟩ } else none
  | .next false a => b.left.head?.bind fun m => if (∀ i ∈ m.news, ¬b.has i) ∧ ∀ q ∈ m.takes, q.2 = none then match b.rests a m with
      | some (d, old, used) =>
        if (old ++ used).all (b.knows false) then (move J { b with flow := b.flow.filter (· ∉ old) } m).map fun b => { b with flow := b.first d ++ b.flow }
        else if (old ++ used).all (b.knows true) then (b.move J m).map fun b => { b with mine := b.mine.add ⟨b.first d, []⟩ } else b.move J m
      | none => let l := (b.gains J m).partition (b.holds false ·.1); let mine := l.2.filter (b.holds true ·.1); let deps := b.look.newDeps m
        move J { b with dep := loadAll b.dep deps, facts := m.facts ++ b.facts, found := m.facts.foldl .insert b.found, all := l.1.foldl (·.add ·.2) b.all, mine := mine.foldl (·.add ·.2) b.mine } m
      else none
  | .next true _ => b.left.head?.bind fun m => m.takes.bind fun q => b.made[q.1]?.bind fun how => (b.move J m).bind fun b =>
      if if q.2 = none then ¬b.x.shown.contains q.1 else how.shape = q.2 ∧ (width q.1 = 16 ∨ how.short) then some b else none
  | .know mine why => (b.derive J mine why).bind fun P => if P.every b.has ∧ (¬mine → P.every fun i => J.cfg.own.all (· != i))
      then some (if mine then { b with mine := b.mine.add P } else { b with all := b.all.add P }) else none
  | .hope d => if d.ids.all b.has ∧ ∀ i ∈ d.ids, i ∉ J.cfg.own then some { b with all := b.all.add ⟨[], [d]⟩ } else none
  | .drop P => some { b with all := b.all.del P, mine := b.mine.del P }
def timely : Act → Bool
  | .own id _ => !J.marks.contains id
  | .next .. => match b.left with
    | .draw _ counts made _ :: _ => made.isEmpty || J.tails.all (·.timely b.has counts made)
    | ms => ms.head?.all (·.news.all (!J.marks.contains ·))
  | .hope d => J.tails.any (·.gives (b.made[·]?) (b.holds false) d)
  | _ => true
/-- The run; on a no, the number of the cue. -/
def run : List Cue → ℕ → Brain → Except ℕ Brain
  | [], _, b => .ok b
  | c :: cs, n, b => let a := c.at b.claim; match if b.timely J a then b.step J a else none with
    | none => .error n
    | some b => run cs (n + 1) b
def complete : Bool := b.left.isEmpty ∧ (∀ c ∈ b.x.checks, b.knows (!c.shared J.cfg) c) ∧ ∀ t ∈ J.tails, t.marks.all b.has
end Brain
end KL
