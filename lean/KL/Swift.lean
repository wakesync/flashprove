-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Swift.lean: the kernel's run at real size, with the tosses and the verifier's operations in the same pass. -/
import KL.SwiftBag
import KL.Ops
set_option linter.unusedSectionVars false
namespace KL
open scoped NNRat

/-- A side; a claim is marked once all its coins are past, and all from depth on are marked. -/
structure Lane where
  claims : List (Claim × Bool)
  debts : List Debt
  goals : List Props
  depth : ℕ := 0
  held : Sack Claim := {}
  owed : Sack Debt := {}
def Lane.side (s : Lane) : Side := ⟨⟨s.claims.map (·.1), s.debts⟩, s.goals⟩
def Side.lane (s : Side) : Lane := ⟨s.todo.claims.map (·, false), s.todo.debts, s.goals, s.todo.claims.length, .put {} s.todo.claims, .put {} s.todo.debts⟩
def Lane.front (s : Lane) : List (Claim × Bool) := s.claims.take s.depth
def Lane.mark (now : ℕ) : Lane → Lane | ⟨cs, ds, g, n, h, o⟩ => let q := cs.splitAt n; let a := q.1.map fun q => if q.2 then q else (q.1, cold now q.1.terms); ⟨a ++ q.2, ds, g, (a.rdropWhile (·.2)).length, h, o⟩
def onNth (f : Lane → Option Lane) : ℕ → List Lane → Option (List Lane)
  | 0, s :: l => (f s).map (· :: l)
  | n + 1, s :: l => (onNth f n l).map (s :: ·)
  | _, [] => none
structure Swift where
  now : ℕ
  fixed : Std.HashMap ℕ (List ℕ)
  shown : Std.HashSet ℕ
  oracles : List ℕ
  known : Heap
  live : List Claim
  (sure : Std.HashSet Fact) (lucky : List Fact) (facts : Std.HashSet Fact)
  lanes : List Lane
  /-- The tosses, and the moves that the verifier acts on with their rounds, last first. -/
  tossed : List (ℕ × ℚ≥0)
  kept : List (ℕ × Move)
  opened : Std.HashSet ℕ
  log : Log Claim := {}
  dues : Log Debt := {}

namespace Swift
variable (cfg : Config) (x : Swift)
def load (t : Std.HashMap ℕ (List ℕ)) (l : List (ℕ × List ℕ)) : Std.HashMap ℕ (List ℕ) := l.foldr (fun q t => t.insert q.1 q.2) t
def of (z : State) : Swift := ⟨z.now, load {} z.fixed, z.shown.foldl .insert {}, z.oracles, .add {} z.known, z.live, z.sure.foldl .insert {}, z.lucky, (z.sure ++ z.lucky).foldl .insert {}, z.sides.map (·.lane), [], [], z.oracles.foldl .insert {}, {}, {}⟩
@[inline] def know (P : Props) : Swift := { x with known := x.known.add P, log := x.log.add P.claims, dues := x.dues.add P.debts }
def neat (i : ℕ) : Bool := x.fixed.contains i && cfg.own.all (· != i)
def oldAll (P : Props) : Bool := P.every x.fixed.contains
def watch (counts : List ℕ) (made : List (ℕ × ℕ × Made)) (f : Fact) : Option ℚ≥0 := match f with
  | .luck (.late q now c) => if x.neat cfg q && allRead now (x.neat cfg) c then (Luck.late q now (c.hot now)).watch cfg.p made else none
  | .luck (.third q now c) => if allRead now (x.neat cfg) c then (Luck.third q now (c.hot now)).watch cfg.p made else none
  | .luck l => if l.old.all (x.neat cfg) then l.watch cfg.p made else none
  | _ => watchErr cfg ⟨x.now, (f.ids.filter x.fixed.contains).map (·, []), [], [], {}, [], [], x.lucky, []⟩ counts made f
def degs (now : ℕ) : List (Claim × Bool) → ℕ × List Claim → ℕ × List Claim
  | [], m => m
  | (_, true) :: l, m => degs now l m
  | (c, false) :: l, m => let d := maxDeg now c.terms 0
      degs now l (if d = 0 then m else if allOld (· ∉ cfg.own) c.terms then (max d m.1, m.2) else (m.1, m.2 ++ [c]))
def burden (now : ℕ) (s : Lane) : ℕ := let m := degs cfg now s.front (0, []); if m.2.isEmpty then m.1 else m.1 + charges cfg now m.2
def degrees : ℕ := (x.live.map (maxDeg x.now ·.terms 0)).sum + (x.lanes.map (burden cfg x.now)).sum
@[inline] def fix (id : ℕ) (shape : List ℕ) (shown : Bool) (keep : Option Move) (new : List Claim) : Option Swift :=
  if x.fixed.contains id then none else some (know { x with
    fixed := x.fixed.insert id shape, shown := if shown then x.shown.insert id else x.shown, kept := keep.toList.map (x.now, ·) ++ x.kept } ⟨new, []⟩)
@[inline] def side (d : ℕ) (f : Swift → Lane → Option Lane) : Option Swift := let l := x.lanes; let x := { x with lanes := [] }; (onNth (f x) d l).map fun l => { x with lanes := l }
def spent (k : Heap) (c : Claim) : Bool := c.terms.isEmpty || k.has c
def step (m : Move) : Option Swift := match m with
  | .draw work counts made watch => (watch.mapM (x.watch cfg counts made)).bind fun errs =>
      if work ≤ 55 ∧ counts.sum ≤ 2 ^ 60 ∧ (made.map (·.1)).Nodup ∧ (∀ q ∈ made, ¬ x.fixed.contains q.1 ∧ q.2.2.fits (counts.getD q.2.1 0)) ∧
        x.live.all (covers x.now counts) ∧ x.lanes.all (·.front.all fun q => q.2 || covers x.now counts q.1)
      then let err := slack * x.degrees cfg / cfg.p + errs.sum; let facts := drawFacts made
        some (know { x with
          now := x.now + 1, fixed := load x.fixed (made.map fun q => (q.1, q.2.2.shape)), shown := (made.map (·.1)).foldl .insert x.shown
          sure := facts.foldl .insert x.sure, lucky := watch ++ x.lucky, facts := (facts ++ watch).foldl .insert x.facts
          lanes := x.lanes.map (·.mark (x.now + 1))
          tossed := (work, err) :: x.tossed, kept := (x.now, m) :: x.kept } ⟨[], made.flatMap fun q => q.2.2.debts q.1⟩) else none
  | .send id shape => x.fix id shape true m []
  | .commit id n rows => if 0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows then (x.fix id [n - 1, rows - 1] false m []).map fun y => { y with oracles := id :: y.oracles, opened := y.opened.insert id } else none
  | .query id f M s i r => if x.opened.contains f ∧ x.fixed[f]? = some [i.top, r.top] ∧ x.shown.contains M ∧ x.sure.contains (.oneHot M (s.top + 1) (i.top + 1)) ∧ [s, i, r].Nodup
      then x.fix id [s.top, r.top] true m [picked id (leaf M [s, i]) f s i [r]] else none
  | .define id params body => if allOld (x.neat cfg) body ∧ cold x.now body ∧ (∀ t ∈ body, t.free ⊆ params) ∧ params.Nodup
      then let b := allOld x.shown.contains body; x.fix id (tops params) b (if b then m else none) [equal (leaf id params) body] else none
  | .ghost f => (ghostLeaf f).bind fun q => if q.2.2.all (x.neat cfg) then let b := (f.told (·.all x.shown.contains)).isSome; (x.fix q.1 q.2.1 b (if b then m else none) []).map fun y => { y with sure := y.sure.insert f, facts := y.facts.insert f } else none
  | .assert d P keep => if x.oldAll P then x.side d fun _ ⟨cs, ds, g, n, h, o⟩ => some ⟨P.claims.map (·, false) ++ cs, P.debts ++ ds, if keep then g.map P.add else g, P.claims.length + n, h.put P.claims, o.put P.debts⟩ else none
  | .pay d r => (r.quick cfg.book x.facts).bind fun q => x.side d fun x ⟨cs, ds, g, n, h, o⟩ =>
      let a := h.pay (·.1) x.log (spent x.known) q.2.claims cs; let b := o.pay id x.dues x.known.debts.contains q.2.debts ds
      if (q.1.claims.all fun c => x.known.has c || a.2.has c != 0) && q.1.debts.all fun e => x.known.debts.contains e || b.2.has e != 0 then some ⟨a.1, b.1, g, n, a.2, b.2⟩ else none
  | .claim d i y => if y.old x.fixed.contains then x.side d fun x ⟨cs, ds, g, n, h, o⟩ => (pull i cs).bind fun q => let h := h.take q.1.1
      (y.ask x.now (fun c => x.known.has c || h.has c != 0) x.live q.1.1).map fun c => ⟨(c, false) :: q.2, ds, g, 1 + n, h.put [c], o⟩ else none
  | .merge d i j k => x.side d fun x ⟨cs, ds, g, n, h, o⟩ => (pull i cs).bind fun a => (pull j a.2).bind fun b => (merge x.now k a.1.1 b.1.1).map fun c => ⟨(c, false) :: b.2, ds, g, 1 + n, ((h.take a.1.1).take b.1.1).put [c], o⟩
  | .learn r => (r.quick cfg.book x.sure).bind fun q => if x.known.holds q.1 ∧ q.2.every (x.neat cfg) then some (x.know q.2) else none
  | .prove c why => if asks x.now x.known.has c why ∧ allOld (x.neat cfg) c.terms then some (x.know ⟨[c], []⟩) else none
  | .forget P => some { x with known := x.known.del P }
  | .trust .. => none
  | .born n => if 0 < n ∧ n < 2 ^ 127 then some { x with live := ⟨[], [⟨n, [], []⟩]⟩ :: x.live } else none
  | .live i y stay => (pull i x.live).bind fun q => let rest := if stay then x.live else q.2
      match y with
      | none => some { x with live := rest }
      | some y => (y.ask x.now x.known.has x.live q.1).bind fun c => if allOld (x.neat cfg) c.terms then some { x with live := c :: rest } else none
  | .choose b common => (KL.step cfg ⟨0, (b.filter x.fixed.contains).map (·, []), [], [], {}, [], [], [], x.lanes.map (·.side)⟩ (.choose b common)).bind fun z =>
      if z.sides.all (x.oldAll ·.todo) then some { x with lanes := z.sides.map (·.lane) } else none
  | .invert id a fs => if x.known.holds ⟨[equal (leaf a []) [⟨1, [], fs⟩], equal (leaf id []) [one (.power a, [num (cfg.p - 2)])]], []⟩ ∧ ∀ f ∈ fs, ∃ k ∈ f.1.names, k.1 < x.now
      then some (know { x with live := zero (leaf id []) :: x.live } ⟨[⟨[], [⟨1, [], leaf id [] :: fs⟩, ⟨-1, [], []⟩]⟩], []⟩) else none
/-- The run; on a no, the number of the move. -/
def run : List Move → ℕ → Swift → Except ℕ Swift
  | [], _, x => .ok x
  | m :: ms, n, x => match x.step cfg m with
    | none => .error n
    | some y => run ms (n + 1) y
def checks : List Claim := x.lanes.flatMap (·.claims.map (·.1))
def goals : List Props := x.lanes.flatMap (·.goals)
def final : Bool := x.lanes.length = 1 ∧ x.lanes.flatMap (·.debts) = [] ∧ ∀ c ∈ x.checks, c.pending = [] ∧ cold x.now c.terms ∧ allOld (fun i => x.shown.contains i || i ∈ cfg.own) c.terms
def wrap (next : Ops) : ℕ × Move → Ops
  | (now, .draw _ counts made _) => .draw now counts made next
  | (_, .send id shape) => .send id shape next
  | (_, .commit id n rows) => .commit id n rows next
  | (_, .query id f M s i r) => .query id f M s.top i.top r.top next
  | (_, .define id params body) => .define id params body next
  | (_, .ghost (.is id g)) => .ghost id g next
  | _ => next
def ops : Ops := x.kept.foldl wrap (.check (x.checks.filter (·.shared cfg)))
/-- Each goal holds these claims and, if asked, one of the rules. -/
def meets (more : Props) (rules : Option (List Props)) : Bool := x.goals.all fun g => let b := Heap.add {} g; b.holds more && rules.all (·.any b.holds)
end Swift
end KL
