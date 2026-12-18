-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Rule.lean: debts (claims that aren't polynomials), facts, and the rules that give claims and debts from others. -/
import KL.Bin
import KL.Half
set_option linter.unusedSectionVars false
namespace KL
open Finset Function

/-- Reserved leaves: the domain's points; the given word, its answers, points and value; the weights; the copy (offline); a client's mask. -/
abbrev dom := 0
abbrev given := 1
abbrev givenAns := 2
abbrev givenZ := 3
abbrev givenVal := 4
abbrev wts := 5
abbrev copy := 6
abbrev mask := 7

structure Close where
  (a b n : ℕ) (rows : List ℕ) (e : ℕ)
deriving DecidableEq, Repr
structure Near where
  (r y K n m : ℕ) (rows : List ℕ) (e : ℕ)
deriving DecidableEq, Repr
structure Word where
  (f ans z rows : ℕ) (code : Code)
deriving DecidableEq, Repr
inductive Debt
  | close (c : Close) | near (n : Near) | member (w : ℕ) (O : Word) (lo : ℕ) | good (O : Word) (lo cnt : ℕ)
  | within (a : ℕ) (shape : List ℕ) (lo hi : ℤ) | tally (a : ℕ) (shape : List ℕ) (T : ℕ) | format
  | among (a : ℕ) (shape : List ℕ) (V top : ℕ) | counted (pre : List ℕ) (parts : Parts) (V top c : ℕ) | balance (pre : List ℕ) (left right : Parts)
  | over (o : Over) | late (q : Option ℕ) (o : Over) | ranged (r : Extent) | single (t : Chart) (outer : List ℕ)
  | rowsAmong (a : ℕ) (shape : List ℕ) (V top limbs : ℕ) | countedRows (pre : List ℕ) (parts : Parts) (V top c limbs : ℕ) | third (log : Bool) (o : Over)
  | far (K n m d : ℕ) | follows (src : List (ℕ × ℕ)) (ghosts : List (ℕ × Ghost)) (needs gives : List Claim) | shaped (a : ℕ) (shape : List ℕ)
deriving DecidableEq, Repr
structure Props where
  claims : List Claim := []
  debts : List Debt := []
deriving DecidableEq, Repr
/-- A prescribed table: its own rules, those that say that a tensor is whole, what one setting rests on, and further leaves that only its rules and its copies have. -/
structure Table where
  (T : ℕ) (ps : List Var) (rows : List Var) (rules : List (List Term)) (wholes : List (List Term × ℤ × ℤ)) (rests : Props) (inner : List ℕ := [])
deriving DecidableEq, Repr
/-- A fact that the function's author owes for all leaves, such as the sign of an entry rule. -/
structure Law where
  (needs gives : Props)
deriving DecidableEq, Repr
/-- A law on claims with coins, as a law of the book. -/
def Law.filed (L : Law) (src : List ℕ) (ghosts : List (ℕ × Ghost)) : Law := ⟨{}, ⟨[], [.follows (src.map fun i => (i, i)) ghosts L.needs.claims L.gives.claims]⟩⟩
/-- A set V with its members, counts and points. In a set of rows, x is the number of limbs. -/
structure Listed where
  (parts : Parts) (V top c x : ℕ)
deriving DecidableEq, Repr
/-- A toss k that has added rows of O, whose value is W, to a single fold; rest [point, row] is what the skipped columns add to the answers. -/
structure Lain where
  (lap : Lap) (k : Name) (O : Word) (W rest : ℕ)
deriving DecidableEq, Repr
inductive Fact
  | isRef (t : Table) | isNear (X : ℕ) (n : Near) | isValue (W : ℕ) (O : Word) | oneHot (M t n : ℕ) | isBinary (b a : ℕ) (shape : List ℕ) (w : ℕ)
  | dist (K n m d : ℕ) | groups (c : Close) (parts : List (ℕ × ℕ × ℕ)) (g : ℕ)
  | spots (all : List (Close × ℕ × ℕ)) | outside (f z rows : ℕ) (C : Code) | pinned (g f z rows : ℕ) (C : Code)
  | mix (B : Word) (lo₀ : ℕ) (O : Word) (lo cnt : ℕ) (k : Name) | subsets (y A B row col blocks u u' R : ℕ) | tied (O : Word) | narrow (K n B : ℕ) | grouped (M n m : ℕ)
  | sets (pre : List ℕ) (all : List Listed) (w : ℕ) | isCount (c : ℕ) (pre : List ℕ) (parts : Parts) (V top : ℕ)
  | diagonals (y A B row col R : ℕ) | is (id : ℕ) (g : Ghost) | luck (l : Luck) | unit (id n : ℕ)
  | rowSets (pre : List ℕ) (all : List (Listed × Name)) (w : ℕ) | unitG (id n : ℕ) | wired (M R q : ℕ)
  | oneToss (a : ℕ) (m : Made) (b : ℕ) (m' : Made)
  | forced (id : ℕ) (P : Props) (inner : List ℕ) (out : ℕ) (shape : List ℕ) | implies (src : List ℕ) (ghosts : List (ℕ × Ghost)) (L : Law)
  | laps (z m : ℕ) (C : Code) (done : List Lain) (todo : List (Lap × ℕ))
  | part (K n m v d : ℕ) | even (K n : ℕ) | corners (h : Halved) | sampled (h : Halved) (start : ℕ) (steps : Slopes) (q : Name × ℕ)
  | charge (a b : ℕ) | tossed (made : List (ℕ × ℕ × Made)) | shaped (id : ℕ) (shape : List ℕ)
deriving DecidableEq, Repr

def Word.ids (O : Word) : List ℕ := [O.f, O.ans, O.z]
def Debt.ids : Debt → List ℕ
  | .close c => [c.a, c.b] | .near n => [n.r, n.y, n.K] | .member w O _ => w :: O.ids | .good O _ _ => O.ids
  | .within a .. | .tally a .. | .far a .. | .shaped a _ => [a] | .format => [wts] | .follows src .. => src.map (·.2)
  | .among a _ V _ => [a, V] | .counted _ parts V _ c => V :: c :: parts.map (·.1) | .balance _ A B => A.map (·.1) ++ B.map (·.1)
  | .over o | .third _ o => o.ids | .late q o => q.toList ++ o.ids | .ranged r => under (KL.ids r.terms)
  | .single _ outer => outer | .rowsAmong a _ V .. => [a, V] | .countedRows _ parts V _ c _ => V :: c :: parts.map (·.1)
def Debt.names : Debt → List Name | .over o | .late _ o | .third _ o => o.c.pending ++ KL.names o.c.terms | _ => []
def Props.ids (P : Props) : List ℕ := P.claims.flatMap (KL.ids ·.terms) ++ P.debts.flatMap Debt.ids
def Props.names (P : Props) : List Name := (P.claims.flatMap fun c => c.pending ++ KL.names c.terms) ++ P.debts.flatMap Debt.names
def Table.terms (t : Table) : List Term := t.rules.flatten ++ t.wholes.flatMap (·.1)
/-- The last place; a place is the number of an index of ps. -/
def Table.top (t : Table) : ℕ := volume (tops t.ps) - 1
def Fact.ids : Fact → List ℕ
  | .isRef t => t.T :: (KL.ids t.terms).filter (· ∉ t.T :: t.inner) | .isNear X n => [X, n.r, n.y, n.K] | .isValue W O => W :: O.ids | .oneHot M .. | .grouped M .. => [M] | .isBinary b a .. => [b, a]
  | .corners h => h.ids | .sampled h start steps q => start :: q.2 :: (h.ids ++ steps.map (·.2))
  | .dist K .. | .narrow K .. | .part K .. | .even K _ => [K] | .groups c parts _ => c.a :: c.b :: parts.map (·.1)
  | .spots all => all.flatMap fun q => [q.1.a, q.1.b, q.2.1] | .outside f z .. => [f, z] | .pinned g f z .. => [g, f, z]
  | .mix B _ O .. => B.ids ++ O.ids | .subsets y A B .. | .diagonals y A B .. => [y, A, B] | .tied O => wts :: O.ids
  | .sets _ all _ => all.flatMap fun s => s.x :: s.V :: s.c :: s.parts.map (·.1) | .isCount c _ parts V _ => c :: V :: parts.map (·.1)
  | .laps z _ _ done todo => z :: (todo.map (·.2) ++ done.flatMap fun s => [s.O.f, s.O.ans, s.W, s.rest])
  | .oneToss a _ b _ => [a, b] | .charge .. => [] | .tossed made => made.map (·.1) | .shaped id _ => [id]
  | .forced id P inner .. => id :: P.ids.filter (· ∉ inner) | .is id g => id :: g.ids | .luck l => l.old ++ l.new | .unit id _ | .unitG id _ | .wired id .. => [id] | .implies src .. => src | .rowSets _ all _ => all.flatMap fun s => s.1.V :: s.1.c :: s.1.parts.map (·.1)
def Fact.names : Fact → List Name | .mix _ _ _ _ _ k => [k] | .rowSets _ all _ => all.map (·.2) | .laps _ _ _ done _ => done.map (·.k) | .corners h => h.names | .sampled h _ steps q => q.1 :: (h.names ++ steps.map (·.1)) | _ => []
def Word.reid (r : ℕ → ℕ) (O : Word) : Word := ⟨r O.f, r O.ans, r O.z, O.rows, O.code⟩
def Debt.reid (r : ℕ → ℕ) : Debt → Debt
  | .close c => .close { c with a := r c.a, b := r c.b } | .near n => .near { n with r := r n.r, y := r n.y, K := r n.K }
  | .member w O lo => .member (r w) (O.reid r) lo | .good O lo cnt => .good (O.reid r) lo cnt
  | .within a s lo hi => .within (r a) s lo hi | .tally a s T => .tally (r a) s T | .format => .format | .shaped a s => .shaped (r a) s
  | .among a s V top => .among (r a) s (r V) top | .counted pre parts V top c => .counted pre (parts.map (Prod.map r id)) (r V) top (r c)
  | .balance pre A B => .balance pre (A.map (Prod.map r id)) (B.map (Prod.map r id)) | .over o => .over (o.reid r) | .late q o => .late (q.map r) (o.reid r)
  | .ranged x => .ranged { x with terms := x.terms.map (Term.reid fun i => 8 * r (i / 8) + i % 8) } | .single t outer => .single t (outer.map r)
  | .rowsAmong a s V top w => .rowsAmong (r a) s (r V) top w | .countedRows pre parts V top c w => .countedRows pre (parts.map (Prod.map r id)) (r V) top (r c) w
  | .third log o => .third log (o.reid r) | .far K n m d => .far (r K) n m d | .follows src g a b => .follows (src.map (Prod.map id r)) g a b
def Props.reid (r : ℕ → ℕ) (P : Props) : Props := ⟨P.claims.map (Claim.reid r), P.debts.map (Debt.reid r)⟩
def Props.add (P Q : Props) : Props := ⟨P.claims ++ Q.claims, P.debts ++ Q.debts⟩
def Props.sub (P Q : Props) : Prop := P.claims ⊆ Q.claims ∧ P.debts ⊆ Q.debts
instance (P Q : Props) : Decidable (P.sub Q) := by unfold Props.sub; infer_instance
def Props.without (P Q : Props) : Props := ⟨P.claims.filter fun c => c ∉ Q.claims ∧ c.terms ≠ [], P.debts.filter (· ∉ Q.debts)⟩
def reidBy (ps : List (ℕ × ℕ)) (i : ℕ) : ℕ := (ps.lookup i).getD i

/-! ## The claims that rules read -/

def same (a b : ℕ) (vs : List Var) : Claim := equal (leaf a vs) [one (leaf b vs)]
def zero (f : Factor) : Claim := ⟨[], [one f]⟩
def sums (x K y : ℕ) (p o : Var) (rows : List Var) : Claim := equal (leaf y (o :: rows)) [⟨1, [p], [leaf x (p :: rows), leaf K [p, o]]⟩]
def folded (a : ℕ) (w : Factor) (b : ℕ) (p j : Var) (rows : List Var) : Claim := equal (leaf a (p :: rows)) [⟨1, [j], [w, leaf b (p :: j :: rows)]⟩]
def picked (C : ℕ) (M : Factor) (a : ℕ) (d p : Var) (rows : List Var) : Claim := equal (leaf C (d :: rows)) [⟨1, [p], [M, leaf a (p :: rows)]⟩]
def agree (M a b off : ℕ) (s i : Var) (rows : List Var) : Claim :=
  ⟨[], [⟨1, [i], [leaf M [s, i], (.leaf a, shift off i :: rows.map var)]⟩, ⟨-1, [i], [leaf M [s, i], (.leaf b, shift off i :: rows.map var)]⟩]⟩
/-- f [i, s] is row s of w at the point x [i]. -/
def evaluated (f x w : ℕ) (i s col : Var) : Claim := equal (leaf f [i, s]) [⟨1, [col], [leaf w [col, s], (.power x, [var col, var i])]⟩]
/-- The variable that counts the columns from skip on. -/
def Var.past (col : Var) (skip : ℕ) : Var := ⟨col.top - skip, col.name⟩
/-- f [i, s] is row s of w at the point x [i], without its first skip columns. -/
def answered (skip f x w : ℕ) (i s col : Var) : Claim := let c := col.past skip
  equal (leaf f [i, s]) [⟨1, [c], [(.leaf w, [shift skip c, var s]), (.power x, [shift skip c, var i])]⟩]
def mixed (a b lo₀ : ℕ) (c : ℤ) (f lo : ℕ) (i s j : Var) (k : Name) : Claim :=
  equal (leaf a [i, s]) [one (.leaf b, [var i, shift lo₀ s]), ⟨c, [j], [(.vec k, [radix [s, j]]), (.leaf f, [var i, shift lo j])]⟩]
/-- a is the single fold of the leaves that pick names. -/
def lapped (a : ℕ) (done : List Lain) (pick : Lain → ℕ) (i s : Var) (j : ℕ) : Claim :=
  equal (leaf a [i, s]) (done.map fun d => let v : Var := ⟨d.lap.cnt - 1, j⟩; ⟨1, [v], [(.vec d.k, [var v]), (.leaf (pick d), [var i, shift d.lap.lo v])]⟩)
def bitTerms (a : ℕ) (vs : List Var) : List Term := [⟨1, [], [leaf a vs, leaf a vs]⟩, ⟨-1, [], [leaf a vs]⟩]
def spelled (a b : ℕ) (vs : List Var) (w : ℕ) : Claim := equal (leaf a vs) ((List.range w).map fun i => one (.leaf b, num i :: vs.map var) (2 ^ i))
/-- A rule of the table on copies of its leaves, whose place d is the place that M picks. -/
def Table.copied (t : Table) (M : Factor) (C : List (ℕ × ℕ)) (d : Var) (rule : List Term) : List Term := rule.map fun u =>
  ⟨u.coef, t.ps ++ u.bound, M :: u.fs.map fun f => if ∃ i ∈ t.T :: t.inner, f.1 = .leaf i then (f.1.reid (reidBy C), var d :: f.2.tail) else f⟩
/-- Each row of M has a single 1. -/
def oneEach (M : ℕ) (d p p' : Var) : Props :=
  ⟨[⟨[], [⟨1, [], [leaf M [d, p], leaf M [d, p']]⟩, ⟨-1, [], [(.tie 0, [var p, var p']), leaf M [d, p]]⟩]⟩, ⟨[], [⟨1, [p], [leaf M [d, p]]⟩, ⟨-1, [], []⟩]⟩], []⟩
/-- Row i + diagonal d mod 128 of B. -/
def turned (B : ℕ) (d i j col : Var) : List Term := (List.range 5).flatMap fun k => [0, 128].map fun w =>
  ⟨1, [j], [(.tie 0, [var d, num k]), (.tie 0, [shift (diagonal k) i, shift w j]), leaf B [j, col]]⟩
def factorSpan (bounds : List (ℕ × List ℕ × Span)) : Factor → Option Span
  | (.leaf id, args) => (bounds.lookup id).bind fun b => if inShape args b.1 then some b.2 else none
  | (.tie _, _) => some (0, 1)
  | _ => none
def Term.span (bounds : List (ℕ × List ℕ × Span)) (t : Term) : Option Span := (t.fs.mapM (factorSpan bounds)).map fun ss =>
  let c : ℤ := t.coef * volume (tops t.roaming); Span.mul (c, c) (ss.foldr Span.mul (1, 1))
def nearAt (r y K : ℕ) (p o : Var) (rows : List Var) (e : ℕ) : Near := ⟨r, y, K, p.top + 1, o.top + 1, tops rows, e⟩
def closeAt (a b : ℕ) (p : Var) (rows : List Var) (e : ℕ) : Debt := .close ⟨a, b, p.top + 1, tops rows, e⟩
/-- The variables of a word: column, position, outside point. -/
def Word.vars (O : Word) (col pos pt : Var) (more : List Var) : Prop :=
  col.top + 1 = O.code.len ∧ pos.top + 1 = O.code.n ∧ 1 ≤ pt.top ∧ (col :: pos :: pt :: more).Nodup ∧ O.code.exact
instance (O : Word) (col pos pt more) : Decidable (O.vars col pos pt more) := by unfold Word.vars; infer_instance
/-- Some columns are left past the skipped ones, and their variable is none of these. -/
abbrev Word.skips (O : Word) (col : Var) (others : List Var) : Prop := O.code.skip ≤ col.top ∧ col.past O.code.skip ∉ others

/-- The leaves of one set's two products: a member with its factors, and the counts' bits with theirs. -/
structure Joined where
  (parts : List (ℕ × ℕ × List Var)) (V c b x D P N : ℕ) (v : Var)
def Joined.listed (s : Joined) : Listed := ⟨s.parts.map fun q => (q.1, tops q.2.2), s.V, s.v.top, s.c, s.x⟩
def Joined.claims (j k : Var) (as : List Var) (s : Joined) : List Claim := let b := leaf s.b (k :: (as ++ [s.v]))
  equal (leaf s.D [j, s.v]) [one (leaf s.x [j]), one (leaf s.V [s.v]) (-1)] ::
  equal (leaf s.P [j, k, s.v]) ((List.range (k.top + 1)).map fun i => ⟨1, [], [(.tie 0, [var k, num i]), (.power s.D, [num (2 ^ i), var j, var s.v])]⟩) ::
  equal (leaf s.N (j :: as ++ [k, s.v])) [⟨1, [], []⟩, ⟨1, [], [b, leaf s.P [j, k, s.v]]⟩, one b (-1)] :: ⟨[], bitTerms s.b (k :: (as ++ [s.v]))⟩ :: spelled s.c s.b (as ++ [s.v]) (k.top + 1) ::
  s.parts.map fun q => equal (leaf q.2.1 (j :: as ++ q.2.2)) [one (leaf s.x [j]), one (leaf q.1 (as ++ q.2.2)) (-1)]
/-- Entries a count where g is 1, and are star elsewhere; F are their factors. -/
structure Guest where
  (a F g b : ℕ) (vs : List Var)
/-- The set s on such entries. V' and c' are the set and its counts with star behind. -/
structure Starred where
  (marks : List Guest) (s : Joined) (V' c' : ℕ) (lo star : ℤ)
def Starred.parts (m : Starred) : Parts := m.marks.map fun q => (q.a, tops q.vs)
def Starred.claims (j k : Var) (as : List Var) (m : Starred) : List Claim := (m.s.claims j k as).take 5 ++ m.marks.flatMap fun q => let g := leaf q.g (as ++ q.vs); let a := leaf q.a (as ++ q.vs)
  [equal (leaf q.F (j :: as ++ q.vs)) [⟨1, [], []⟩, ⟨1, [], [g, leaf m.s.x [j]]⟩, ⟨-1, [], [g, a]⟩, one g (-1)], ⟨[], bitTerms q.g (as ++ q.vs)⟩, equal a [⟨1, [], [g, a]⟩, ⟨m.star, [], []⟩, one g (-m.star)]]
def Starred.longer (as : List Var) (m : Starred) : List Claim := let v := m.s.v
  [same m.V' m.s.V [v], equal (.leaf m.V', [num (v.top + 1)]) [⟨m.star, [], []⟩], same m.c' m.s.c (as ++ [v]),
   equal (.leaf m.c', as.map var ++ [num (v.top + 1)]) (m.marks.flatMap fun q => [⟨1, q.vs, []⟩, ⟨-1, q.vs, [leaf q.g (as ++ q.vs)]⟩])]
def Starred.even (all : List Starred) (j k : Var) (as : List Var) : Debt := .balance (tops (j :: as)) (all.flatMap (·.marks.map fun q => (q.F, tops q.vs))) (all.map fun m => (m.s.N, [k.top, m.s.v.top]))
def Starred.fits (j k : Var) (as : List Var) (m : Starred) : Bool := k.top < 127 ∧ (j :: as ++ [k, m.s.v]).Nodup ∧ ∀ q ∈ m.marks, (j :: as ++ q.vs).Nodup
/-- Point j less an entry, or less its w limbs (variable h) under the coins that follow the point. -/
def gapTerms (x : Name) (w : ℕ) (j h : Var) (a : ℕ) (vs : List Var) : List Term := let at' := (var j).scale (w + 1)
  [one (.vec x, [at']), if w = 0 then one (leaf a vs) (-1) else ⟨-1, [h], [(.vec x, [at'.add (shift 1 h)]), leaf a (vs ++ [h])]⟩]
def Joined.rowClaims (j k h : Var) (as : List Var) (s : Joined) (x : Name) : List Claim := equal (leaf s.D [j, s.v]) (gapTerms x s.x j h s.V [s.v]) ::
  (s.claims j k as).tail.take 4 ++ s.parts.map fun q => equal (leaf q.2.1 (j :: as ++ q.2.2)) (gapTerms x s.x j h q.1 (as ++ q.2.2))
def wide (r : ℕ → ℕ) (i : ℕ) : ℕ := 8 * r (i / 8) + i % 8
/-- An exact sum of the chart on copies of these leaves. -/
def Chart.copied (t : Chart) (own : List ℕ) (r : ℕ → ℕ) (M : Option ℕ) (d : Var) (ts : List Term) : List Term :=
  (Table.copied ⟨8 * t.T, t.ps, [], [], [], {}, own.flatMap fun i => [8 * i, 8 * i + 2]⟩ (M.elim (.tie 0) (.leaf <| 8 * ·), [var d, radix t.ps]) [] d ts).map (Term.reid (wide r))
def Chart.copies (t : Chart) (strict : Bool) (r : ℕ → ℕ) (M : Option ℕ) (d : Var) : Props :=
  ⟨(t.rules strict).plain.map fun ts => ⟨[], (Table.copied ⟨t.T, t.ps, [], [], [], {}, t.inner⟩ (M.elim (.tie 0) .leaf, [var d, radix t.ps]) [] d ts).map (Term.reid r)⟩,
    (t.rules strict).exact.map fun x => .ranged { x with terms := t.copied t.inner r M d x.terms }⟩
/-- The terms can be copied: leaves (numbers over s) are the table's own, read as ok says, or among the n outer ones. -/
def Chart.fit (t : Chart) (own : List ℕ) (s n : ℕ) (d : Var) (ok : ℕ → List Aff → Bool) (ts : List Term) : Bool := names ts = [] ∧ ∀ u ∈ ts, (∀ v ∈ d :: t.ps, v ∉ u.bound) ∧ d ∉ u.vars ∧
  ∀ f ∈ u.fs, ∀ i ∈ f.1.ids, if i / s ∈ t.T :: own then f.1 = .leaf i ∧ ok i f.2 else i / s < n
def Chart.fits (t : Chart) (strict : Bool) (n : ℕ) (d : Var) : Bool := (d :: t.ps).Nodup ∧ (∀ ts ∈ (t.rules strict).plain, t.fit t.inner 1 n d (fun _ _ => true) ts) ∧
  ∀ x ∈ (t.rules strict).exact, t.fit t.inner 8 n d (fun i as => i % 8 = 0 ∨ i % 8 = 2 ∧ i / 8 ∈ t.inner ∧ 3 ≤ as.length) x.terms

/-- The rules of the second field. -/
inductive Cross
  | steps (back : Bool) (o : Over) (beside : List Over) (xs : List Step)
  | merge (back : Bool) (o : Over) (b : Claim) (k : Name)
  | assume (o : Over) (given : Bounds) (now : ℕ)
  | settled (o : Over)
  | sumIs (id : ℕ) (params : List Var) (body : List Term) (now : ℕ)
  | wordBits (b a : ℕ) (i : Var) (vs : List Var)
  | extWords (a : ℕ) (h : Var) (vs : List Var)
  | column (a : ℕ) (h i j : Var)
  | coinIs (k : Name) (v : Var)
  | two
  | invert (id x : ℕ) (ks : List (Name × ℕ)) (now : ℕ)
  | lift (ts : List Term) (given more : Bounds)
  | apart (ts : List Term) (bounds : Bounds) (hs is : List Var)
  | opened (O : Root) (W g col M cell : ℕ) (ks : List Name) (c q i r : Var) (given : Bounds) (now : ℕ)
  | modulus
  | lined (O : Root) (W g col M cell : ℕ) (plan : Halvings) (ks : List Name) (c q i r j : Var) (given : Bounds) (now : ℕ)
  | byPoint (D x : ℕ) (h i : Var)
/-- The rules of exact and late claims; shared takes steps, merge, assume, coinIs and lift. -/
inductive Exact
  | shared (r : Cross)
  | settled (o : Over)
  | byPrime (given : Bounds) (defs : List Let) (all : List Claim) (L : ℕ)
  | down (o : Over)
  | lower (ts : List Term)
  | residueIs (id : ℕ) (params : List Var) (body : List Term) (now : ℕ)
  | digitsAre (id : ℕ) (params : List Var) (body : List Term) (shift width : ℕ) (j : Var) (signed : Bool) (given : Bounds)
  | powers (a : Aff)
  | vanishes
  | nought (back : Bool) (ts : List Term)
  | strictly (id : ℕ) (t : Chart) (outer more : List ℕ) (M : Option ℕ) (d p : Var)
  | loosely (id : ℕ) (t : Chart) (outer more : List ℕ) (d : Var)
  | chartBits (id : ℕ) (t : Chart) (outer : List ℕ) (p : Var)
  | longIs (d : Let)
  | squares (rest : List Term) (fs : List Factor) (vs : List Var) (R : ℕ) (given : Bounds) (defs : List Let)
  | restate (x : Extent) (ts : List Term) (d : Var) (ds : List Var) (ps : List (Var × Aff)) (n : ℕ)
  | alike (a b : ℕ) (as bs : List Aff)
  | limbs (id : ℕ) (as : List Aff) (g : ℕ) (j : Var)
  | halves (a b : ℕ)
  | reached (ts : List Term) (lo hi : ℤ) (given : Bounds) (ranges : List (Let × Span)) (defs : List Let)
  | digitsIn (id : ℕ) (params : List Var) (x : Extent) (point width : ℕ) (j : Var) (signed : Bool)
  | rangedPick (x : Extent) (M : ℕ) (d p : Var)
  | quotientIs (id : ℕ) (body : List Term) (n R : ℕ)
  | carried (id a : ℕ) (j c : Var) (R : ℕ)
  | residueTop (id : ℕ) (params : List Var) (body : List Term)
  | cleared (id : ℕ) (params : List Var) (body : List Term) (as : List Aff) (now : ℕ)
  | byUnder (a b x : ℕ) (params : List Var) (body : List Term) (j : Var) (vs : List Var) (now : ℕ)
  | underIs (b x : ℕ) (params : List Var) (body : List Term) (j : Var) (vs : List Var)
  | inverts (y ok x : ℕ) (fs : List Factor) (now : ℕ)
  | lives (ok x : ℕ) (fs : List Factor) (now : ℕ) (coins : List (ℕ × ℕ))
  | gate (back : Bool) (o : Over) (live : ℕ) (flags : List ℕ)

/-- A shelf with its trees' values and opened leaves, the points v [q, j] and the trees' own points zs [k, i] (leaves of E). -/
structure Unfold where
  (s : Shelf) (values cols : List ℕ) (v zs : ℕ) (k c h q j a i : Var)
/-- The rules in G, modulo l, and on one-hot ghosts. Lists under, bits and m are factors modulo p that the bounds keep within 0..1. -/
inductive Third
  | shared (r : Cross)
  | settled (o : Over)
  | two
  | invert (id x : ℕ) (ks : List (Name × ℕ)) (now : ℕ)
  | sumIs (id : ℕ) (params : List Var) (body : List Term) (now : ℕ)
  | expIs (id : ℕ) (params : List Var) (body : List Term) (now : ℕ)
  | pairBits (a : ℕ) (as : List Aff) (h i : Var)
  | wordBit (b a : ℕ) (shape : List ℕ) (as : List Aff) (i : Aff)
  | alike (a b : ℕ) (as bs : List Aff) (i : Aff)
  | alikePairs (a b : ℕ) (as bs : List Aff) (h : Var)
  | alikeExt (a b : ℕ) (as bs : List Aff) (h : Var)
  | halves (a : ℕ) (as : List Aff)
  | index (a : Aff)
  | down (o : Over)
  | small (ts : List Term) (bounds : Bounds)
  | unlog (under L R : List Factor) (live : List (ℕ × List Var)) (bounds : Bounds)
  | relog (back : Bool) (under : List Factor) (Y : ℕ) (as : List Aff) (bits fs : List Factor) (live : List (ℕ × List Var)) (bounds : Bounds)
  | level (back : Bool) (under : List Factor) (P Q : ℕ) (pre : List Var) (j r : Var) (post : List Var) (bounds : Bounds)
  | pick (back : Bool) (under : List Factor) (L : ℕ) (ls : List Aff) (once : Option (Var × Var)) (m : Factor) (Y : ℕ) (ys : List Aff) (bounds : Bounds)
  | switch (back : Bool) (o : Over) (h i : Var)
  | byRound (C B t F : ℕ) (c x : Var) (lam : List Term)
  | byNet (M P rows : ℕ) (tr b i : Var) (all : List Netted)
  | wires (M R : ℕ) (r j j' b : Var)
  | hotOnce (H a : ℕ) (vs : List Var) (x x' : Var)
  | hotIs (H a : ℕ) (vs : List Var) (x : Var) (N : ℕ) (y : Var)
  | hotSum (H a : ℕ) (vs : List Var) (x : Var)
  | hotAlike (H a : ℕ) (shape : List ℕ) (as : List Aff) (H' a' : ℕ) (shape' : List ℕ) (as' : List Aff) (guard : List Factor) (x : Var)
  | isHot (C : ℕ) (cs : List Aff) (H a : ℕ) (vs : List Var) (x : Var) (N : ℕ) (y : Var)
  | withinHot (a : ℕ) (groups : List (List Var)) (ts : List (ℕ × Term)) (hots : List (ℕ × ℕ × List ℕ × ℕ)) (bounds : Bounds) (lo hi : ℤ)
  | withinCases (a : ℕ) (vs : List Var) (v : Var) (ts : List (ℕ × Term)) (bounds : Bounds) (lo hi : ℤ)
  | caseAt (a : ℕ) (as : List Aff) (v : Var) (ts : List (ℕ × Term)) (c : ℕ)
  | inK (W : ℕ) (O : Root) (c r : Var)
  | unfolded (all : List Unfold) (given : Bounds) (now : ℕ)
  | caseIn (o : Over) (v : Var) (c : ℕ)
  | apart (ts : List Term) (h i : Var)
  | topBit (id : ℕ) (g : Ghost) (as : List Aff)
  | alikeWords (a b : ℕ) (as bs : List Aff) (h : Var)
  | powersAlike (ext : Bool) (a b : ℕ) (as bs : List Aff) (n : Aff)

inductive Rule
  | nothing
  | nearIs (X r y K : ℕ) (p o : Var) (rows : List Var) (e : ℕ)
  | nearExact (X r y K : ℕ) (p o : Var) (rows : List Var) (e : ℕ)
  | witness (u r y K : ℕ) (p o : Var) (rows : List Var) (e : ℕ)
  | closeImage (c : Close) (a b off : ℕ) (p : Var) (rows : List Var) (ts : List (List Aff × Term))
  | unique (a b r y K : ℕ) (p o : Var) (rows : List Var) (e d : ℕ)
  | byGroups (c : Close) (parts : List (ℕ × Var × Var)) (g : ℕ) (rows : List Var)
  | bySpots (all : List (Close × ℕ × Var × Var × List Var))
  | setting (t : Table) (M : Option ℕ) (C : ℕ) (d p : Var) (quotients : List (ℕ × List Var)) (inner : List (ℕ × ℕ) := [])
  | refBits (t : Table) (p : Var)
  | memberBy (w y : ℕ) (O : Word) (col pos pt s : Var)
  | unmix (w f' ans' g W : ℕ) (B : Word) (lo₀ : ℕ) (O : Word) (lo : ℕ) (col pos pt s j : Var) (k : Name)
  | zeroMember (g : ℕ) (B : Word) (lo : ℕ) (col pos pt s : Var)
  | valueMember (g W : ℕ) (O : Word) (lo : ℕ) (col pos pt s : Var)
  | valueExact (h W : ℕ) (O : Word) (col pos pt r : Var)
  | goodJoin (O : Word) (lo c₁ c₂ : ℕ)
  | formatBy (O : Word)
  | bitWithin (a : ℕ) (vs : List Var)
  | withinBy (a : ℕ) (vs : List Var) (ts : List Term) (bounds : List (ℕ × List ℕ × Span)) (lo hi : ℤ)
  | withinPick (C M a : ℕ) (d p : Var) (rows : List Var) (lo hi : ℤ)
  | bySubsets (y Z A B : ℕ) (row col block u u' : Var) (R : ℕ)
  | byDiagonals (y Z A B S : ℕ) (row col d i j : Var) (R : ℕ)
  | tallyBits (a X r : ℕ) (p : Var) (rows : List Var) (e R T : ℕ)
  | tallyWithin (a : ℕ) (shape : List ℕ) (hi T : ℕ)
  | zeroBySum (a : ℕ) (vs : List Var) (T : ℕ)
  | law (L : Law) (ps : List (ℕ × ℕ))
  | hot (M : ℕ) (d p p' : Var) | pickPower (M y a : ℕ) (e : Aff) (q p : Var)
  | horner (all : List (Joined × ℕ)) (T R R₀ : ℕ) (j k : Var) (as : List Var) | turn (a b : ℕ) (js : List Var) (u v : Var)
  | binaryBits (b a : ℕ) (i : Var) (vs : List Var)
  | spell (b a : ℕ) (vs : List Var) (w : ℕ)
  | fits (x K y : ℕ) (p o : Var) (rows : List Var) (lo hi : ℤ) (R B : ℕ)
  | withinBits (a : ℕ) (vs : List Var)
  | bySets (back : Bool) (all : List Joined) (j k : Var) (as : List Var)
  | countedAmong (pre : List ℕ) (parts : Parts) (V top c : ℕ)
  | count (pre : List ℕ) (parts : Parts) (V top c : ℕ)
  | amongFlat (a : ℕ) (groups : List (List Var)) (b : ℕ) (args : List Aff) (shape : List ℕ) (V top : ℕ)
  | amongWithin (a : ℕ) (shape : List ℕ) (V top : ℕ) (lo hi : ℤ)
  | level (T' T : ℕ) (js pre us post : List Var) (n : ℕ)
  | pair (T' : ℕ) (Ts : List ℕ) (js vs : List Var)
  | cut (T T₁ T₂ : ℕ) (js : List Var) (v₁ v₂ : Var) (post : List Var)
  | regroup (pre : List ℕ) (A B X L L' R : Parts)
  | root (a b : ℕ) (js : List Var)
  | withinFlat (a : ℕ) (groups : List (List Var)) (ts : List Term) (bounds : List (ℕ × List ℕ × Span)) (lo hi : ℤ)
  | runs (M : ℕ) (j i j' a : Var)
  | bitsAt (b a : ℕ) (shape : List ℕ) (args : List Aff) (C : ℕ) (cs : List Aff) (i : Var) (M : Option (ℕ × Var × Var))
  | cross (r : Cross)
  | exact (q : Option ℕ) (r : Exact)
  | byRows (back : Bool) (all : List (Joined × Name)) (j k h : Var) (as : List Var)
  | rowsCounted (pre : List ℕ) (parts : Parts) (V top c limbs : ℕ)
  | countRows (pre : List ℕ) (parts : Parts) (V top c limbs : ℕ)
  | rowsFlat (a : ℕ) (groups : List (List Var)) (b : ℕ) (args : List Aff) (shape : List ℕ) (V top : ℕ) (h : Var)
  | settingAt (t : Table) (M C : ℕ) (d p p' : Var) (quotients : List (ℕ × List Var)) (inner : List (ℕ × ℕ))
  | withinAt (C M a : ℕ) (d p p' : Var) (rows : List Var) (lo hi : ℤ)
  | spellAll (b a : ℕ) (vs : List Var)
  | unlap (w y g r : ℕ) (B : Word) (done : List Lain) (todo : List (Lap × ℕ)) (col pos pt s : Var) (j : ℕ)
  | bySieve (c : Sieve) (Z : ℕ) (zs : List Var)
  | byPowers (D x : ℕ) (h : Var) (vs : List Var)
  | byLots (c : Lots) (all : List Lotted) (rows : List Var)
  | lotIs (d : Lot) (M D n m : ℕ) (s j1 j2 k s' j1' a j2' h w t o : Var) (i : Aff)
  | closeAlong (c : Close) (a b : ℕ) (ps : List Var) (x : Aff) (rows : List Var) (ts : List (List Aff × Term))
  | bitsBySum (X r : ℕ) (p : Var) (rows summed : List Var) (e R : ℕ)
  | farBy (K₀ K A n m slots : ℕ) (s i o b l : Var) (d d' : ℕ)
  | fitsSigns (v K y : ℕ) (p o : Var) (rows : List Var) (n B : ℕ)
  | uniqueBy (a b r y K : ℕ) (p o : Var) (rows : List Var) (e : ℕ)
  | halved (h : Halved) (start : ℕ) (steps : Slopes) (u r y : ℕ) (p o o' row a b : Var) (bits : List Var)
  | third (log : Bool) (r : Third)
  | forcedIs (id : ℕ) (P : Props) (out : ℕ) (vs : List Var) (ps os twin : List (ℕ × ℕ)) (L : Law)
  | granted (src : List ℕ) (ghosts : List (ℕ × Ghost)) (L : Law) (ps : List (ℕ × ℕ))
  | byMarked (all : List Starred) (j k : Var) (as : List Var) (w : ℕ) | markedBack (all : List Starred) (j k : Var) (as : List Var) | countWithin (pre : List ℕ) (parts : Parts) (V top c : ℕ)
  | labelled (L E : ℕ) (d p p' b : Var) (xs : List Var) | fewOnes (M m : ℕ) (d d' : Var) (vs : List Var)
  | withinBoth (a : ℕ) (shape : List ℕ) (lo hi lo' hi' : ℤ) | amongRun (a : ℕ) (shape : List ℕ) (V : ℕ) (v : Var) (lo : ℤ)
  | farRows (K K' n : ℕ) (rs : List (ℕ × Var)) (o : Var) (d : ℕ)

/-- Runs of rows of K, one after the other, are runs of rows of K'. -/
def rowRuns (K K' : ℕ) (o : Var) : ℕ → List (ℕ × Var) → List Claim
  | _, [] => []
  | first, r :: rs => equal (.leaf K, [⟨first, [(1, r.2)]⟩, var o]) [one (.leaf K', [⟨r.1, [(1, r.2)]⟩, var o])] :: rowRuns K K' o (first + (r.2.top + 1)) rs

/-- What a program's rules may lean on: the function's tables and laws, and the leaves that are its public data. -/
structure Book where
  tables : List Table
  laws : List Law
  base : List ℕ

def when (c : Prop) [Decidable c] (needs gives : Props) : Option (Props × Props) := if c then some (needs, gives) else none

def Bounds.debts (given : Bounds) : List Debt := given.map fun b => .within b.1 b.2.1 b.2.2.1 b.2.2.2
def sure (c : Claim) (now : ℕ := 0) : Debt := .over ⟨[], now, c⟩
/-- A factor whose product with others is 1 isn't 0. -/
def unitOf : Claim → Option Claim | ⟨[], [⟨1, [], f :: _⟩, ⟨-1, [], []⟩]⟩ => some (zero f) | _ => none
/-- The terms add up to an integer within R, of leaves whose integers are known. -/
def small (ts : List Term) (bounds : Bounds) (R : ℤ) : Bool := (∀ b ∈ bounds, -2 ^ 126 ≤ b.2.2.1 ∧ b.2.2.2 ≤ 2 ^ 126) ∧
  (ts.mapM (Term.span bounds)).any fun ss => -R ≤ (ss.map (·.1)).sum ∧ (ss.map (·.2)).sum ≤ R
variable {φ : Type} [Membership Fact φ] [∀ (s : φ) f, Decidable (f ∈ s)]
def Cross.apply (facts : φ) : Cross → Option (Props × Props)
  | .steps back o beside xs => let cs := beside.map (·.c); (xs.foldlM (Step.apply o.now cs (cs.filterMap unitOf)) o.c).bind fun c =>
      let o' := if c.terms = [] then [] else [Debt.over { o with c }]
      when ((∀ b ∈ beside, b.now ≤ o.now ∧ b.given ⊆ o.given) ∧ (back → ∀ x ∈ xs, !x matches .round _))
      ⟨[], (if back then [.over o] else o') ++ beside.map .over⟩ ⟨[], if back then o' else [.over o]⟩
  | .merge back o b k => (KL.merge o.now k o.c b).map fun c => let both : Props := ⟨[], [.over o, .over { o with c := b }]⟩; let all : Props := ⟨[], [.over { o with c }]⟩
      if back then (both, all) else (all, both)
  | .assume o given now => when (∀ k ∈ names o.c.terms, k.1 < now → k.1 < o.now) ⟨[], .over ⟨given, now, o.c⟩ :: Bounds.debts (given.filter (· ∉ o.given))⟩ ⟨[], [.over o]⟩
  | .settled o => when (.luck (.settle o.now o.c) ∈ facts) ⟨[], [.over { o with now := o.now + 1 }]⟩ ⟨[], [.over o]⟩
  | .sumIs id params body now => when (.is id (.sum params body) ∈ facts ∧ closedIn now params [] body) {} ⟨[], [sure (equal (leaf (8 * id + 2) params) body) now]⟩
  | .wordBits b a i vs => when (.is b (.bits a (tops vs)) ∈ facts ∧ i.top = 63 ∧ i ∉ vs) {}
      ⟨[⟨[], bitTerms b (i :: vs)⟩], [sure (equal (leaf (8 * a + 1) vs) [⟨1, [i], [leaf (8 * b) (i :: vs), (.power 5, [var i])]⟩])]⟩
  | .extWords a h vs => when (h.top = extTop ∧ h ∉ vs) {} ⟨[], [sure (equal (leaf (8 * a + 2) vs) [⟨1, [h], [(.power 6, [var h]), leaf (8 * a + 1) (vs ++ [h])]⟩])]⟩
  | .column a h i j => when (h.top = 1 ∧ i.top = 63 ∧ [h, i, j].Nodup) {}
      ⟨[], [sure (equal (leaf (8 * a + 3) [j]) [⟨1, [h, i], [(.leaf (8 * a), [radix [h, i], var j]), (.power 6, [var h]), (.power 5, [var i])]⟩])]⟩
  | .coinIs k v => some ({}, ⟨[], [sure (equal (.vec k, [var v]) [one (leaf k.2 [v])]) (k.1 + 1)]⟩)
  | .two => some ({}, ⟨[], [sure ⟨[], [⟨2, [], []⟩]⟩]⟩)
  | .invert id x ks now => let fs := ones (ks.map (·.1)); when (∀ k ∈ ks, k.1.1 < now ∧ k.1.2 % 8 = 2 ∧ 0 < k.2 ∧ .unit (k.1.2 / 8) k.2 ∈ facts)
      ⟨[], [sure (equal (leaf x []) [⟨1, [], fs⟩]) now, sure (equal (leaf id []) [one (.power x, [num (2 ^ (64 * (extTop + 1)) - 2)])]) now]⟩ ⟨[], [sure ⟨[], [⟨1, [], leaf id [] :: fs⟩, ⟨-1, [], []⟩]⟩ now]⟩
  | .lift ts given more => when (small ts (given ++ more) (2 ^ 127)) ⟨[⟨[], ts⟩], more.debts⟩ ⟨[], [.over ⟨given, 0, [], ts.map (Term.reid (8 * ·))⟩]⟩
  | .apart ts bounds hs is => when (small ts bounds 1 ∧ volume (tops hs) ≤ extTop + 1 ∧ volume (tops is) ≤ 64 ∧ (hs ++ is).Nodup ∧ ∀ t ∈ ts, ∀ v ∈ hs ++ is, v ∉ t.bound)
      ⟨[], sure ⟨[], ts.map fun t => Term.inside ⟨1, hs ++ is, [(.power 6, [radix hs]), (.power 5, [radix is])]⟩ (t.reid (8 * ·))⟩ :: bounds.debts⟩ ⟨[⟨[], ts⟩], []⟩
  | .opened O W g col M cell ks c q i r given now => let js := ks.map (·.2)
      let folded (f : Factor) : Term := ⟨1, [r], f :: ks.mapIdx fun b k => (.bit k b, [var r])⟩
      when (.is W (.value O) ∈ facts ∧ .luck (.outside O) ∈ facts ∧ (∀ a < O.bits, .luck (.fold O (js.take a) (js.getD a 0)) ∈ facts) ∧
        .luck (.cells O js g M (q.top + 1) cell) ∈ facts ∧ .oneHot M (q.top + 1) (i.top + 1) ∈ facts ∧ ks.length = O.bits ∧ (∀ k ∈ ks, k.1 < now) ∧
        c.top + 1 = O.code.len ∧ i.top + 1 = O.code.n ∧ r.top + 1 = 2 ^ O.bits ∧ [c, q, i, r].Nodup ∧ O.more = 0 ∧ O.code.skip = 0)
      ⟨[picked col (leaf M [q, i]) O.f q i [r]],
        [.over ⟨given, now, [], [folded (leaf (8 * col + 1) [q, r]), ⟨-1, [i, c], [leaf (8 * M) [q, i], leaf g [c], leaf 7 [c, i]]⟩]⟩,
         .over ⟨given, now, [], [folded (leaf (8 * O.ans + 2) [r]), ⟨-1, [c], [leaf g [c], (.leaf (8 * O.z + 4), [var c, num 0])]⟩]⟩]⟩
      ⟨[], [.over ⟨given, now, equal (leaf g [c]) [folded (leaf (8 * W + 2) [c, r])]⟩]⟩
  | .modulus => when (extTop = 1) {} ⟨[], [sure (equal (.power 5, [num 64]) [one (.power 5, [num 4]), one (.power 5, [num 3]), one (.power 5, [num 1]), ⟨1, [], []⟩]),
      sure (equal (.power 6, [num 2]) [one (.power 6, [num 1]), one (.power 5, [num 61])])]⟩
  | .lined O W g col M cell plan ks c q i r j given now => let js := ks.map (·.2); let k := O.code.skip; let a : Var := ⟨c.top - k, c.name⟩; let b : Var := ⟨k - 1, c.name⟩
      let ahead (sign : ℤ) : Term := ⟨sign, [b], [leaf g [b], leaf (8 * O.z + 4) [b, j]]⟩
      let folded (f : Factor) : Term := ⟨1, [r], f :: ks.mapIdx fun b k => (.bit k b, [var r])⟩
      when (.is W (.value O) ∈ facts ∧ .luck (.ready O plan) ∈ facts ∧ (∀ l ∈ O.tosses [] O.code.e js plan, .luck l ∈ facts) ∧
        .luck (.cells { O with code := O.code.at (plan.left O.code.e) } js g M (q.top + 1) cell) ∈ facts ∧ .oneHot M (q.top + 1) (i.top + 1) ∈ facts ∧ ks.length = O.bits ∧ (∀ k ∈ ks, k.1 < now) ∧
        c.top + 1 = O.code.len ∧ i.top + 1 = O.code.n ∧ r.top + 1 = 2 ^ O.bits ∧ [c, q, i, r].Nodup ∧ plan.bits = O.bits ∧ j.top = O.more ∧ j ∉ [c, r] ∧
        k ≤ c.top ∧ a ≠ r ∧ (k ≠ 0 → b ≠ j))
      ⟨[picked col (leaf M [q, i]) O.f q i [r]],
        [.over ⟨given, now, [], [folded (leaf (8 * col + 1) [q, r]), ⟨-1, [i, c], [leaf (8 * M) [q, i], leaf g [c], leaf 7 [c, i]]⟩]⟩,
         .over ⟨given, now, [], [folded (.leaf (8 * O.ans + 2), [radix [j, r]]), ⟨-1, [c], [leaf g [c], leaf (8 * O.z + 4) [c, j]]⟩] ++ if k = 0 then [] else [ahead 1]⟩] ++
        if k = 0 then [] else [.over ⟨given, now, [], [folded (.leaf (8 * O.early + 2), [radix [j, r]]), ahead (-1)]⟩]⟩
      ⟨[], [.over ⟨given, now, equal (.leaf g, [shift k a]) [folded (.leaf (8 * W + 2), [shift k a, var r])]⟩]⟩
  | .byPoint D x h i => when (.luck (.point D x h.top i.top) ∈ facts ∧ h ≠ i)
      ⟨[⟨[], [⟨1, [h, i], [leaf D [h, i], (.power x, [var h, num 0]), (.power x, [var i, num 1])]⟩]⟩], []⟩ ⟨[zero (leaf D [h, i])], []⟩
def Props.late (q : Option ℕ) (P : Props) : Props := ⟨P.claims, P.debts.map fun | .over o => .late q o | d => d⟩
def exactly (c : Claim) (q : Option ℕ := none) : Debt := .late q ⟨[], 0, c⟩
def spelledBy (id : ℕ) (params : List Var) (body : List Term) (shift width : ℕ) (j : Var) : List Term :=
  ⟨1, [j], [leaf (8 * id) (params ++ [j]), (.power 5, [(var j).scale width])]⟩ :: body.map fun t => { t with coef := -2 ^ shift * t.coef }
/-- A late coin, a power of one, or one less it; coins has their leaves with the last index. -/
def isCoin (coins : List (ℕ × ℕ)) : Factor → Bool
  | (.vec (_, k), [⟨i, []⟩]) | (.leaf k, [⟨i, []⟩]) => ∃ c ∈ coins, k = 8 * c.1 ∧ i ≤ c.2 | (.pow k _, _) | (.bit k _, _) => ∃ c ∈ coins, k.2 = 8 * c.1 | _ => false
def ofCoins (coins : List (ℕ × ℕ)) : List Term → Bool | [⟨c, [], fs⟩] => (c = 1 ∨ c = -1) ∧ fs.all (isCoin coins) | _ => false
/-- A drawn prime's range; it is odd. -/
def primeDebts (q : ℕ) : List Debt := [.within q [0] (2 ^ 125) (15 * 2 ^ 122), exactly (equal (.leaf (8 * q), [num 0]) [one (.leaf (8 * q + 1), [num 0])])]
/-- On bits b this takes just the values under q. -/
def underForm (a b q : ℕ) (vs : List Var) : Claim := let bit (i : ℕ) : Factor := (.leaf b, num i :: vs.map var)
  equal (leaf a vs) (((List.range 125).map fun i => one (bit i) (2 ^ i)) ++ [⟨1, [], [(.leaf q, [num 0]), bit 125]⟩, one (bit 125) (-2 ^ 125)])
def lit (flag : ℕ) : ℕ × List ℕ × Span := (flag, [], 1, 1)
/-- x is a product of past coins, so that modulo a prime its division succeeds. -/
def livesBy (facts : φ) (q ok x : ℕ) (fs : List Factor) (now : ℕ) (coins : List (ℕ × ℕ)) : Option (Props × Props) :=
  when (.is ok (.inverse q x true) ∈ facts ∧ ofCoins coins [⟨1, [], fs⟩])
  ⟨[], .late q ⟨[], now, equal (leaf (8 * x) []) [⟨1, [], fs⟩]⟩ :: coins.map fun c => .within c.1 [c.2] 2 (2 ^ 125 + 1)⟩ ⟨[], [.within ok [] 1 1]⟩
def Exact.apply (facts : φ) (q : Option ℕ) : Exact → Option (Props × Props)
  | .shared r => if r matches .steps .. | .merge .. | .assume .. | .coinIs .. | .lift .. then (r.apply ([] : List Fact)).map (Prod.map (.late q) (.late q)) else none
  | .settled o => when (∃ x ∈ q, .luck (.prime x [] [] [] 0) ∈ facts ∧ .luck (.late x o.now o.c) ∈ facts) ⟨[], [.late q { o with now := o.now + 1 }]⟩ ⟨[], [.late q o]⟩
  | .byPrime given defs all L => when (∃ x ∈ q, .luck (.prime x given defs all L) ∈ facts) ⟨[], all.map (exactly · q) ++ (defs.map (exactly ·.claim) ++ given.debts)⟩ ⟨[], all.map (exactly ·)⟩
  | .down o => when (o.c.pending = [] ∧ names o.c.terms = []) ⟨[], [.late none o]⟩ ⟨[], [.late q o]⟩
  | .lower ts => when (names ts = []) ⟨[], [.late none ⟨[], 0, [], ts.map (Term.reid (8 * ·))⟩]⟩ ⟨[⟨[], ts⟩], []⟩
  | .residueIs id params body now => when ((∃ x ∈ q, .is id (.residue x params body) ∈ facts) ∧ closedIn now params [] body) {}
      ⟨[], [.late q ⟨[], now, equal (leaf (8 * id) params) body⟩, .within id (tops params) 0 (2 ^ 126 - 1)]⟩
  | .digitsAre id params body shift width j signed given => let base := digitBase width (j.top + 1) signed; let off := digitOff width signed
      when (.is id (.digits params body shift width (j.top + 1) signed) ∈ facts ∧ width ≤ 126 ∧ j ∉ params ∧ closedIn 0 params [] body ∧
        spanned given [] shift body (-base) (2 ^ (width * (j.top + 1)) - base)) {}
      ⟨[], [.late q ⟨given, 0, [], spelledBy id params body shift width j⟩,
        .within id (tops (params ++ [j])) (-off) (2 ^ width - 1 - off)]⟩
  | .powers a => some ({}, ⟨[], [equal (.power 5, [num a.c]) [⟨2 ^ a.c, [], []⟩], ⟨[], [⟨1, [], [(.power 5, [a]), (.power 6, [a])]⟩, ⟨-1, [], []⟩]⟩,
      ⟨[], [⟨1, [], [(.power 6, [a]), (.power 5, [a])]⟩, ⟨-1, [], []⟩]⟩].map (.late q ⟨[], 0, ·⟩)⟩)
  | .vanishes => q.map fun x => ({}, ⟨[], [.late q ⟨[], 0, zero (.leaf (8 * x + 1), [num 0])⟩]⟩)
  | .nought back ts => let a : Props := ⟨[], [.late none ⟨[], 0, [], ts⟩]⟩; let b : Props := ⟨[], [.ranged ⟨ts, 0, 0, true⟩]⟩
      when (names ts = []) (if back then b else a) (if back then a else b)
  | .strictly id t outer more M d p => let r := (outer ++ more).getD (fallback := 0)
      when (.is id (.chart t outer) ∈ facts ∧ t.fits true outer.length d ∧ (M = none → d.top ≤ p.top) ∧ (∀ x ∈ M, .oneHot (r x) (d.top + 1) (p.top + 1) ∈ facts) ∧ (d :: p :: t.rows).Nodup ∧
        p.top + 1 = volume (tops t.ps)) ((t.copies true r M d).add ⟨[], [.single t outer]⟩) ⟨[picked (r t.T) (M.elim (.tie 0) (.leaf <| r ·), [var d, var p]) id d p t.rows], []⟩
  | .loosely id t outer more d => let r := (outer ++ more).getD (fallback := 0)
      when (.is id (.chart t outer) ∈ facts ∧ t.fits false outer.length d ∧ d.top < volume (tops t.ps) ∧ ∀ o ∈ t.outs, t.fit [] 8 outer.length d (fun i as => i % 8 = 0 ∧ inShape as.tail (tops t.rows)) o)
      ((t.copies false r none d).add ⟨[], [.single t outer]⟩) ⟨[], t.outs.map fun o => exactly ⟨[], t.copied [] (update r t.T id) none d o ++ (t.copied [] r none d o).map Term.neg⟩⟩
  | .chartBits id t outer p => let f : Factor := (.leaf t.T, radix t.ps :: t.rows.map var)
      when (.is id (.chart t outer) ∈ facts ∧ [⟨1, [], [f, f]⟩, ⟨-1, [], [f]⟩] ∈ t.own.plain ∧ (t.ps ++ t.rows).Nodup ∧ p.top + 1 = volume (tops t.ps)) {} ⟨[⟨[], bitTerms id (p :: t.rows)⟩], []⟩
  | .longIs d => let base := digitBase 64 d.n true
      when (.is d.id (.digits d.params d.body d.g 64 d.n true) ∈ facts ∧ closedIn 0 d.params [] d.body ∧ spanned [] [] d.g d.body (-base) (2 ^ (64 * d.n) - base)) {} ⟨[], [exactly d.claim q]⟩
  | .squares rest fs vs R given defs => let g := (rest.map Term.halves).foldr max 0
      when (names [⟨1, [], fs⟩] = [] ∧ (spanOf given (sizesOf given defs) g rest).any fun s => -(R ^ 2 * 2 ^ g : ℤ) ≤ s.1)
      ⟨[], exactly ⟨[], ⟨1, vs, fs ++ fs⟩ :: rest⟩ :: (defs.map (exactly ·.claim) ++ given.debts)⟩ ⟨[], [.ranged ⟨[⟨1, [], fs⟩], -R, R, true⟩]⟩
  | .restate x ts d ds ps n => let both := ts ++ (x.terms.map (Term.inst ps n)).map Term.neg
      when (names both = [] ∧ (d :: ds).Nodup ∧ d.top < volume (tops ds) ∧ (∀ t ∈ ts, ∀ v ∈ ds, v ∉ t.vars) ∧ (∀ t ∈ both, ∀ v ∈ d :: ds, v ∉ t.bound) ∧ (∀ a ∈ ps, a.2.most ≤ a.1.top) ∧
        ∀ t ∈ x.terms, ∀ u ∈ t.free, ∀ v ∈ (subBy ps u).vars, v.name < n)
      ⟨[], [.ranged x, exactly ⟨[], both.map (Term.times (.tie 0, [var d, radix ds]) 1)⟩]⟩ ⟨[], [.ranged { x with terms := ts }]⟩
  | .alike a b as bs => some (⟨[equal (.leaf a, as) [one (.leaf b, bs)]], []⟩, ⟨[], [exactly (equal (.leaf (8 * a), as) [one (.leaf (8 * b), bs)]) q]⟩)
  | .halves a b => some ({}, ⟨[], [exactly ⟨[], [⟨1, [], if a = 0 then [] else [(.power 6, [num a])]⟩, one (.power 6, [num (a + b)]) (-2 ^ b)]⟩ q]⟩)
  | .reached ts lo hi given ranges defs => let g := (ts.map Term.halves).foldr max 0
      when ((∀ r ∈ ranges, r.1.params.Nodup) ∧ spanned given (sizesOf given defs (ranges.map fun r => (r.1.id, tops r.1.params ++ [r.1.n], r.2.1 * 2 ^ r.1.g, r.2.2 * 2 ^ r.1.g))) g ts (lo * 2 ^ g) (hi * 2 ^ g + 1))
      ⟨[], ranges.map (fun r => .ranged ⟨r.1.claim.terms.take 1, r.2.1, r.2.2, true⟩) ++ (defs.map (exactly ·.claim) ++ given.debts)⟩ ⟨[], [.ranged ⟨ts, lo, hi, true⟩]⟩
  | .digitsIn id params x point width j signed => let base := digitBase width (j.top + 1) signed
      when (.is id (.digits params x.terms point width (j.top + 1) signed) ∈ facts ∧ width ≤ 126 ∧ j ∉ params ∧ closedIn 0 params [] x.terms ∧ (spanOf [] [] point x.terms).isSome ∧
        -base ≤ x.lo * 2 ^ point ∧ x.hi * 2 ^ point < 2 ^ (width * (j.top + 1)) - base) ⟨[], [.ranged x]⟩
      ⟨[], [exactly ⟨[], spelledBy id params x.terms point width j⟩ q, .within id (tops (params ++ [j])) (-digitOff width signed) (2 ^ width - 1 - digitOff width signed)]⟩
  | .rangedPick x M d p => when (.oneHot M (d.top + 1) (p.top + 1) ∈ facts ∧ d ≠ p ∧ ∀ t ∈ x.terms, ∀ v ∈ [d, p], v ∉ t.bound)
      ⟨[], [.ranged x]⟩ ⟨[], [.ranged { x with terms := x.terms.map (Term.inside ⟨1, [p], [leaf (8 * M) [d, p]]⟩) }]⟩
  | .quotientIs id body n R => q.bind fun x => when (.is id (.quotient x body n) ∈ facts ∧ closedIn 0 [] [] body ∧ (spanOf [] [] 0 body).isSome ∧ R ≤ digitBase 64 n true ∧ R < 2 ^ (64 * n) - digitBase 64 n true)
      ⟨[], [exactly ⟨[], body⟩ q, .ranged ⟨body, -R, R, true⟩]⟩ ⟨[], [exactly ⟨[], ⟨-1, [], [(.leaf (8 * x + 1), [num 0]), longAt id [] n 0]⟩ :: body⟩, .ranged ⟨[one (longAt id [] n 0)], -R, R, true⟩]⟩
  | .carried id a j c R => when (.is id (.carries a c.top) ∈ facts ∧ j.top = c.top + 1 ∧ R ≤ 2 ^ 126) ⟨[], [.within a [j.top] (-R) R, exactly ⟨[], [⟨1, [j], [leaf (8 * a) [j], (.power 5, [(var j).scale 8])]⟩]⟩]⟩
      ⟨[⟨[], [one (leaf a [j]), ⟨1, [c], [(.tie 0, [var j, shift 1 c]), leaf id [c]]⟩, ⟨-256, [c], [(.tie 0, [var j, var c]), leaf id [c]]⟩]⟩], [.within id [c.top] (-(R / 255 : ℕ)) (R / 255 : ℕ)]⟩
  | .limbs id as g j => when (∀ a ∈ as, j ∉ a.vars) {} ⟨[], [exactly (equal (longAt id as (j.top + 1) g) [⟨1, [j], [(.leaf (8 * id), as ++ [var j]), (.power 5, [(var j).scale 64]), (.power 6, [num g])]⟩]) q]⟩
  | .residueTop id params body => q.bind fun n => when (.is id (.residue n params body) ∈ facts) ⟨[], primeDebts n⟩ ⟨[], [.within id (tops params) 0 (15 * 2 ^ 122)]⟩
  | .cleared id params body as now => when (∃ n ∈ q, .is id (.residue n params body) ∈ facts) ⟨[], [.late q ⟨[], now, zero (.leaf (8 * id), as)⟩]⟩ ⟨[zero (.leaf id, as)], []⟩
  | .byUnder a b x params body j vs now => q.bind fun n => when (.is x (.residue n params body) ∈ facts ∧ j.top = 125 ∧ j ∉ vs)
      ⟨[⟨[], bitTerms b (j :: vs)⟩, underForm a b n vs], .late q ⟨[], now, same (8 * a) (8 * x) vs⟩ :: primeDebts n⟩ ⟨[same a x vs], []⟩
  | .underIs b x params body j vs => q.bind fun n => when (.is x (.residue n params body) ∈ facts ∧ .is b (.below n x (tops vs)) ∈ facts)
      ⟨[], primeDebts n⟩ ⟨[⟨[], bitTerms b (j :: vs)⟩, underForm x b n vs], []⟩
  | .inverts y ok x fs now => when (∃ n ∈ q, .is y (.inverse n x false) ∈ facts ∧ .is ok (.inverse n x true) ∈ facts) ⟨[], [.late q ⟨[], now, equal (leaf (8 * x) []) [⟨1, [], fs⟩]⟩]⟩
      ⟨[], [.late q ⟨[lit ok], now, [], [⟨1, [], leaf (8 * y) [] :: fs⟩, ⟨-1, [], []⟩]⟩, .within ok [] 0 1]⟩
  | .lives ok x fs now coins => q.bind fun n => if .luck (.prime n [] [] [] 0) ∈ facts then livesBy facts n ok x fs now coins else none
  | .gate back o live flags => let a := Debt.late q { o with given := flags.map lit ++ o.given }; let b := Debt.late q { o with c := ⟨o.c.pending, o.c.terms.map (Term.times (leaf (8 * live) []) 1)⟩ }
      some (⟨[equal (leaf live []) [⟨1, [], flags.map (leaf · [])⟩]], if back then a :: flags.map (.within · [] 0 1) else [b]⟩, ⟨[], [if back then b else a]⟩)

def Props.third (log : Bool) (P : Props) : Props := ⟨P.claims, P.debts.map fun | .over o => .third log o | d => d⟩
namespace Chain
def inG (c : Claim) (now : ℕ := 0) : Debt := .third false ⟨[], now, c⟩
def inL (c : Claim) (now : ℕ := 0) : Debt := .third true ⟨[], now, c⟩
def eight (fs : List Factor) : List Factor := fs.map fun f => (f.1.reid (8 * ·), f.2)
def allBits (bounds : Bounds) (fs : List Factor) : Bool := ∀ f ∈ fs, (factorSpan bounds f).any fun s => 0 ≤ s.1 ∧ s.2 ≤ 1
/-- Where the bits under are 1, Y isn't 0: Y ^ l = 1. -/
def alive (under : List Factor) (Y : ℕ) (as : List Aff) : Debt := inG ⟨[], [⟨1, [], eight under ++ [(.power (8 * Y + 2), num ell :: as)]⟩, ⟨-1, [], eight under⟩]⟩
/-- The logarithm of an element, of T, or of a power of these. -/
def logOf : Factor → Option (List Factor)
  | (.leaf i, as) => if i % 8 = 2 then some [(.leaf (i + 1), as)] else if i % 8 = 5 then some [] else none
  | (.power i, a :: as) => if i % 8 = 2 then some [(.leaf 7, [a]), (.leaf (i + 1), as)] else if i % 8 = 5 then some [(.leaf 7, [a])] else none
  | _ => none
def logs (under : List Factor) (c : ℤ) (fs : List Factor) : Option (List Term) := fs.mapM fun f => (logOf f).map fun l => ⟨c, [], eight under ++ l⟩
def lives (live : List (ℕ × List Var)) (fs : List Factor) : Bool := ∀ f ∈ fs, ∀ i ∈ f.1.ids, i % 8 = 5 ∨
  (live.lookup (i / 8)).any fun vs => vs.Nodup ∧ inShape (if f.1 = .leaf i then f.2 else f.2.tail) (tops vs)
def aliveAll (live : List (ℕ × List Var)) : List Debt := live.map fun q => alive [] q.1 (q.2.map var)
def parities (fs : List Factor) : Bool := fs.all fun f => match f.1 with | .leaf j => j % 8 = 0 | .tie _ => true | _ => false
def cases (v : Var) (ts : List (ℕ × Term)) : List Term := ts.map fun q => q.2.times (.tie 0, [var v, num q.1]) 1
/-- N [x] is x. -/
def counting (N : ℕ) (y : Var) : List Claim := [zero (.leaf N, [num 0]), ⟨[], [one (.leaf N, [shift 1 y]), one (leaf N [y]) (-1), ⟨-1, [], []⟩]⟩]
end Chain
section
open Chain
/-- Bit i of word h of a term of E: parities times an element, y ^ a times a word, or y ^ a x ^ b. -/
def Term.switched (h i : Var) (t : Term) : Option Term := match t.fs with
  | (.leaf j, as) :: fs => if j % 8 = 2 ∧ parities fs then some ⟨t.coef, t.bound, (.leaf (j + 1), var i :: (as ++ [var h])) :: fs⟩ else none
  | (.power 6, [a]) :: (.leaf j, as) :: fs => if j % 8 = 1 ∧ a.most ≤ extTop ∧ parities fs then some ⟨t.coef, t.bound, (.tie 0, [var h, a]) :: (.leaf (j + 2), var i :: as) :: fs⟩ else none
  | (.power 6, [a]) :: (.power 5, [b]) :: fs => if a.most ≤ extTop ∧ b.most ≤ 63 ∧ parities fs then some ⟨t.coef, t.bound, (.tie 0, [var h, a]) :: (.tie 0, [var i, b]) :: fs⟩ else none
  | _ => none
def Netted.props (x : Netted) (c : Claim) : Props := x.1.elim ⟨[c], []⟩ fun log => ⟨[], [.third log ⟨[], 0, c⟩]⟩
/-- The first factor is a one-hot ghost whose last index runs over the last k bound variables. -/
def Term.spanHot (bounds : Bounds) (hots : List ℕ) (k : ℕ) (t : Term) : Option Span := if k = 0 then t.span bounds else match t.fs with
  | (.leaf H, as) :: fs => let xs := t.bound.drop (t.bound.length - k); let x := as.getLastD (num 0); let c : ℤ := t.coef * volume (tops (t.bound.take (t.bound.length - k)))
      if H ∈ hots ∧ as ≠ [] ∧ xs.Nodup ∧ (∀ a ∈ as.dropLast, ∀ v ∈ xs, v ∉ a.vars) ∧ x.same (Aff.add ⟨x.c, x.ms.filter (·.2 ∉ xs)⟩ (radix xs))
      then (fs.mapM (factorSpan bounds)).map fun ss => Span.mul (c, c) (Span.mul (0, 1) (ss.foldr Span.mul (1, 1))) else none
  | _ => none
/-- The term at v = c; one that begins with a tie of v to a number loses the tie, or drops out. -/
def Term.atCase (v : Var) (c : ℕ) (t : Term) : Option Term := let put (fs : List Factor) : Option Term := some ⟨t.coef, t.bound, subAll (update var v (num c)) fs⟩
  match t.fs with
  | (.tie 0, [a, ⟨c', []⟩]) :: fs => if a = var v then if c' = c then put fs else none else put t.fs
  | fs => put fs
def Unfold.each (u : Unfold) (l : List ℕ) (f : ℕ → Factor) : List Term := l.mapIdx fun n x => ⟨1, [], [(.tie 0, [var u.k, num n]), f x]⟩
def Unfold.at (u : Unfold) (v : ℕ) (args : List Var) : Term := ⟨-1, [u.c, u.h], [leaf (8 * u.s.g + 1) [u.k, u.c, u.h], (.power v, radix [u.c, u.h] :: args.map var)]⟩
/-- The pairs of coefficients that the answers read, counted from the first of them. -/
def Unfold.b (u : Unfold) : Var := ⟨u.c.top - u.s.code.skip / 2, u.c.name⟩
def Unfold.from (u : Unfold) : Aff := shift (u.s.code.skip / 2) u.b
def Unfold.past (u : Unfold) : Term := ⟨-1, [u.b, u.h], [(.leaf (8 * u.s.g + 1), [var u.k, u.from, var u.h]), (.power u.zs, [⟨u.s.code.skip, (radix [u.b, u.h]).ms⟩, var u.k, var u.i])]⟩
def Unfold.needs (given : Bounds) (now : ℕ) (u : Unfold) : Props := ⟨u.cols.zipWith (fun col x => picked col (leaf u.s.M [u.q, u.a]) x.1 u.q u.a [u.j]) u.s.trees,
  [sure (equal (leaf u.v [u.q, u.j]) [⟨1, [u.a], [leaf (8 * u.s.M) [u.q, u.a], (.power 5, [var u.j]), (.leaf 7, [num 1, shift (2 ^ 31) u.a])]⟩]),
   sure (equal (leaf u.zs [u.k, u.i]) (u.each (u.s.trees.map (·.2.2)) fun x => leaf (8 * x + 2) [u.i])),
   .over ⟨given, now, [], u.at u.v [u.q, u.j] :: u.each u.cols fun x => leaf (8 * x + 1) [u.q, u.j]⟩,
   .over ⟨given, now, [], u.past :: u.each (u.s.trees.map (·.2.1)) fun x => leaf (8 * x + 2) [u.i]⟩]⟩
def Third.apply (facts : φ) (log : Bool) : Third → Option (Props × Props)
  | .shared r => if r matches .steps .. | .merge .. | .assume .. | .coinIs .. | .lift .. then (r.apply ([] : List Fact)).map (Prod.map (.third log) (.third log)) else none
  | .settled o => when (.luck (.third log o.now o.c) ∈ facts) ⟨[], [.third log { o with now := o.now + 1 }]⟩ ⟨[], [.third log o]⟩
  | .two => some ({}, ⟨[], [inG ⟨[], [⟨2, [], []⟩]⟩]⟩)
  | .invert id x ks now => let fs := ones (ks.map (·.1)); when (∀ k ∈ ks, k.1.1 < now ∧ k.1.2 % 8 = 2 ∧ 0 < k.2 ∧ .unitG (k.1.2 / 8) k.2 ∈ facts)
      ⟨[], [inG (equal (leaf x []) [⟨1, [], fs⟩]) now, inG (equal (leaf id []) [one (.power x, [num (2 ^ 127 - 2)])]) now]⟩ ⟨[], [inG ⟨[], [⟨1, [], leaf id [] :: fs⟩, ⟨-1, [], []⟩]⟩ now]⟩
  | .sumIs id params body now => when (.is id (.sumG params body) ∈ facts ∧ closedIn now params [] body) {} ⟨[], [inG (equal (leaf (8 * id + 2) params) body) now]⟩
  | .expIs id params body now => when (.is id (.exp params body) ∈ facts ∧ closedIn now params [] body) {} ⟨[], [inL (equal (leaf (8 * id + 3) params) body) now, alive [] id (params.map var)]⟩
  | .pairBits a as h i => let bit (i h : Aff) : Factor := (.leaf (8 * a + 3), i :: (as ++ [h]))
      when (h.top = 1 ∧ i.top = 63 ∧ h ≠ i ∧ ∀ x ∈ as, h ∉ x.vars ∧ i ∉ x.vars) {}
      ⟨[], [inG (equal (.leaf (8 * a + 2), as) [⟨1, [h, i], [(.power 5, [radix [h, i]]), bit (var i) (var h)]⟩, ⟨-1, [], [(.power 5, [num 127]), bit (num 63) (num 1)]⟩])]⟩
  | .wordBit b a shape as i => when (.is b (.bits a shape) ∈ facts ∧ inShape as shape ∧ i.most ≤ 63) {} ⟨[], [inG (equal (.leaf (8 * a + 3), i :: as) [one (.leaf (8 * b), i :: as)])]⟩
  | .alike a b as bs i => some (⟨[equal (.leaf a, as) [one (.leaf b, bs)]], []⟩,
      ⟨[], .third log ⟨[], 0, equal (.leaf (8 * a), as) [one (.leaf (8 * b), bs)]⟩ :: if log then [sure (equal (.leaf (8 * a + 1), as) [one (.leaf (8 * b + 1), bs)])] else [inG (equal (.leaf (8 * a + 3), i :: as) [one (.leaf (8 * b + 3), i :: bs)])]⟩)
  | .alikePairs a b as bs h => when (h.top = 1 ∧ ∀ x ∈ as ++ bs, h ∉ x.vars) ⟨[equal (.leaf a, as ++ [var h]) [one (.leaf b, bs ++ [var h])]], []⟩
      ⟨[], (if log then [1, 3] else [2]).map fun v => .third log ⟨[], 0, equal (.leaf (8 * a + v), as) [one (.leaf (8 * b + v), bs)]⟩⟩
  | .alikeExt a b as bs h => when (h.top = extTop ∧ ∀ x ∈ as ++ bs, h ∉ x.vars) ⟨[equal (.leaf a, as ++ [var h]) [one (.leaf b, bs ++ [var h])]], []⟩
      ⟨[], [sure (equal (.leaf (8 * a + 2), as) [one (.leaf (8 * b + 2), bs)])]⟩
  | .halves a as => some ({}, ⟨[], [inL (equal (.leaf (8 * a + 1), as) [one (.leaf (8 * a), as ++ [num 0]), one (.leaf (8 * a), as ++ [num 1]) (2 ^ 64)])]⟩)
  | .index a => some ({}, ⟨[], [inL (equal (.leaf 7, [a]) (⟨a.c, [], []⟩ :: a.ms.map fun m => one (leaf 7 [m.2]) m.1)), inL (equal (.power 5, [num a.c]) [⟨2 ^ a.c, [], []⟩])]⟩)
  | .down o => when (o.c.pending = [] ∧ names o.c.terms = [] ∧ ∀ i ∈ ids o.c.terms, i % 8 = 0 ∨ i % 8 = 5) ⟨[], [.late none o]⟩ ⟨[], [.third true o]⟩
  | .small ts bounds => when (KL.small ts bounds (if log then 2 ^ 127 - 2 else 1)) ⟨[], .third log ⟨[], 0, [], ts.map (Term.reid (8 * ·))⟩ :: bounds.debts⟩ ⟨[⟨[], ts⟩], []⟩
  | .unlog under L R live bounds => (logs under 1 L).bind fun a => (logs under (-1) R).bind fun b => when (allBits bounds under ∧ lives live (L ++ R))
      ⟨[], inL ⟨[], a ++ b⟩ :: (aliveAll live ++ bounds.debts)⟩ ⟨[], [inG ⟨[], [⟨1, [], eight under ++ L⟩, ⟨-1, [], eight under ++ R⟩]⟩]⟩
  | .relog back under Y as bits fs live bounds => (logs under (-1) fs).bind fun b =>
      let ok : Claim := ⟨[], [⟨1, [], under ++ bits⟩, ⟨-1, [], under⟩]⟩; let y := alive under Y as
      when (allBits bounds (under ++ bits) ∧ (back → lives live fs))
      ⟨if back then [ok] else [], inG (equal (.leaf (8 * Y + 2), as) [⟨1, [], eight bits ++ fs⟩]) :: ((if back then aliveAll live else [y]) ++ bounds.debts)⟩
      ⟨if back then [] else [ok], inL ⟨[], ⟨1, [], eight under ++ [(.leaf (8 * Y + 3), as)]⟩ :: b⟩ :: if back then [y] else []⟩
  | .level back under P Q pre j r post bounds => let at' (x : Aff) := pre.map var ++ x :: post.map var
      let high := alive under P (at' (var j)); let low := alive under Q (at' (var r))
      when (allBits bounds under ∧ r.top + 1 = 2 * (j.top + 1) ∧ ∀ v ∈ [j, r], v ∉ pre ++ post ++ varsOf under)
      ⟨[], inG (equal (.leaf (8 * P + 2), at' (var j)) [⟨1, [], [(.leaf (8 * Q + 2), at' ⟨0, [(2, j)]⟩), (.leaf (8 * Q + 2), at' ⟨1, [(2, j)]⟩)]⟩]) :: (if back then low else high) :: bounds.debts⟩
      ⟨[], [if back then high else low, inL ⟨[], [⟨1, [j], eight under ++ [(.leaf (8 * P + 3), at' (var j))]⟩, ⟨-1, [r], eight under ++ [(.leaf (8 * Q + 3), at' (var r))]⟩]⟩]⟩
  | .pick back under L ls once m Y ys bounds => let js := once.toList.map (·.1); let high := alive under L ls; let low := alive (under ++ [m]) Y ys
      when (allBits bounds (m :: under) ∧ ∀ q ∈ once, q.2.top = q.1.top ∧ q.2 ∉ q.1 :: varsOf [m] ∧ q.1 ∉ varsOf ((.tie 0, ls) :: under))
      ⟨once.toList.map fun q => ⟨[], [⟨1, [], m :: subAll (update var q.1 (var q.2)) [m]⟩, ⟨-1, [], [(.tie 0, [var q.1, var q.2]), m]⟩]⟩,
        inG (equal (.leaf (8 * L + 2), ls) [⟨1, [], []⟩, ⟨1, js, eight [m] ++ [(.leaf (8 * Y + 2), ys)]⟩, ⟨-1, js, eight [m]⟩]) :: (if back then low else high) :: bounds.debts⟩
      ⟨[], [if back then high else low, inL (equal (.leaf (8 * L + 3), ls) [⟨1, js, eight [m] ++ [(.leaf (8 * Y + 3), ys)]⟩])]⟩
  | .switch back o h i => (o.c.terms.mapM (Term.switched h i)).bind fun ts => let a : Props := ⟨[], [.over o]⟩; let b : Props := ⟨[], [.third false { o with c := ⟨[], ts⟩ }]⟩
      when (o.c.pending = [] ∧ h.top ≤ extTop ∧ i.top ≤ 63 ∧ (back → h.top = extTop ∧ i.top = 63) ∧ h ≠ i ∧ ∀ t ∈ o.c.terms, ∀ v ∈ [h, i], v ∉ t.bound ∧ v ∉ t.vars) (if back then b else a) (if back then a else b)
  | .byRound C B t F c x lam => let at' (n : ℕ) (a : Aff) : Term := ⟨1, [], [(.leaf (8 * t + 1), [num n]), (.leaf 7, [a])]⟩
      when (.luck (.round C B t c x lam) ∈ facts ∧ .is F (.exp [c, x] (at' 0 (shift 1 x) :: at' 1 (var c) :: lam)) ∈ facts ∧ names lam = [] ∧ c ≠ x)
      ⟨[], [inG ⟨[], [one (leaf (8 * C + 2) []), ⟨1, [c, x], [leaf (8 * B + 2) [c, x], leaf (8 * F + 2) [c, x]]⟩]⟩]⟩ ⟨[], [inG (zero (leaf (8 * C + 2) [])), inG (zero (leaf (8 * B + 2) [c, x]))]⟩
  | .byNet M P rows tr b i all => when (.luck (.net M P rows tr b i all) ∈ facts ∧ ∀ x ∈ all, names x.2.2 = [])
      (all.foldr (fun x => (x.props (x.sums M P (rows * b.top) tr b i)).add) {}) (all.foldr (fun x => (x.props ⟨[], x.2.2⟩).add) {})
  | .wires M R r j j' b => let at' (j : Var) : Factor := (.leaf M, [radix [r, j], var b])
      when (.wired M R (j.top + 2) ∈ facts ∧ r.top < R ∧ j'.top = j.top) {} ⟨[⟨[], [⟨1, [], [at' j, at' j']⟩, ⟨-1, [], [(.tie 0, [var j, var j']), at' j]⟩]⟩], []⟩
  | .hotOnce H a vs x x' => when (.is H (.hot a (tops vs) x.top) ∈ facts ∧ x.top < 2 ^ 126 ∧ x'.top = x.top) {}
      ⟨[⟨[], [⟨1, [], [leaf H (vs ++ [x]), leaf H (vs ++ [x'])]⟩, ⟨-1, [], [(.tie 0, [var x, var x']), leaf H (vs ++ [x])]⟩]⟩],
        [.within H (tops vs ++ [x.top]) 0 1, inL ⟨[], [⟨1, [], [leaf (8 * H) (vs ++ [x]), leaf (8 * a) vs]⟩, ⟨-1, [], [leaf (8 * H) (vs ++ [x]), leaf 7 [x]]⟩]⟩]⟩
  | .hotIs H a vs x N y => when (.is H (.hot a (tops vs) x.top) ∈ facts ∧ x.top ≤ y.top + 1) ⟨counting N y, []⟩
      ⟨[⟨[], [⟨1, [], [leaf H (vs ++ [x]), leaf a vs]⟩, ⟨-1, [], [leaf H (vs ++ [x]), leaf N [x]]⟩]⟩], []⟩
  | .hotSum H a vs x => when (.is H (.hot a (tops vs) x.top) ∈ facts ∧ x.top < 2 ^ 126 ∧ x ∉ vs) ⟨[], [.within a (tops vs) 0 x.top]⟩ ⟨[⟨[], [⟨1, [x], [leaf H (vs ++ [x])]⟩, ⟨-1, [], []⟩]⟩], []⟩
  | .hotAlike H a shape as H' a' shape' as' guard x => let two (f g : Factor) : Claim := ⟨[], [⟨1, [], guard ++ [f]⟩, ⟨-1, [], guard ++ [g]⟩]⟩
      when (.is H (.hot a shape x.top) ∈ facts ∧ .is H' (.hot a' shape' x.top) ∈ facts ∧ inShape as shape ∧ inShape as' shape')
      ⟨[two (.leaf a, as) (.leaf a', as')], []⟩ ⟨[two (.leaf H, as ++ [var x]) (.leaf H', as' ++ [var x])], []⟩
  | .isHot C cs H a vs x N y => let f : Factor := (.leaf C, cs); when (.is H (.hot a (tops vs) x.top) ∈ facts ∧ x.top < 2 ^ 126 ∧ x.top ≤ y.top + 1 ∧ x ∉ vs)
      ⟨⟨[], [⟨1, [], [f, f]⟩, one f (-1)]⟩ :: ⟨[], [⟨1, [x], [f]⟩, ⟨-1, [], []⟩]⟩ :: equal (leaf a vs) [⟨1, [x], [f, leaf N [x]]⟩] :: counting N y, []⟩ ⟨[equal f [one (leaf H (vs ++ [x]))]], []⟩
  | .withinHot a groups ts hots bounds lo hi => (ts.mapM fun q : ℕ × Term => q.2.spanHot bounds (hots.map (·.1)) q.1).bind fun ss =>
      when (groups.flatten.Nodup ∧ (∀ q ∈ hots, .is q.1 (.hot q.2.1 q.2.2.1 q.2.2.2) ∈ facts ∧ q.2.2.2 < 2 ^ 126) ∧ lo ≤ (ss.map (·.1)).sum ∧ (ss.map (·.2)).sum ≤ hi)
      ⟨[equal (.leaf a, groups.map radix) (ts.map (·.2))], bounds.debts⟩ ⟨[], [.within a (groups.map fun g => volume (tops g) - 1) lo hi]⟩
  | .withinCases a vs v ts bounds lo hi => (ts.mapM fun q : ℕ × Term => q.2.span bounds).bind fun ss =>
      when (vs.Nodup ∧ (ts.map (·.1)).Nodup ∧ (∀ q ∈ ts, v ∉ q.2.bound) ∧ lo ≤ 0 ∧ 0 ≤ hi ∧ ∀ s ∈ ss, lo ≤ s.1 ∧ s.2 ≤ hi) ⟨[equal (leaf a vs) (cases v ts)], bounds.debts⟩ ⟨[], [.within a (tops vs) lo hi]⟩
  | .caseAt a as v ts c => let put := update var v (num c)
      when (c ≤ v.top ∧ ∀ q ∈ ts, v ∉ q.2.bound) ⟨[equal (.leaf a, as) (cases v ts)], []⟩
      ⟨[equal (.leaf a, as.map (Aff.sub put)) ((ts.filter (·.1 = c)).map fun q => ⟨q.2.coef, q.2.bound, subAll put q.2.fs⟩)], []⟩
  | .inK W O c r => when (.is W (.value O) ∈ facts ∧ O.code.exact ∧ O.code.n ≤ 2 ^ 32) {} ⟨[], [sure (equal (leaf (8 * W + 2) [c, r]) [one (.leaf (8 * W + 1), [var c, var r, num 0])])]⟩
  | .unfolded all given now => when (.luck (.foldCells (all.map (·.s))) ∈ facts ∧ ∀ u ∈ all, .oneHot u.s.M u.s.t u.s.code.n ∈ facts ∧ u.s.code.n ≤ 2 ^ 31 ∧
        [u.k.top + 1, u.values.length, u.cols.length, 2 * (u.c.top + 1), u.h.top, u.q.top + 1, u.j.top, u.a.top + 1, u.i.top] =
          [u.s.trees.length, u.s.trees.length, u.s.trees.length, u.s.code.len, 1, u.s.t, 15, u.s.code.n, foldTop] ∧ [u.k, u.c, u.h, u.q, u.j, u.a, u.i].Nodup ∧
        (u.s.code.skip % 2 = 0 ∧ u.s.code.skip / 2 ≤ u.c.top ∧ u.b ∉ [u.k, u.h, u.i]) ∧
        ∀ x ∈ u.values.zip u.s.trees, .is x.1 (.folded ⟨x.2.1, x.2.2.1, x.2.2.2, u.s.code⟩) ∈ facts ∧ .luck (.foldOutside ⟨x.2.1, x.2.2.1, x.2.2.2, u.s.code⟩) ∈ facts)
      (all.foldr (fun u => (u.needs given now).add) {})
      ⟨[], all.flatMap fun u => .third false ⟨given, 0, equal (.leaf (8 * u.s.g + 2), [var u.k, u.from]) (u.each u.values fun x => (.leaf (8 * x + 2), [u.from]))⟩ ::
        u.values.mapIdx fun n x => .third false ⟨given, 0, equal (.leaf (8 * x + 2), [u.from]) [one (.leaf (8 * u.s.g + 2), [num n, u.from])]⟩⟩
  | .apart ts h i => let last := update (update var i (num 63)) h (num 1)
      when (h.top = 1 ∧ i.top = 63 ∧ ∀ t ∈ ts, (h ∉ t.bound ∧ i ∉ t.bound) ∧ t.fs.all fun f => match f.1 with | .leaf j => j % 8 = 0 ∨ j % 8 = 3 | .tie _ => true | _ => false)
      ⟨[], [inG ⟨[], ts.map (Term.inside ⟨1, [h, i], [(.power 5, [radix [h, i]])]⟩) ++ ts.map fun t => Term.inside ⟨-1, [], [(.power 5, [num 127])]⟩ ⟨t.coef, t.bound, subAll last t.fs⟩⟩]⟩
      ⟨[], [inG ⟨[], ts ++ ts.map (Term.times (.tie 0, [radix [h, i], num 127]) (-1))⟩]⟩
  | .powersAlike ext a b as bs n => let read (c : Claim) : Props := ⟨[], [if ext then sure c else .third log ⟨[], 0, c⟩]⟩
      some (read (equal (.leaf a, as) [one (.leaf b, bs)]), read (equal (.power a, n :: as) [one (.power b, n :: bs)]))
  | .topBit id g as => when (.is id g ∈ facts ∧ (g matches .sumG .. | .exp ..) ∧ as.length + 1 = g.shape.length) {} ⟨[], [inG (zero (.leaf (8 * id + 3), num 63 :: (as ++ [num 1])))]⟩
  | .alikeWords a b as bs h => when (h.top = 1 ∧ ∀ x ∈ as ++ bs, h ∉ x.vars) ⟨[], [sure (equal (.leaf (8 * a + 1), as ++ [var h]) [one (.leaf (8 * b + 1), bs ++ [var h])])]⟩
      ⟨[], [.third log ⟨[], 0, equal (.leaf (8 * a + if log then 3 else 2), as) [one (.leaf (8 * b + if log then 3 else 2), bs)]⟩]⟩
  | .caseIn o v c => when (c ≤ v.top ∧ ∀ t ∈ o.c.terms, v ∉ t.bound) ⟨[], [.third log o]⟩ ⟨[], [.third log { o with c := ⟨o.c.pending, o.c.terms.filterMap (·.atCase v c)⟩ }]⟩
end

/-- What a rule needs and what it gives. -/
def Rule.apply (book : Book) (facts : φ) : Rule → Option (Props × Props)
  | .nothing => some ({}, {})
  | .nearIs X r y K p o rows e => when (.isNear X (nearAt r y K p o rows e) ∈ facts ∧ (p :: o :: rows).Nodup)
      ⟨[], [.near (nearAt r y K p o rows e)]⟩ ⟨[sums X K y p o rows], [closeAt X r p rows e]⟩
  | .nearExact X r y K p o rows e => when (.isNear X (nearAt r y K p o rows e) ∈ facts ∧ (p :: o :: rows).Nodup) ⟨[sums r K y p o rows], []⟩ ⟨[same X r (p :: rows)], []⟩
  | .witness u r y K p o rows e => when (p :: o :: rows).Nodup ⟨[sums u K y p o rows], [closeAt u r p rows e]⟩ ⟨[], [.near (nearAt r y K p o rows e)]⟩
  | .closeImage c a b off p rows ts => let image (x y : ℕ) := equal (leaf x (p :: rows)) (ts.map fun q => q.2.times (.leaf y, shift off p :: q.1) 1)
      when ((p :: rows).Nodup ∧ off + p.top < c.n ∧ ∀ q ∈ ts, p ∉ q.2.bound ∧ inShape q.1 c.rows) ⟨[image a c.a, image b c.b], [.close c]⟩ ⟨[], [closeAt a b p rows c.e]⟩
  | .unique a b r y K p o rows e d => when (.dist K (p.top + 1) (o.top + 1) d ∈ facts ∧ 2 * e ≤ d ∧ (p :: o :: rows).Nodup)
      ⟨[sums a K y p o rows, sums b K y p o rows], [closeAt a r p rows e, closeAt b r p rows e]⟩ ⟨[same a b (p :: rows)], []⟩
  | .byGroups c parts g rows => when (.groups c (parts.map fun q => (q.1, q.2.2.top + 1, q.2.1.top + 1)) g ∈ facts ∧ tops rows = c.rows ∧ ∀ q ∈ parts, (q.2.1 :: q.2.2 :: rows).Nodup)
      ⟨parts.mapIdx fun j q => agree q.1 c.a c.b ((parts.take j).map (·.2.2.top + 1)).sum q.2.1 q.2.2 rows, []⟩ ⟨[], [.close c]⟩
  | .bySpots all => when (.spots (all.map fun q => (q.1, q.2.1, q.2.2.1.top + 1)) ∈ facts ∧
        ∀ q ∈ all, q.2.2.2.1.top + 1 = q.1.n ∧ tops q.2.2.2.2 = q.1.rows ∧ (q.2.2.1 :: q.2.2.2.1 :: q.2.2.2.2).Nodup)
      ⟨all.map fun q => agree q.2.1 q.1.a q.1.b 0 q.2.2.1 q.2.2.2.1 q.2.2.2.2, []⟩ ⟨[], all.map fun q => .close q.1⟩
  | .setting t M C d p hs more => let Cs := (t.T, C) :: more; let hd : Head := M.elim (.tie 0) .leaf; let m : Factor := (hd, [var d, radix t.ps])
      when (.isRef t ∈ facts ∧ t ∈ book.tables ∧ names t.terms = [] ∧ (M = none → d.top ≤ p.top) ∧ (∀ id ∈ M, .oneHot id (d.top + 1) (p.top + 1) ∈ facts) ∧
        ((d :: p :: t.rows).Nodup ∧ (d :: t.ps).Nodup ∧ p.top = t.top) ∧ hs.length = t.wholes.length ∧ t.rests.names = [] ∧
        ∀ u ∈ t.terms, (∀ v ∈ t.ps, v ∉ u.bound) ∧ d ∉ u.bound ∧ d ∉ u.vars ∧ ∀ f ∈ u.fs, ∀ i ∈ t.T :: t.inner, f.1 ≠ .power i)
      (t.rests.add ⟨(t.rules.map fun rule => ⟨[], t.copied m Cs d rule⟩) ++ hs.zipWith (fun h w => equal (leaf h.1 h.2) (t.copied m Cs d w.1)) t.wholes,
        hs.zipWith (fun h w => .within h.1 (tops h.2) w.2.1 w.2.2) t.wholes⟩) ⟨[picked C (hd, [var d, var p]) t.T d p t.rows], []⟩
  | .refBits t p => let f : Factor := (.leaf t.T, radix t.ps :: t.rows.map var)
      when (.isRef t ∈ facts ∧ [⟨1, [], [f, f]⟩, ⟨-1, [], [f]⟩] ∈ t.rules ∧ (t.ps ++ t.rows).Nodup ∧ p.top = t.top) {} ⟨[⟨[], bitTerms t.T (p :: t.rows)⟩], []⟩
  | .memberBy w y O col pos pt s => when (O.vars col pos pt [s] ∧ s.top = 1 ∧ O.skips col [pt, s])
      ⟨[evaluated y dom w pos s col, answered O.code.skip O.ans O.z w pt s col], [.close ⟨y, O.f, O.code.n, [1], O.code.e⟩]⟩ ⟨[], [.member w O 0]⟩
  | .unmix w f' ans' g W B lo₀ O lo col pos pt s j k => when (O.vars col pos pt [s, j] ∧ s.top = 1 ∧ B.z = O.z ∧ B.code = O.code ∧ lo + j.top < O.rows ∧
        .mix B lo₀ O lo (j.top + 1) k ∈ facts ∧ .outside O.f O.z O.rows O.code ∈ facts ∧ .isValue W O ∈ facts)
      ⟨[mixed f' B.f lo₀ 1 O.f lo pos s j k, mixed ans' B.ans lo₀ 1 O.ans lo pt s j k, mixed g w 0 (-1) W lo col s j k], [.member w ⟨f', ans', O.z, 2, O.code⟩ 0]⟩
      ⟨[], [.member g B lo₀, .good O lo (j.top + 1)]⟩
  | .zeroMember g B lo col pos pt s => when (B.vars col pos pt [s] ∧ s.top = 1 ∧ B.skips col [pt, s])
      ⟨[zero (.leaf B.f, [var pos, shift lo s])], [.member g B lo]⟩ ⟨[zero (.leaf g, [shift B.code.skip (col.past B.code.skip), var s])], []⟩
  | .valueMember g W O lo col pos pt s => let c := shift O.code.skip (col.past O.code.skip)
      when (O.vars col pos pt [s] ∧ s.top = 1 ∧ lo + 1 < O.rows ∧ .outside O.f O.z O.rows O.code ∈ facts ∧ .isValue W O ∈ facts ∧ O.skips col [pt, s])
      ⟨[], [.member g O lo]⟩ ⟨[equal (.leaf g, [c, var s]) [one (.leaf W, [c, shift lo s])]], [.good O lo 2]⟩
  | .valueExact h W O col pos pt r => when (O.vars col pos pt [r] ∧ r.top + 1 = O.rows ∧ .isValue W O ∈ facts ∧ O.skips col [pt, r])
      ⟨[evaluated O.f dom h pos r col, answered O.code.skip O.ans O.z h pt r col], []⟩ ⟨[same W h [col, r]], [.good O 0 O.rows]⟩
  | .goodJoin O lo c₁ c₂ => some (⟨[], [.good O lo c₁, .good O (lo + c₁) c₂]⟩, ⟨[], [.good O lo (c₁ + c₂)]⟩)
  | .formatBy O => when (.tied O ∈ facts) ⟨[], [.good O 0 O.rows]⟩ ⟨[], [.format]⟩
  | .bitWithin a vs => when vs.Nodup ⟨[⟨[], bitTerms a vs⟩], []⟩ ⟨[], [.within a (tops vs) 0 1]⟩
  | .withinBy a vs ts bounds lo hi => (ts.mapM (Term.span bounds)).bind fun ss => when (vs.Nodup ∧ lo ≤ (ss.map (·.1)).sum ∧ (ss.map (·.2)).sum ≤ hi)
      ⟨[equal (leaf a vs) ts], bounds.map fun b => .within b.1 b.2.1 b.2.2.1 b.2.2.2⟩ ⟨[], [.within a (tops vs) lo hi]⟩
  | .withinPick C M a d p rows lo hi => when (.oneHot M (d.top + 1) (p.top + 1) ∈ facts ∧ (d :: p :: rows).Nodup)
      ⟨[picked C (leaf M [d, p]) a d p rows], [.within a (tops (p :: rows)) lo hi]⟩ ⟨[], [.within C (tops (d :: rows)) lo hi]⟩
  | .bySubsets y Z A B row col block u u' R => when (.subsets y A B row.top col.top block.top u.top u'.top R ∈ facts ∧ [row, col, block, u, u'].Nodup)
      ⟨[equal (leaf Z [block, u, u']) [⟨1, [row, col], [leaf y [row, col], leaf A [block, u, row], leaf B [block, u', col]]⟩]], [.within Z (tops [block, u, u']) (-R) R]⟩
      ⟨[], [.within y [row.top, col.top] (-(4 * R)) (4 * R)]⟩
  | .byDiagonals y Z A B S row col d i j R => when (.diagonals y A B row.top col.top R ∈ facts ∧ d.top = 4 ∧ i.top = 127 ∧ j.top = 127 ∧ [row, col, d, i, j].Nodup)
      ⟨[equal (leaf Z [d, i]) [⟨1, [row, col], [leaf y [row, col], leaf A [i, row], leaf S [d, i, col]]⟩], equal (leaf S [d, i, col]) (turned B d i j col)],
        [.within Z (tops [d, i]) (-R) R]⟩ ⟨[], [.within y [row.top, col.top] (-(4 * R)) (4 * R)]⟩
  | .tallyBits a X r p rows e R T => when ((p :: rows).Nodup ∧ e * (volume (tops rows) * (R * R + R)) ≤ T)
      ⟨[⟨[], bitTerms r (p :: rows)⟩, equal (leaf a (p :: rows)) (bitTerms X (p :: rows))], [closeAt X r p rows e, .within X (tops (p :: rows)) (-R) R]⟩
      ⟨[], [.tally a (tops (p :: rows)) T]⟩
  | .tallyWithin a shape hi T => when (volume shape * hi ≤ T) ⟨[], [.within a shape 0 hi]⟩ ⟨[], [.tally a shape T]⟩
  | .zeroBySum a vs T => when (vs.Nodup ∧ T < 2 ^ 127) ⟨[⟨[], [⟨1, vs, [leaf a vs]⟩]⟩], [.tally a (tops vs) T]⟩ ⟨[zero (leaf a vs)], []⟩
  | .law L ps => when (L ∈ book.laws ∧ (L.needs.add L.gives).names = [] ∧ ∀ i ∈ wts :: book.base, reidBy ps i = i) (L.needs.reid (reidBy ps)) (L.gives.reid (reidBy ps))
  | .hot M d p p' => when (.oneHot M (d.top + 1) (p.top + 1) ∈ facts ∧ p'.top = p.top ∧ d ≠ p) {}
      ⟨[⟨[], [⟨1, [], [leaf M [d, p], leaf M [d, p']]⟩, ⟨-1, [], [(.tie 0, [var p, var p']), leaf M [d, p]]⟩]⟩, ⟨[], [⟨1, [p], [leaf M [d, p]]⟩, ⟨-1, [], []⟩]⟩],
        [.within M [d.top, p.top] 0 1]⟩
  | .binaryBits b a i vs => when (.isBinary b a (tops vs) (i.top + 1) ∈ facts) {} ⟨[⟨[], bitTerms b (i :: vs)⟩], []⟩
  | .spell b a vs w => when (.isBinary b a (tops vs) w ∈ facts ∧ w ≤ 127) ⟨[], [.within a (tops vs) 0 (2 ^ w - 1)]⟩ ⟨[spelled a b vs w], []⟩
  | .fits x K y p o rows lo hi R B => when (.narrow K (p.top + 1) B ∈ facts ∧ -R ≤ lo ∧ hi ≤ R ∧ (p :: o :: rows).Nodup)
      ⟨[sums x K y p o rows], [.within x (tops (p :: rows)) lo hi]⟩ ⟨[], [.within y (tops (o :: rows)) (-(R * B)) (R * B)]⟩
  | .withinFlat a groups ts bounds lo hi => (ts.mapM (Term.span bounds)).bind fun ss => when (groups.flatten.Nodup ∧ lo ≤ (ss.map (·.1)).sum ∧ (ss.map (·.2)).sum ≤ hi)
      ⟨[equal (.leaf a, groups.map radix) ts], bounds.map fun b => .within b.1 b.2.1 b.2.2.1 b.2.2.2⟩ ⟨[], [.within a (groups.map fun g => volume (tops g) - 1) lo hi]⟩
  | .runs M j i j' a => let f : Factor := (.leaf M, [radix [j, i], radix [j', a]])
      when (.grouped M ((j.top + 1) * (a.top + 1)) ((j.top + 1) * (i.top + 1)) ∈ facts) {} ⟨[equal f [⟨1, [], [(.tie 0, [var j, var j']), f]⟩]], []⟩
  | .bySets back all j k as => let counted := all.map fun s => Debt.counted (tops as) s.listed.parts s.V s.v.top s.c
      let even := [Debt.balance (tops (j :: as)) (all.flatMap (·.parts.map fun q => (q.2.1, tops q.2.2))) (all.map fun s => (s.N, [k.top, s.v.top]))]
      when ((¬back → .sets (tops as) (all.map (·.listed)) (k.top + 1) ∈ facts) ∧ j.top = 1 ∧ k.top < 127 ∧ ∀ s ∈ all, (j :: as ++ [k, s.v]).Nodup ∧ ∀ q ∈ s.parts, (j :: as ++ q.2.2).Nodup)
      ⟨all.flatMap (·.claims j k as), if back then counted else even⟩ ⟨[], if back then even else counted⟩
  | .countedAmong pre parts V top c => some (⟨[], [.counted pre parts V top c]⟩, ⟨[], .within c (pre ++ [top]) 0 parts.size :: parts.map fun q => .among q.1 (pre ++ q.2) V top⟩)
  | .count pre parts V top c => when (.isCount c pre parts V top ∈ facts ∧ parts.size < 2 ^ 127) ⟨[], parts.map fun q => .among q.1 (pre ++ q.2) V top⟩ ⟨[], [.counted pre parts V top c]⟩
  | .amongFlat a groups b args shape V top => when (groups.flatten.Nodup ∧ inShape args shape)
      ⟨[equal (.leaf a, groups.map radix) [one (.leaf b, args)]], [.among b shape V top]⟩ ⟨[], [.among a (groups.map fun g => volume (tops g) - 1) V top]⟩
  | .amongWithin a shape V top lo hi => some (⟨[], [.among a shape V top, .within V [top] lo hi]⟩, ⟨[], [.within a shape lo hi]⟩)
  | .level T' T js pre us post n => when (0 < n ∧ (js ++ (pre ++ (us ++ post))).Nodup)
      ⟨[equal (leaf T' (js ++ (pre ++ (us ++ post)))) [⟨1, [], (List.range n).map fun k => (.leaf T, js.map var ++ (pre.map var ++ ((radix us).scale n).add (num k) :: post.map var))⟩]], []⟩
      ⟨[], [.balance (tops js) [(T, tops pre ++ (volume (tops us) * n - 1) :: tops post)] [(T', tops pre ++ (tops us ++ tops post))]]⟩
  | .pair T' Ts js vs => when (js ++ vs).Nodup ⟨[equal (leaf T' (js ++ vs)) [⟨1, [], Ts.map (leaf · (js ++ vs))⟩]], []⟩
      ⟨[], [.balance (tops js) (Ts.map (·, tops vs)) [(T', tops vs)]]⟩
  | .cut T T₁ T₂ js v₁ v₂ post => when ((js ++ v₁ :: post).Nodup ∧ (js ++ v₂ :: post).Nodup)
      ⟨[same T₁ T (js ++ v₁ :: post), equal (leaf T₂ (js ++ v₂ :: post)) [one (.leaf T, js.map var ++ shift (v₁.top + 1) v₂ :: post.map var)]], []⟩
      ⟨[], [.balance (tops js) [(T, (v₁.top + 1 + v₂.top) :: tops post)] [(T₁, tops (v₁ :: post)), (T₂, tops (v₂ :: post))]]⟩
  | .regroup pre A B X L L' R => when (L.Perm (A ++ X) ∧ L'.Perm (B ++ X)) ⟨[], [.balance pre A B, .balance pre L R]⟩ ⟨[], [.balance pre L' R, .balance pre R L', .balance pre B A]⟩
  | .root a b js => some (⟨[], [.balance (tops js) [(a, [])] [(b, [])]]⟩, ⟨[same b a js], []⟩)
  | .withinBits a vs => some (⟨[], [.within a (tops vs) 0 1]⟩, ⟨[⟨[], bitTerms a vs⟩], []⟩)
  | .bitsAt b a shape args C cs i M => let pick (f : Factor) : Term := M.elim (one f) fun q => ⟨1, [q.2.2], [leaf q.1 [q.2.1, q.2.2], f]⟩
      when (.isBinary b a shape (i.top + 1) ∈ facts ∧ i.top < 127 ∧ inShape args shape ∧
        ∀ q ∈ M, .oneHot q.1 (q.2.1.top + 1) (q.2.2.top + 1) ∈ facts ∧ q.2.1 ≠ q.2.2 ∧ i ≠ q.2.2)
      ⟨[⟨[], [⟨1, [], [(.leaf C, cs), (.leaf C, cs)]⟩, ⟨-1, [], [(.leaf C, cs)]⟩]⟩,
        ⟨[], pick (.leaf a, args) :: (List.range (i.top + 1)).map fun k => one (.leaf C, cs.map (Aff.sub (update var i (num k)))) (-2 ^ k)⟩], []⟩
      ⟨[equal (.leaf C, cs) [pick (.leaf b, var i :: args)]], []⟩
  | .cross r => r.apply facts
  | .exact q r => r.apply facts q
  | .third log r => r.apply facts log
  | .byRows back all j k h as => let counted := all.map fun (s, _) => if s.x = 0 then Debt.counted (tops as) s.listed.parts s.V s.v.top s.c else .countedRows (tops as) s.listed.parts s.V s.v.top s.c s.x
      let even := [Debt.balance (tops (j :: as)) (all.flatMap (·.1.parts.map fun q => (q.2.1, tops q.2.2))) (all.map fun s => (s.1.N, [k.top, s.1.v.top]))]
      when ((¬back → .rowSets (tops as) (all.map (Prod.map (·.listed) id)) (k.top + 1) ∈ facts) ∧ j.top = 1 ∧ k.top < 127 ∧
        ∀ s ∈ all, (s.1.x = 0 ∨ s.1.x = h.top + 1) ∧ (h :: j :: as ++ [k, s.1.v]).Nodup ∧ ∀ q ∈ s.1.parts, (h :: j :: as ++ q.2.2).Nodup)
      ⟨all.flatMap fun s => s.1.rowClaims j k h as s.2, if back then counted else even⟩ ⟨[], if back then even else counted⟩
  | .rowsCounted pre parts V top c w => some (⟨[], [.countedRows pre parts V top c w]⟩, ⟨[], .within c (pre ++ [top]) 0 parts.size :: parts.map fun q => .rowsAmong q.1 (pre ++ q.2) V top w⟩)
  | .countRows pre parts V top c w => when (.is c (.tally pre parts V top w) ∈ facts ∧ parts.size < 2 ^ 127) ⟨[], parts.map fun q => .rowsAmong q.1 (pre ++ q.2) V top w⟩ ⟨[], [.countedRows pre parts V top c w]⟩
  | .rowsFlat a groups b args shape V top h => when ((h :: groups.flatten).Nodup ∧ inShape args shape ∧ ∀ x ∈ args, h ∉ x.vars)
      ⟨[equal (.leaf a, groups.map radix ++ [var h]) [one (.leaf b, args ++ [var h])]], [.rowsAmong b shape V top (h.top + 1)]⟩ ⟨[], [.rowsAmong a (groups.map fun g => volume (tops g) - 1) V top (h.top + 1)]⟩
  | .settingAt t M C d p p' hs more => let Cs := (t.T, C) :: more; let m : Factor := (.leaf M, [var d, radix t.ps])
      when (.isRef t ∈ facts ∧ t ∈ book.tables ∧ names t.terms = [] ∧ (p'.top = p.top ∧ [d, p, p'].Nodup) ∧
        ((d :: p :: t.rows).Nodup ∧ (d :: t.ps).Nodup ∧ p.top = t.top) ∧ hs.length = t.wholes.length ∧ t.rests.names = [] ∧
        ∀ u ∈ t.terms, (∀ v ∈ t.ps, v ∉ u.bound) ∧ d ∉ u.bound ∧ d ∉ u.vars ∧ ∀ f ∈ u.fs, ∀ i ∈ t.T :: t.inner, f.1 ≠ .power i)
      ((oneEach M d p p').add <| t.rests.add ⟨(t.rules.map fun rule => ⟨[], t.copied m Cs d rule⟩) ++ hs.zipWith (fun h w => equal (leaf h.1 h.2) (t.copied m Cs d w.1)) t.wholes,
        hs.zipWith (fun h w => .within h.1 (tops h.2) w.2.1 w.2.2) t.wholes⟩) ⟨[picked C (.leaf M, [var d, var p]) t.T d p t.rows], []⟩
  | .withinAt C M a d p p' rows lo hi => when ((p'.top = p.top ∧ [d, p, p'].Nodup) ∧ (d :: p :: rows).Nodup)
      ((oneEach M d p p').add ⟨[picked C (leaf M [d, p]) a d p rows], [.within a (tops (p :: rows)) lo hi]⟩) ⟨[], [.within C (tops (d :: rows)) lo hi]⟩
  | .unlap w y g r B done todo col pos pt s j => let k := B.code.skip; let early : Var := ⟨k - 1, col.name⟩; let c := shift k (col.past k)
      when (B.vars col pos pt [s] ∧ s.top = 0 ∧ j ∉ [col.name, pos.name, pt.name] ∧ (.laps B.z (pt.top + 1) B.code done todo ∈ facts ∧ B.skips col [pt, s] ∧ early ∉ [pt, s]) ∧
        ∀ d ∈ done, d.O.z = B.z ∧ d.O.code = B.code ∧ 0 < d.lap.cnt ∧ d.lap.lo + d.lap.cnt ≤ d.O.rows ∧ .outside d.O.f d.O.z d.O.rows d.O.code ∈ facts ∧ .isValue d.W d.O ∈ facts)
      ⟨[lapped B.f done (·.O.f) pos s j, lapped B.ans done (·.O.ans) pt s j, lapped g done (·.W) col s j, evaluated y dom w pos s col, answered k B.ans B.z w pt s col] ++
        (if k = 0 then [] else [lapped r done (·.rest) pt s j, evaluated r B.z w pt s early]),
        [.close ⟨y, B.f, B.code.n, [0], (B.code.after (done.map (·.lap))).e⟩]⟩ ⟨[equal (.leaf w, [c, var s]) [one (.leaf g, [c, var s])]], done.map fun d => .good d.O d.lap.lo d.lap.cnt⟩
  | .farBy K₀ K A n m slots s i o b l d d' => when (.part K₀ n m (l.top + 1) d ∈ facts ∧ m ≤ 16 * (b.top + 1) ∧ d' ≤ d ∧ [s, i, b, l, o].Nodup ∧ i.top < slots ∧ slots * (s.top + 1) ≤ n)
      ⟨[equal (.leaf K₀, [⟨0, [(slots, s), (1, i)]⟩, ⟨0, [(16, b), (1, l)]⟩]) [⟨1, [o], [(.leaf K, [radix [s, i], var o]), leaf A [o, b, l]]⟩]], []⟩ ⟨[], [.far K ((s.top + 1) * (i.top + 1)) (o.top + 1) d']⟩
  | .farRows K K' n rs o d => when ((∀ r ∈ rs, r.2 ≠ o ∧ r.1 + r.2.top < n) ∧ rs.Pairwise fun a b => a.1 + a.2.top < b.1 ∨ b.1 + b.2.top < a.1)
      ⟨rowRuns K K' o 0 rs, [.far K' n (o.top + 1) d]⟩ ⟨[], [.far K (rs.map (·.2.top + 1)).sum (o.top + 1) d]⟩
  | .fitsSigns v K y p o rows n B => when (.narrow K n (2 * B) ∈ facts ∧ .even K (p.top + 1) ∈ facts ∧ p.top < n ∧ (p :: o :: rows).Nodup)
      ⟨[⟨[], [⟨1, [], [leaf v (p :: rows), leaf v (p :: rows)]⟩, ⟨-1, [], []⟩]⟩, ⟨[], [one (leaf y (o :: rows)) 2, ⟨-1, [p], [leaf v (p :: rows), leaf K [p, o]]⟩]⟩], []⟩ ⟨[], [.within y (tops (o :: rows)) (-B) B]⟩
  | .uniqueBy a b r y K p o rows e => when (p :: o :: rows).Nodup
      ⟨[sums a K y p o rows, sums b K y p o rows], [closeAt a r p rows e, closeAt b r p rows e, .far K (p.top + 1) (o.top + 1) (2 * e)]⟩ ⟨[same a b (p :: rows)], []⟩
  | .halved h start steps u r y p o o' row a b bits => when (.corners h ∈ facts ∧ (∀ q ∈ steps.zipIdx, .sampled h start (steps.take q.2) q.1 ∈ facts) ∧ steps.length = h.k + 2 ∧
        (h.n = p.top + 1 ∧ h.m = o.top + 1 ∧ h.held = o'.top + 1 ∧ h.top = row.top) ∧ tops (a :: b :: bits) = .replicate (h.k + 2) 1 ∧ (p :: o :: o' :: row :: a :: b :: bits).Nodup)
      ⟨sums u h.K y p o [] :: h.folded r h.r (steps.map (·.1)) p row a b bits :: h.folded y h.y (steps.map (·.1)) o row a b bits :: (List.range h.count).map (h.sample start u steps p o' b),
        [closeAt u r p [] h.e, .far h.K h.n h.m (2 * h.e), .far h.K h.n (h.m + h.held) (3 * h.e)]⟩ ⟨[], [.near (nearAt h.r h.y h.K p o (row :: bits) h.e)]⟩
  | .spellAll b a vs => when (.isBinary b a (tops vs) 128 ∈ facts) {} ⟨[spelled a b vs 128], []⟩
  | .bySieve c Z zs => when (.luck (.sieve c) ∈ facts) ⟨[equal (leaf Z zs) c.terms], [.within Z (tops zs) c.lo c.hi]⟩ ⟨[], c.all.map fun s => .within s.y s.shape (-c.reach s) (c.reach s)⟩
  | .byPowers D x h vs => when (.luck (.along D x (tops vs) h.top) ∈ facts ∧ (h :: vs).Nodup) ⟨[⟨[], [⟨1, [h], [leaf D (h :: vs), (.power x, [var h, num 0])]⟩]⟩], []⟩ ⟨[zero (leaf D (h :: vs))], []⟩
  | .byLots c all rows => when (.luck (.lots c) ∈ facts ∧ c.ok ∧ all.map (·.d) = c.parts ∧ tops rows = c.rows ∧ ∀ x ∈ all, x.ok rows ∧ (x.d.A = 0 ∨ .oneToss x.M (.lot x.d) c.D (.bytes c.n c.m c.packed) ∈ facts))
      ⟨all.flatMap (·.claims c.a c.b rows), []⟩ ⟨[], [.close ⟨c.a, c.b, c.S * c.Q * c.g, c.rows, c.e⟩]⟩
  | .closeAlong c a b ps x rows ts => let image (u y : ℕ) := equal (.leaf u, radix ps :: rows.map var) (ts.map fun q => q.2.times (.leaf y, x :: q.1) 1)
      when ((ps ++ rows).Nodup ∧ x.most < c.n ∧ descends (x.ms.map fun m => (m.1, m.2, none)) ∧ x.vars ⊆ ps ∧ (∀ v ∈ ps, v.top = 0 ∨ v ∈ x.vars) ∧ ∀ q ∈ ts, (∀ v ∈ ps, v ∉ q.2.bound) ∧ inShape q.1 c.rows)
      ⟨[image a c.a, image b c.b], [.close c]⟩ ⟨[], [.close ⟨a, b, volume (tops ps), tops rows, c.e⟩]⟩
  | .bitsBySum X r p rows summed e R => when (p ∉ summed ∧ e * (volume (tops summed) * (R * R + R)) < 2 ^ 127)
      ⟨[⟨[], bitTerms r (p :: rows)⟩, ⟨[], (bitTerms X (p :: rows)).map (Term.inside ⟨1, p :: summed, []⟩)⟩], [closeAt X r p rows e, .within X (tops (p :: rows)) (-R) R]⟩ ⟨[⟨[], bitTerms X (p :: rows)⟩], []⟩
  | .lotIs d M D n m s j1 j2 k s' j1' a j2' h w t o i => when (.oneToss M (.lot d) D (.bytes n m d.packed) ∈ facts ∧ d.sized n m s j1 j2 k s' j1' a j2' h w t o i) {} ⟨[d.picks M D s j1 j2 k s' j1' a j2' h w t o i], []⟩
  | .horner all T R R₀ j k as => let js := j :: as; let r (a : Aff) : Factor := (.leaf R, js.map var ++ [a])
      when ((js ++ [k]).Nodup ∧ ∀ s ∈ all, (js ++ [k, s.1.v]).Nodup)
        ⟨(all.flatMap fun (s, Q) => let b := leaf s.b (k :: (as ++ [s.v])); (s.claims j k as).tail.take 3 ++ [equal (leaf Q (js ++ [k, s.v])) [⟨1, [], []⟩, ⟨1, [], [b, leaf s.D [j, s.v]]⟩, one b (-1)]]) ++
          [equal (r (num (k.top + 1))) [⟨1, [], []⟩], equal (leaf R (js ++ [k])) [⟨1, [], [r (shift 1 k), r (shift 1 k), leaf T (js ++ [k])]⟩], equal (leaf R₀ js) [one (r (num 0))]],
          [.balance (tops (js ++ [k])) (all.map fun s => (s.2, [s.1.v.top])) [(T, [])]]⟩ ⟨[], [.balance (tops js) (all.map fun s => (s.1.N, [k.top, s.1.v.top])) [(R₀, [])]]⟩
  | .turn a b js u v => when (js ++ [v, u]).Nodup ⟨[equal (leaf a (js ++ [v, u])) [one (leaf b (js ++ [u, v]))]], []⟩ ⟨[], [.balance (tops js) [(b, [u.top, v.top])] [(a, [v.top, u.top])]]⟩
  | .pickPower M y a e q p => when (.oneHot M (q.top + 1) (p.top + 1) ∈ facts ∧ q ≠ p ∧ p ∉ e.vars) ⟨[picked y (leaf M [q, p]) a q p []], []⟩
      ⟨[equal (.power y, [e, var q]) [⟨1, [p], [leaf M [q, p], (.power a, [e, var p])]⟩]], []⟩
  | .granted src ghosts L ps => when ((.implies src ghosts L ∈ facts ∨ L.gives.debts = [] ∧ L.filed src ghosts ∈ book.laws) ∧ (∀ g ∈ ghosts, .is g.1 g.2 ∈ facts) ∧ (ps ≠ [] → ghosts = [] ∧ (L.needs.add L.gives).names = [] ∧ ∀ i ∈ wts :: src, reidBy ps i = i))
      (if ps = [] then L.needs else L.needs.reid (reidBy ps)) (if ps = [] then L.gives else L.gives.reid (reidBy ps))
  | .forcedIs id P out vs ps os twin L => let inner := twin.map (·.1); let new := twin.map (·.2); let gives := L.gives.reid (reidBy os)
      when (.forced id P inner out (tops vs) ∈ facts ∧ L ∈ book.laws ∧ ((L.needs.add L.gives).names = [] ∧ P.names = [] ∧ gives.names = []) ∧ (∀ i ∈ wts :: book.base, reidBy os i = i ∧ reidBy ps i = i ∧ i ∉ new) ∧
        (inner.Nodup ∧ new.Nodup ∧ wts ∉ inner ∧ id ∉ inner ∧ out ∈ inner) ∧ (∀ i ∈ id :: P.ids, i ∉ new ∧ (i ∉ inner → reidBy ps i = i)) ∧ (∀ i ∈ gives.ids, i ∉ new) ∧
        (L.needs.reid (reidBy os)).sub ((P.add (P.reid (reidBy twin))).add ⟨[same id (reidBy twin out) vs], []⟩)) (P.reid (reidBy ps)) (gives.reid (reidBy ps))
  | .byMarked all j k as w => when (.sets (tops as) (all.map fun m => ⟨m.parts, m.V', m.s.v.top + 1, m.c', m.s.x⟩) w ∈ facts ∧ j.top = 1 ∧ k.top < w ∧ w ≤ 127 ∧ ∀ m ∈ all, m.fits j k as ∧ m.parts.size < 2 ^ w)
      ⟨all.flatMap fun m => m.claims j k as ++ m.longer as, [Starred.even all j k as]⟩ ⟨[], all.map fun m => .counted (tops as) m.parts m.V' (m.s.v.top + 1) m.c'⟩
  | .markedBack all j k as => when (∀ m ∈ all, .isCount m.s.c (tops as) m.parts m.s.V m.s.v.top ∈ facts ∧ m.fits j k as ∧ m.parts.size < 2 ^ 127 ∧ m.star - m.lo < 2 ^ 127)
      ⟨all.flatMap fun m => m.claims j k as ++ m.marks.map fun q => let g := leaf q.g (as ++ q.vs); ⟨[], [⟨1, [], [g, leaf q.a (as ++ q.vs)]⟩, ⟨-1, [], [g, leaf q.b (as ++ q.vs)]⟩]⟩,
        all.flatMap fun m => .within m.s.V [m.s.v.top] m.lo (m.star - 1) :: m.marks.map fun q => .among q.b (tops (as ++ q.vs)) m.s.V m.s.v.top⟩ ⟨[], [Starred.even all j k as]⟩
  | .countWithin pre parts V top c => when (.isCount c pre parts V top ∈ facts) {} ⟨[], [.within c (pre ++ [top]) 0 parts.size]⟩
  | .labelled L E d p p' b xs => let e (x : ℕ) : Factor := (.leaf E, [var d, var b, num x])
      when ((d :: xs).Nodup ∧ d ≠ p ∧ d ≠ b ∧ xs.length ≤ b.top + 1 ∧ p'.top = p.top ∧ p.top + 1 = volume (tops xs) ∧ ∀ x ∈ xs, x.top = 1)
      ⟨[equal (.leaf L, [var d, radix xs]) [⟨1, [], xs.zipIdx.map fun x => (.leaf E, [var d, num x.2, var x.1])⟩], equal (e 0) [⟨1, [], []⟩, one (e 1) (-1)], ⟨[], [⟨1, [], [e 0, e 1]⟩]⟩], []⟩
      ((oneEach L d p p').add ⟨[], [.within L [d.top, p.top] 0 1]⟩)
  | .withinBoth a shape lo hi lo' hi' => when (hi' - lo' < 2 ^ 127 ∧ hi - lo < 2 ^ 127) ⟨[], [.within a shape lo hi', .within a shape lo' hi]⟩ ⟨[], [.within a shape lo hi]⟩
  | .amongRun a shape V v lo => some (⟨[equal (.leaf V, [num 0]) [⟨lo, [], []⟩], equal (.leaf V, [shift 1 v]) [one (leaf V [v]), ⟨1, [], []⟩]], [.within a shape lo (lo + (v.top + 1 : ℕ))]⟩, ⟨[], [.among a shape V (v.top + 1)]⟩)
  | .fewOnes M m d d' vs => when (d ∉ vs ∧ d'.top = d.top ∧ d.top < 2 ^ 126) ⟨[equal (leaf m vs) [⟨1, [d], [leaf M (d :: vs)]⟩]], [.within M (tops (d :: vs)) 0 1, .within m (tops vs) 0 1]⟩
      ⟨[⟨[], [⟨1, [], [leaf M (d :: vs), leaf M (d' :: vs)]⟩, ⟨-1, [], [(.tie 0, [var d, var d']), leaf M (d :: vs)]⟩]⟩], []⟩

/-! ## Meaning -/

/-- The domain, the makers of check matrices, and the format of the weights. -/
structure Ground (p : ℕ) where
  pt : ℕ → ZMod p
  distinct : Set.InjOn pt (Set.Iio (2 ^ 35))
  gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p
  Format : (List ℕ → ZMod p) → Prop

variable {p : ℕ} [Big p] (G : Ground p) (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p))

def Close.Holds (c : Close) : Prop := closeF (σ c.a) (σ c.b) c.n c.rows c.e
def Debt.Holds : Debt → Prop
  | .close c => c.Holds σ
  | .near n => nearF (σ n.r) (σ n.y) (σ n.K) n.n n.m n.rows n.e
  | .member w O lo => ∃ u, memberF G.pt u (σ O.f) (σ O.ans) (σ O.z) lo 2 O.code ∧ ∀ s < 2, O.code.alike (fun c => σ w [c, s]) fun c => u [c, s]
  | .good O lo cnt => ∀ j < cnt, ∃ w, rowF G.pt w (σ O.f) (σ O.ans) (σ O.z) (lo + j) O.code
  | .within a shape lo hi => withinF (σ a) shape lo hi
  | .tally a shape T => tallyF (σ a) shape T
  | .format => G.Format (σ wts)
  | .shaped a shape => clip shape (σ a) = σ a
  | .follows src ghosts needs gives => ∀ τ ρ now, (∀ q ∈ src, τ q.1 = σ q.2) → (∀ g ∈ ghosts, τ g.1 = g.2.val τ) → (∀ c ∈ needs, c.Holds τ ρ now) → ∀ c ∈ gives, c.Holds τ ρ now
  | .among a shape V top => ∀ l, In l shape → ∃ v ≤ top, σ a l = σ V [v]
  | .counted pre parts V top c => ∀ l, In l pre → (bag σ l parts).Perm (tallied (σ V) (fun v => σ c (l ++ v)) top)
  | .balance pre A B => ∀ l, In l pre → (bag σ l A).prod = (bag σ l B).prod
  | .over o => o.Holds σ
  | .late q o => o.Late σ q
  | .third log o => o.Third σ log
  | .far K n m d => distF (σ K) n m d
  | .ranged r => ∀ e, Ok e → r.Met σ e
  | .single t outer => t.Single (listed σ outer)
  | .rowsAmong a shape V top w => ∀ l, In l shape → ∃ v ≤ top, limbRow w (σ a) l = limbRow w (σ V) [v]
  | .countedRows pre parts V top c w => ∀ l, In l pre → (rowBag σ w l parts).Perm (rowsTallied w (σ V) (fun v => σ c (l ++ v)) top)
def Props.Holds (now : ℕ) (P : Props) : Prop := (∀ c ∈ P.claims, c.Holds σ ρ now) ∧ ∀ d ∈ P.debts, d.Holds G σ
/-- x meets the table's own rules at place i, beside some inner leaves. -/
def Table.meets (t : Table) (x : List ℕ → ZMod p) (i : ℕ) : Prop := ∃ τ : Leaves (ZMod p), τ t.T = x ∧ (∀ j ∉ t.T :: t.inner, τ j = σ j) ∧ ∀ e, Ok e → (radix t.ps).val e = i →
  (∀ rule ∈ t.rules, sumT τ e rule 0 = 0) ∧ ∀ w ∈ t.wholes, ∃ n : ℤ, w.2.1 ≤ n ∧ n ≤ w.2.2 ∧ sumT τ e w.1 0 = n
open Classical in
/-- The reference: place by place a setting that meets the rules, or 0. -/
noncomputable def Table.ref (t : Table) : List ℕ → ZMod p := clip (t.top :: tops t.rows) fun l =>
  if h : ∃ x, t.meets σ x (l.headD 0) then h.choose l else 0
open Classical in
/-- The near matrix: the reference if it has the sums, else any that is near, or 0. -/
noncomputable def Near.val (n : Near) : List ℕ → ZMod p := clip ((n.n - 1) :: n.rows)
  (if sumsF (σ n.r) (σ n.K) (σ n.y) n.n n.m n.rows then σ n.r else if h : nearF (σ n.r) (σ n.y) (σ n.K) n.n n.m n.rows n.e then h.choose else 0)
/-- A world that meets P and is the present one outside inner, if there is any. -/
noncomputable def Props.world (P : Props) (inner : List ℕ) : Leaves (ZMod p) := Classical.epsilon fun τ => (∀ i ∈ P.ids, i ∉ inner → τ i = σ i) ∧ P.Holds G τ 0 0
def Lain.on (d : Lain) : Lapped (ZMod p) := ⟨d.lap, ρ d.k, σ d.O.f, σ d.O.ans, σ d.W, if d.O.code.skip = 0 then 0 else σ d.rest⟩
def Fact.Says : Fact → Prop
  | .charge .. => True
  | .tossed made => ∃ raw : ℕ → ℕ → ℕ, ∀ q ∈ made, σ q.1 = q.2.2.val G.gen (raw q.2.1)
  | .shaped id shape => clip shape (σ id) = σ id
  | .laps z m C done todo => lapsF G.pt (σ z) m C (done.map (·.on σ ρ)) (todo.map (Prod.map id σ))
  | .forced id P inner out shape => σ id = clip shape (P.world G σ inner out)
  | .isRef t => σ t.T = t.ref σ
  | .isNear X n => σ X = n.val σ
  | .isValue W O => σ W = valueF G.pt (σ O.f) (σ O.ans) (σ O.z) O.rows O.code
  | .oneHot M t n => oneHotF (σ M) t n
  | .isBinary b a shape w => σ b = binaryF (σ a) shape w
  | .narrow K n B => ∀ l, sizes (σ K) n l ≤ B
  | .grouped M n m => ∀ s < m, ∀ i, σ M [s, i] ≠ 0 → s * n / m ≤ i ∧ i < (s + 1) * n / m
  | .sets pre all w => ∀ l, In l pre → (∀ s ∈ all, ∀ v ≤ s.top, (σ s.c (l ++ [v])).val < 2 ^ w) →
      setsF all (bag σ l ·.parts) (fun s => tallied (σ s.V) (fun v => σ s.c (l ++ v)) s.top) (σ ·.x)
  | .isCount c pre parts V top => σ c = countsF σ pre parts (σ V) top
  | .dist K n m d => distF (σ K) n m d
  | .part K n m v d => partF (σ K) n m v d
  | .even K n => ∀ l, Even (sizes (σ K) n l)
  | .corners h => h.Drawn σ ρ
  | .sampled h start steps q => h.Tells σ ρ → h.Sampled σ ρ start (steps ++ [q]) → h.Sampled σ ρ start steps
  | .groups c parts _ => (∀ j, ∀ q ∈ parts[j]?, agreeF (σ q.1) (σ c.a) (σ c.b) q.2.2 ((parts.take j).map (·.2.1)).sum q.2.1 c.rows) → c.Holds σ
  | .spots all => (∀ q ∈ all, agreeF (σ q.2.1) (σ q.1.a) (σ q.1.b) q.2.2 0 q.1.n q.1.rows) → ∀ q ∈ all, q.1.Holds σ
  | .outside f z rows C => outsideF G.pt (σ f) (σ z) rows C
  | .pinned g f z rows C => pinnedF G.pt (σ g) (σ f) (σ z) rows C
  | .mix B lo₀ O lo cnt k => agreementF G.pt (ρ k) (σ B.f) (σ B.ans) lo₀ (σ O.f) (σ O.ans) lo cnt (σ O.z) O.code
  | .subsets y A B row col blocks u u' R => subsetsF (σ y) (σ A) (σ B) row col blocks u u' R
  | .diagonals y A B row col R => diagonalsF (σ y) (σ A) (σ B) row col R
  | .tied O => (Debt.good O 0 O.rows).Holds G σ → G.Format (σ wts)
  | .is id g => σ id = g.val σ
  | .luck l => l.Says σ
  | .unit id n => ∀ i < n, Bin.ext (σ id) [i] ≠ 0 ∧ Bin.ext (σ id) [i] ≠ 1
  | .unitG id n => ∀ i < n, pairOf (σ id) [i] ≠ 0 ∧ pairOf (σ id) [i] ≠ 1
  | .oneToss a m b m' => ∃ x, σ a = m.val G.gen x ∧ σ b = m'.val G.gen x
  | .wired M R q => ∀ r < R, ∀ b, ∀ j < q - 1, ∀ j' < q - 1, σ M [r * (q - 1) + j, b] * σ M [r * (q - 1) + j', b] = if j = j' then σ M [r * (q - 1) + j, b] else 0
  | .rowSets pre all w => ∀ l, In l pre → (∀ s ∈ all, ∀ v ≤ s.1.top, (σ s.1.c (l ++ [v])).val < 2 ^ w) →
      rowsF all (fun s => rowBag σ s.1.x l s.1.parts) (fun s => rowsTallied s.1.x (σ s.1.V) (fun v => σ s.1.c (l ++ v)) s.1.top) fun s => rowGap s.1.x (ρ s.2)
  | .implies src ghosts L => ∀ τ ρ' now, (∀ i ∈ src, τ i = σ i) → (∀ g ∈ ghosts, τ g.1 = g.2.val τ) → L.needs.Holds G τ ρ' now → L.gives.Holds G τ ρ' now
def domLeaf : List ℕ → ZMod p := clip [2 ^ 35 - 1] fun l => G.pt (l.headD 0)
/-- The leaves hold the domain and the public data. -/
def Book.Based (book : Book) (data : Leaves (ZMod p)) : Prop := σ dom = domLeaf G ∧ ∀ i ∈ book.base, σ i = data i
/-- **The function's first debt**: a place has one setting, and the laws hold. -/
def Book.OneSetting (book : Book) (data : Leaves (ZMod p)) : Prop := ∀ σ : Leaves (ZMod p), (∀ i ∈ book.base, σ i = data i) →
  (∀ t ∈ book.tables, t.rests.Holds G σ 0 0 → ∀ x x' i, i ≤ t.top → t.meets σ x i → t.meets σ x' i → ∀ l, In l (tops t.rows) → x (i :: l) = x' (i :: l)) ∧
  ∀ L ∈ book.laws, L.needs.Holds G σ 0 0 → L.gives.Holds G σ 0 0

end KL
