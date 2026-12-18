-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapePoly.lean: an array as a sum of products of short sparse polynomials, and steps that keep its entries. The idea is that of the Rust compiler. -/
import KL.TapeExpr
import ThirdParty.Lean.Gcd
namespace KL.Tape

/-- An index: whole numbers on some axes. -/
inductive Ix | nil | cons (a : ℕ) (v : ℤ) (r : Ix)
deriving DecidableEq, Inhabited
namespace Ix
def ord : @& Ix → @& Ix → Ordering
  | nil, nil => .eq | nil, _ => .lt | _, nil => .gt
  | cons a v r, cons b w s => (compare a b).then ((compare v w).then (ord r s))
instance : Ord Ix := ⟨ord⟩
def get : @& Ix → ℕ → ℤ | nil, _ => 0 | cons b v r, a => if a < b then 0 else if a = b then v else r.get a
@[inline] def put (a : ℕ) (v : ℤ) (r : Ix) : Ix := if v = 0 then match r with | nil => nil | cons b .. => if a < b then r else cons a v r else cons a v r
@[specialize] def zip (f : ℤ → ℤ → ℤ) : Ix → Ix → Ix
  | nil, nil => nil
  | nil, cons b w s => put b (f 0 w) (zip f nil s)
  | cons a v r, nil => put a (f v 0) (zip f r nil)
  | cons a v r, cons b w s => if a < b then put a (f v 0) (zip f r (cons b w s)) else if b < a then put b (f 0 w) (zip f (cons a v r) s) else put a (f v w) (zip f r s)
/-- x + c y. -/
def add (x : Ix) (c : ℤ) (y : Ix) : Ix := if c = 0 ∨ y = nil then x else if c = 1 ∧ x = nil then y else zip (· + c * ·) x y
def one (a : ℕ) (v : ℤ := 1) : Ix := put a v nil
def shift (n : ℕ) : Ix → Ix | nil => nil | cons a v r => cons (n + a) v (shift n r)
def width : Ix → ℕ | nil => 0 | cons a _ r => max (a + 1) r.width
@[inline] def slide (x : Ix) (j : ℕ) (d : Ix) : Ix := x.add (x.get j) d
theorem get_put (a v r b) : (put a v r).get b = (cons a v r).get b := by unfold put; (repeat' split) <;> simp_all [get]; omega
theorem get_zip {f} (h : f 0 0 = 0) (x y : Ix) (a) : (zip f x y).get a = f (x.get a) (y.get a) := by
  fun_induction zip f x y <;> simp only [get_put, get, *] <;> (repeat' split) <;> first | rfl | omega
@[simp] theorem get_add (x c y a) : (add x c y).get a = x.get a + c * y.get a := by
  unfold add; split; · rcases ‹_ ∨ _› with rfl | rfl <;> simp [get]
  split; · simp_all [get]
  exact get_zip (by simp) ..
end Ix

theorem gcd_eq (a b) : gcd a b = a.gcd b := by fun_induction gcd a b; exacts [by simp [*], Nat.gcd_rec .. ▸ ‹_›]
abbrev Entries := List (Ix × Ex)
/-- n ones along d, or a list. -/
inductive Body | run (n : ℕ) (d : Ix) | list (es : Entries)
def Body.all : Body → Entries | .run n d => (List.range n).map fun t : ℕ => (Ix.nil.add t d, .const 1) | .list es => es
structure Fac where
  body : Body
  size : ℕ
  (lo hi step : Ix)
  ok : ∀ e ∈ body.all, ∀ a, lo.get a ≤ e.1.get a ∧ e.1.get a ≤ hi.get a ∧ step.get a ∣ e.1.get a - lo.get a
@[specialize] def across (f : ℤ → ℤ → ℤ) (x : Ix) (es : Entries) : Ix := es.foldl (fun m e => m.zip f e.1) x
theorem across_ok {f} {r : ℤ → ℤ → Prop} (h : f 0 0 = 0) (refl : ∀ a, r a a) (trans : ∀ {a b c}, r a b → r b c → r a c) (both : ∀ a b, r (f a b) a ∧ r (f a b) b) (a) :
    ∀ (es : Entries) x, r ((across f x es).get a) (x.get a) ∧ ∀ e ∈ es, r ((across f x es).get a) (e.1.get a)
  | [], _ => ⟨refl _, nofun⟩
  | e :: es, x => have ih := across_ok h refl trans both a es (x.zip f e.1); have := Ix.get_zip h x e.1 a ▸ both (x.get a) (e.1.get a)
    ⟨trans ih.1 this.1, List.forall_mem_cons.2 ⟨trans ih.1 this.2, ih.2⟩⟩
def Fac.run (n : ℕ) (d : Ix) : Fac := let e := Ix.nil.add (n - 1 : ℕ) d
  ⟨.run n d, n, e.zip min .nil, e.zip max .nil, d, List.forall_mem_map.2 fun t ht a => by
    have : (t : ℤ) ≤ (n - 1 : ℕ) := by have := List.mem_range.1 ht; omega
    simp only [e, Ix.get_zip (min_self 0), Ix.get_zip (max_self 0), Ix.get_add, Ix.get, zero_add]
    generalize d.get a = s, ((n - 1 : ℕ) : ℤ) = m at *
    have : (0 : ℤ) ≤ t := by omega
    rcases le_total 0 s with h | h
    · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]; exact ⟨by positivity, by nlinarith, by simp⟩
    · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]; exact ⟨by nlinarith, by nlinarith, t - m, by ring⟩⟩
/-- Entries that are at least 0 on every axis. -/
def Fac.list (es : Entries) (h : ∀ e ∈ es, ∀ a, 0 ≤ e.1.get a) : Fac :=
  ⟨.list es, es.length, .nil, across max .nil es, across (gcd ·.natAbs ·.natAbs) .nil es, fun e he a => ⟨h e he a,
    (across_ok (r := (· ≥ ·)) (max_self 0) le_refl ge_trans (fun _ _ => ⟨le_max_left .., le_max_right ..⟩) a es _).2 e he,
    by simpa [Ix.get] using (across_ok (r := (· ∣ ·)) (by simp [gcd_eq]) dvd_refl dvd_trans (fun _ _ => gcd_eq .. ▸ ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩) a es _).2 e he⟩⟩
@[inline] def Fac.has (f : Fac) (a : ℕ) : Bool := f.lo.get a ≠ 0 ∨ f.hi.get a ≠ 0

/-- Its entry at l adds the products of one entry of each factor whose indices, with off less l, lie from 0 to win on each axis. -/
structure Mono where
  (scale extra : Ex)
  (off win : Ix)
  fs : List Fac
deriving Inhabited
variable (S : Alg)
def bunch : Entries → Ix → List Ex → Entries → Entries
  | [], i, xs, out => (i, total S 8 xs) :: out
  | e :: es, i, xs, out => if e.1 = i then bunch es i (e.2 :: xs) out else bunch es e.1 [e.2] ((i, total S 8 xs) :: out)
/-- Adds up what has the same index. -/
def collect (es : Entries) : Entries := match es.mergeSort fun a b => (compare a.1 b.1).isGE with | [] => [] | e :: es => bunch S es e.1 [e.2] []
namespace Mono
variable (p : Mono)
def times : Body → Mono
  | .run n d => if d = .nil then { p with extra := p.extra.prod S (S.int n) } else if n = 1 then p else { p with fs := .run n d :: p.fs }
  | .list es => match es.filter (!·.2.nil) with
    | [] => { p with extra := .const 0, fs := [] }
    | [e] => { p with extra := p.extra.prod S e.2, off := p.off.add 1 e.1 }
    | e :: es => let m := across min e.1 es
      { p with off := p.off.add 1 m, fs := .list (if m = .nil then e :: es else (e :: es).map fun x => (x.1.add (-1) m, x.2)) (fun x hx a => by
        have := across_ok (r := (· ≤ ·)) (min_self 0) le_refl le_trans (fun _ _ => ⟨min_le_left .., min_le_right ..⟩) a es e.1
        replace : ∀ x ∈ e :: es, m.get a ≤ x.1.get a := List.forall_mem_cons.2 this
        split at hx
        · simpa [*, Ix.get] using this x hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simpa using this y hy) :: p.fs }
/-- Each index x of the factors with axis j becomes f x. -/
@[specialize] def moved (j : ℕ) (f : Fac → Ix → Ix) (tidy : Bool) (off : Ix) : Mono := p.fs.foldr (init := { p with off, fs := [] }) fun g q =>
  if g.has j then q.times S (match g.body with | .run n d => .run n (f g d) | .list es => let es := es.map fun e => (f g e.1, e.2); .list (if tidy then collect S es else es))
  else { q with fs := g :: q.fs }
def slide (j : ℕ) (d : Ix) (tidy : Bool) : Mono := p.moved S j (fun _ x => x.slide j d) tidy (p.off.slide j d)
end Mono
/-- The least and largest sum on an axis, and the grain. -/
def reach (a : ℕ) : @& List Fac → ℤ → ℤ → ℕ → ℤ × ℤ × ℕ
  | [], lo, hi, g => (lo, hi, g)
  | f :: fs, lo, hi, g => if f.has a then reach a fs (lo + f.lo.get a) (hi + f.hi.get a) (gcd g (f.step.get a).natAbs) else reach a fs lo hi g
def Mono.reach (p : Mono) (a : ℕ) : ℤ × ℤ × ℕ := let o := p.off.get a; Tape.reach a p.fs o o 0
/-- What the other factors can add on an axis, and where the sum must lie. -/
structure Test where
  (a : ℕ) (top lo span grain : ℤ) (free : Bool)
def Mono.test (room : Ix) (p : Mono) (a : ℕ) : Test := let r := p.reach a; ⟨a, p.win.get a + room.get a, r.1, r.2.1 - r.1, max r.2.2 1, room.get a = 0 ∧ 0 < p.win.get a⟩
@[inline] def Test.least (t : Test) (u : ℤ) : ℤ := (max 0 (-u) + t.grain - 1) / t.grain
@[inline] def Test.most (t : Test) (u : ℤ) : ℤ := min t.span (t.top - u) / t.grain
/-- No index if no sum fits; in a window, the least index with the same sums that fit. -/
def fit : @& List Test → Ix → Option Ix
  | [], i => some i
  | t :: ts, i => let u := i.get t.a + t.lo; let a := t.least u; let b := t.most u
    if b < a then none else if t.free then
      let v := if t.grain * (b + 1) ≤ t.span then max (-t.grain * a) (t.top + 1 - t.grain * (b + 1)) else -t.grain * a
      fit ts (if t.least v = a ∧ t.most v = b then i.add (v - u) (.one t.a) else i)
    else fit ts i
/-- A quick look first. -/
def walls (ts : List Test) (x : Ix) : List (ℕ × ℤ × ℤ) := ts.map fun t => let u := x.get t.a + t.lo; (t.a, -u - t.span, t.top - u)
@[inline] def fits (ts : List Test) (ws : List (ℕ × ℤ × ℤ)) (x y : Ix) : Option Ix := if ws.all fun w => let v := y.get w.1; w.2.1 ≤ v && v ≤ w.2.2 then fit ts (x.add 1 y) else none
def pairs (ts : List Test) (e : Ix × Ex) (gs out : Entries) : Entries := let ws := walls ts e.1; gs.foldl (init := out) fun out g => match fits ts ws e.1 g.1 with | some i => (i, e.2.prod S g.2) :: out | none => out
def bins (key : Ix → ℕ) (m : ℕ) (gs : Entries) : Array Entries := gs.foldl (fun b g => b.modify (key g.1) (g :: ·)) (.replicate m [])

inductive Step
  | join (i : ℕ) (j : Option ℕ) (keys axes : List ℕ) | solve (i j : ℕ) (via : Option ℕ) | drop (j : ℕ) | divide (j k : ℕ) (n q : ℤ) (lead : Fac → ℤ)
  | digits (i a : ℕ) | fuse (i j : ℕ) | cut (i a : ℕ) | vanish (j : ℕ) | sort (le : Fac → Fac → Bool)
def runAt (i : ℕ) (p : Mono) : Option (ℕ × Ix × Mono) := (pull i p.fs).bind fun q => match q.1.body with | .run n d => some (n, d, { p with fs := q.2 }) | _ => none
/-- Entries are asked for from 0 to room on each axis. -/
def Step.apply (room : Ix) (p : Mono) : Step → Option (List Mono)
  | .join i j keys axes => (pull i p.fs).bind fun f => (j.elim (some ([(.nil, .const 1)], f.2)) fun j => (pull j f.2).map fun g => (g.1.body.all, g.2)).map fun g =>
      let rest := { p with fs := g.2 }; let ts := axes.map (rest.test room)
      [rest.times S (.list (collect S (if keys.isEmpty then f.1.body.all.foldl (fun out e => pairs S ts e g.1 out) [] else
        let ks := (keys.filter fun a => p.win.get a = 0 ∧ room.get a = 0).map fun a => (a, rest.reach a); let m := 2 * g.1.length + 1
        let key (v : ℕ → ℤ → ℤ) := ks.foldl (fun k q => (k * 8191 + (v q.1 q.2.1 % q.2.2.2).natAbs) % m) 0
        let b := bins (fun x => key fun a _ => x.get a) m g.1
        f.1.body.all.foldl (fun out e => pairs S ts e (b.getD (key fun a lo => -(lo + e.1.get a)) []) out) [])))]
  | .solve i j via => (runAt i p).bind fun (n, d, q) => let s := -d.get j; let r := q.reach j; let e := Ix.nil.add s d
      if s * s = 1 ∧ p.win.get j = 0 ∧ room.get j = 0 then
        if 0 ≤ s * r.1 ∧ 0 ≤ s * r.2.1 ∧ s * r.1 < n ∧ s * r.2.1 < n ∨ via.any fun b => d.get b = 1 ∧ p.win.get b = 0 ∧ room.get b < n ∧ (q.reach b).1 = 0 ∧ (q.reach b).2.1 = 0
        then some [q.slide S j e (d = .one j (-s))] else let q := q.slide S j (e.add s (.one j)) false; some [{ q with win := q.win.add (n - 1) (.one j) }]
      else none
  | .drop j => let r := p.reach j
      if room.get j = 0 ∧ 0 ≤ r.1 ∧ r.2.1 ≤ p.win.get j then let q := p.slide S j (.one j (-1)) true; some [{ q with win := q.win.slide j (.one j (-1)) }] else none
  | .divide j k n c lead => let e := (Ix.one k).add (-n) (.one j); let q := p.moved S j (fun g => let l := lead g; fun x => x.add ((x.get j + l).tdiv n) e) false (p.off.add c e); let r := q.reach j
      if j ≠ k ∧ room.get j = 0 ∧ room.get k = 0 ∧ p.win.get k = 0 ∧ p.off.get k = 0 ∧ p.fs.all (!·.has k) ∧ p.win.get j - n < r.1 ∧ r.2.1 < n then some [q] else none
  | .digits i a => (runAt i p).bind fun (n, d, q) => if n % a = 0 then some [(q.times S (.run (n / a) (Ix.nil.add a d))).times S (.run a d)] else none
  | .fuse i j => (runAt i p).bind fun (a, d, q) => (runAt j q).bind fun (b, e, q) => if e = Ix.nil.add a d then some [q.times S (.run (b * a) d)] else none
  | .cut i a => (runAt i p).bind fun (n, d, q) => if a ≤ n then some [q.times S (.run a d), Mono.times S { q with off := q.off.add a d } (.run (n - a) d)] else none
  | .vanish j => if (fit [p.test room j] .nil).isNone then some [] else none
  | .sort le => some [⟨p.scale.prod S p.extra, .const 1, p.off, p.win, p.fs.mergeSort le⟩]

def Body.same : Body → Body → Bool
  | .run n d, .run m e => n = m ∧ d = e
  | .list es, .list gs => es.isEqv gs fun e g => e.1 = g.1 && S.same e.2 g.2
  | _, _ => false
/-- The product of all but the last k factors' entries, of which there is at most one. -/
def Mono.head (p : Mono) (k : ℕ) : Option Entries := let s := p.scale.prod S p.extra
  match p.fs.take (p.fs.length - k) with | [] => some [(p.off, s)] | [f] => some (f.body.all.map fun e => (p.off.add 1 e.1, s.prod S e.2)) | _ => none
/-- One product for those that share their last k factors. -/
def gather (k : ℕ) : List Mono → Option Mono
  | [] => none
  | p :: ps => let tail (q : Mono) := q.fs.drop (q.fs.length - k)
    if ps.all fun q => q.win = p.win ∧ (tail q).isEqv (tail p) (·.body.same S ·.body) then
      ((p :: ps).mapM (Mono.head S · k)).map fun l => Mono.times S ⟨.const 1, .const 1, .nil, p.win, tail p⟩ (.list (collect S l.flatten)) else none
end KL.Tape
