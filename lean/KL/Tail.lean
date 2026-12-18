-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Tail.lean: hopes that check sums fit: the premise on check matrices, the check on a plan, and the count. -/
import KL.Plan
set_option linter.unusedSectionVars false
namespace KL
open Finset Function
open scoped ENNReal NNRat

/-- K (n places, m sums) and d come from the same strings. A row of bits, any or a uniform one, makes a sum leave lo..hi with at most this chance. -/
structure TailCert where
  (kind kind' count n m bound bound' : ℕ) (lo hi : ℤ) (every : Bool) (err : ℚ≥0)
deriving DecidableEq
def TailCert.K (c : TailCert) : Made := .matrix c.kind [c.n - 1, c.m - 1] c.bound
def TailCert.D (c : TailCert) : Made := .matrix c.kind' [0, c.m - 1] c.bound'
variable {p : ℕ} [Big p]
def TailCert.leaves (c : TailCert) (K D : List ℕ → ZMod p) (u : Fin c.n → Bool) : Prop :=
  ¬ withinF (fun l => D (0 :: l) + ∑ i : Fin c.n, (if u i then 1 else 0) * K (i :: l)) [c.m - 1] c.lo c.hi
/-- **The premise on overflow.** -/
def Tailed (G : Ground p) (certs : List TailCert) : Prop := ∀ c ∈ certs,
  let chance (u : Fin c.n → Bool) := Pr [c.count] fun raw => c.leaves (c.K.val G.gen (raw 0)) (c.D.val G.gen (raw 0)) u
  if c.every then ∀ u, chance u ≤ up c.err else (∑ u, chance u) / 2 ^ c.n ≤ up c.err

/-- Places from off on: a body on v and the rows, complemented by the flips if there are some. -/
structure Piece where
  (off : ℕ) (v : Var) (body : List Term) (flip : Option ℕ)
/-- A leaf that marks a toss, and what the toss draws. -/
abbrev Toss := ℕ × List ℕ × List (ℕ × ℕ × Made)
def madeBy (ts : List Toss) : List ℕ := ts.flatMap (·.2.2.map (·.1))
/-- Y = base + d + U K, with U in pieces, which read these tosses after K. -/
structure Tail where
  (Y U K D : ℕ) (pieces : List Piece) (p o : Var) (rows : List Var) (base : ℤ) (cert : TailCert) (tosses : List Toss)
def tiles : ℕ → List Piece → ℕ → Bool | a, [], n => n ≤ a | a, q :: qs, n => q.off = a && tiles (a + q.v.top + 1) qs n
namespace Tail
variable (t : Tail)
def debt : Debt := .within t.Y (tops (t.o :: t.rows)) (t.base + t.cert.lo) (t.base + t.cert.hi)
def form : Props := ⟨equal (leaf t.Y (t.o :: t.rows)) [⟨t.base, [], []⟩, one (.leaf t.D, [num 0, var t.o]), ⟨1, [t.p], [leaf t.U (t.p :: t.rows), leaf t.K [t.p, t.o]]⟩] ::
    t.pieces.map fun q => equal (.leaf t.U, shift q.off q.v :: t.rows.map var) (q.body ++ q.flip.toList.flatMap fun φ => one (leaf φ [q.v]) :: q.body.map (Term.times (leaf φ [q.v]) (-2))),
  .within t.U (tops (t.p :: t.rows)) 0 1 :: t.pieces.flatMap fun q => q.flip.toList.map (.within · [q.v.top] 0 1)⟩
/-- What must be fixed ahead of these tosses: all that is read but by pieces whose flips are still to come. -/
def fixed (ts : List Toss) : List ℕ := let new := madeBy ts
  ((t.pieces.filter fun q => !q.flip.any (· ∈ new)).flatMap fun q => q.flip.toList ++ ids q.body).filter (· ∉ new)
/-- The labels of the flips among these leaves, with their pieces' first places. -/
def labels (made : List (ℕ × ℕ × Made)) : List (ℕ × ℕ) := t.pieces.filterMap fun q => (q.flip.bind (made.lookup ·)).map (·.1, q.off)
def sane : Bool := (t.p :: t.o :: t.rows).Nodup ∧ t.p.top + 1 = t.cert.n ∧ t.o.top + 1 = t.cert.m ∧ t.cert.every ∧ tiles 0 t.pieces t.cert.n ∧
  (∀ q ∈ t.pieces, (q.v :: t.rows).Nodup ∧ closedIn 0 (q.v :: t.rows) [] q.body ∧ ∀ u ∈ q.body, q.v ∉ u.bound) ∧ (madeBy t.tosses).Nodup ∧
  ∀ x ∈ t.tosses, (x.2.2.lookup x.1).isSome ∧ ∀ q ∈ t.pieces, (∀ i ∈ ids q.body, ∀ y ∈ x.2.2.lookup i, (t.labels x.2.2).lookup y.1 = none) ∧
    ∀ φ ∈ q.flip, ∀ y ∈ x.2.2.lookup φ, (t.labels x.2.2).lookup y.1 = some q.off ∧ (match y.2 with | .bits [n] => q.v.top ≤ n | _ => false : Bool)
def left (old : ℕ → Bool) : List Toss := t.tosses.filter (!old ·.1)
/-- At a toss: K and d come from one label, and the marked tosses follow in their order, each after what it needs fixed. -/
def timely (old : ℕ → Bool) (counts : List ℕ) (made : List (ℕ × ℕ × Made)) : Bool :=
  (∀ q ∈ made.lookup t.K, q.2 = t.cert.K ∧ counts.getD q.1 0 = t.cert.count ∧ made.lookup t.D = some (q.1, t.cert.D) ∧ (t.fixed t.tosses).all fun i => old i || (made.lookup i).any (·.1 ≠ q.1)) ∧
  ((∃ x ∈ t.tosses, (made.lookup x.1).isSome) → old t.K ∧ (t.left old).head?.map (·.2) = some (counts, made) ∧ ∀ i ∈ t.fixed (t.left old).tail, old i ∨ (made.lookup i).isSome)
def marks : List ℕ := t.K :: t.tosses.map (·.1)
end Tail
/-- Check sums fit; or a tick's number q is prime and its masks are low enough, as the flag says. -/
inductive Hope | sums (t : Tail) | fair (flag q slot top n : ℕ)
namespace Hope
def tail : Hope → Option Tail | sums t => some t | _ => none
def marks : Hope → List ℕ | sums t => t.marks | fair _ q .. => [q]
def timely (t : Hope) (old : ℕ → Bool) (counts : List ℕ) (made : List (ℕ × ℕ × Made)) : Bool := match t with | sums t => t.timely old counts made | fair _ q .. => ∀ x ∈ made.lookup q, x.2 = .prime
def fresh (t : Hope) (certs : List TailCert) (old : List ℕ) : Prop := (∀ u ∈ t.tail, u.cert ∈ certs ∧ u.sane) ∧ ∀ i ∈ t.marks, i ∉ old
instance (t : Hope) (certs old) : Decidable (t.fresh certs old) := by unfold fresh; infer_instance
def gives (made : ℕ → Option How) (holds : Props → Bool) (d : Debt) : Hope → Bool
  | sums t => t.debt = d ∧ holds t.form | fair flag q slot top n => .within flag [] 1 1 = d ∧ made flag = some (.fairFlag q slot top n)
/-- The chances over the tosses and over the tape. -/
def err : Hope → ℚ≥0 × ℚ≥0 | sums t => (volume (tops t.rows) * t.cert.err, 0) | fair _ _ _ top n => (1 / 2 ^ 193, (top + 1) * (2 ^ 126 / 2 ^ n))
end Hope
def Mind.toss (h : Mind) (a : Act) : Option (List ℕ × List (ℕ × ℕ × Made)) := match a, h.left with | .next .., .draw _ counts made _ :: _ => some (counts, made) | _, _ => none
def Mind.hoping (h : Mind) (ts : List Hope) : Act → Bool | .hope d => ts.any (·.gives (h.made.lookup ·) (·.sub (h.holds false)) d) | _ => true
noncomputable def tailed (cfg : Config) (owed : Props) (plan : Plan) (slots size : ℕ) (ts : List Hope) : List Act → Mind → Bool
  | [], h => ∀ t ∈ ts, t.marks ⊆ h.ids
  | a :: as, h => (h.step cfg owed plan slots size a).any fun h' => (∀ t ∈ ts, ((h.toss a).elim (∀ i ∈ t.marks, i ∈ h'.ids → i ∈ h.ids) fun q => t.timely (· ∈ h.ids) q.1 q.2 : Bool)) ∧
      h.hoping ts a ∧ tailed cfg owed plan slots size ts as h'
def tailErr (ts : List Hope) : ℚ≥0 := (ts.map fun t => t.err.1 + t.err.2).sum

/-- The tails of the first attempts, by part and branch. -/
abbrev Tails := Bool → List (List Hope)
/-- **The check**: every hope of a first attempt is that certified check sums fit, or that a tick is fair. -/
noncomputable def Plans.tailed (S : Programs) (H : Plans) (certs : List TailCert) (tails : Tails) : Bool := ∀ batch : Bool, ∀ d < S.batch.rules.length,
  let ts := (tails batch).getD d []; let plan := H.plan batch false d; let h := Plans.start S batch false
  (∀ t ∈ ts, t.fresh certs h.ids) ∧ KL.tailed (S.cfg batch) (H.owed S batch d) plan H.slots H.size ts plan.acts h
/-- **The count**: the chances, summed over a plan's hopes; the largest of all plans. -/
def Tails.count (tails : Tails) : ℚ≥0 := ((tails false ++ tails true).map tailErr).foldr max 0
end KL
