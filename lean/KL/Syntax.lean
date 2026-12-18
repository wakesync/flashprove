-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Syntax.lean: terms on named axes, claims, rewrites and steps on one claim, and their meaning. -/
import KL.Quicker
set_option linter.unusedSectionVars false
namespace KL
open Finset Function

/-- A variable carries its size: it runs over 0..top. -/
structure Var where
  top : ℕ
  name : ℕ
deriving DecidableEq, Repr
structure Aff where
  c : ℕ
  ms : List (ℕ × Var)
deriving DecidableEq, Repr
/-- A vector of coins: its round and its label. -/
abbrev Name := ℕ × ℕ
inductive Head
  | leaf (id : ℕ) | power (id : ℕ) | vec (k : Name) | pow (k : Name) (i : ℕ) | bit (k : Name) (b : ℕ) | tie (b : ℕ)
deriving DecidableEq, Repr
abbrev Factor := Head × List Aff
instance : DecidableEq Factor := fun a b => withPtrEqDecEq a b fun _ => instDecidableEqProd a b
structure Term where
  coef : ℤ
  bound : List Var
  fs : List Factor
deriving DecidableEq, Repr
instance Term.decEq : DecidableEq Term := fun a b => withPtrEqDecEq a b fun _ => instDecidableEqTerm a b
/-- The terms, summed over 0/1 values of the pending coins, are 0 at all indices and all coins still to come. -/
structure Claim where
  pending : List Name
  terms : List Term
deriving DecidableEq, Repr
instance Claim.decEq : DecidableEq Claim := fun a b => withPtrEqDecEq a b fun _ => instDecidableEqClaim a b

abbrev Env := Var → ℕ
def Aff.val (e : Env) (a : Aff) : ℕ := a.c + (a.ms.map fun m => m.1 * e m.2).sum
def valFrom (e : Env) : List (ℕ × Var) → ℕ → ℕ | [], s => s | m :: ms, s => valFrom e ms (s + m.1 * e m.2)
@[inline] def Aff.valFast (e : Env) (a : Aff) : ℕ := valFrom e a.ms a.c
@[csimp] theorem Aff.val_fast : @Aff.val = @Aff.valFast := by
  funext e ⟨c, ms⟩; simp only [val, valFast]; induction ms generalizing c with | nil => rfl | cons m ms ih => simp [valFrom, ← ih, add_assoc]
def Aff.most (a : Aff) : ℕ := a.val Var.top
def Aff.vars (a : Aff) : List Var := a.ms.map Prod.snd
def Aff.sub (s : Var → Aff) (a : Aff) : Aff := ⟨a.val fun v => (s v).c, a.ms.flatMap fun m => (s m.2).ms.map fun n => (m.1 * n.1, n.2)⟩
@[specialize] def subFrom (s : Var → Aff) (c : ℕ) : List (ℕ × Var) → Aff
  | [] => ⟨c, []⟩
  | m :: ms => let x := s m.2; let y := subFrom s (c + m.1 * x.c) ms
    ⟨y.c, match x.ms with | [n] => (if m.1 = 1 then n else (m.1 * n.1, n.2)) :: y.ms | l => (l.map fun n => (m.1 * n.1, n.2)) ++ y.ms⟩
@[inline] def Aff.subFast (s : Var → Aff) (a : Aff) : Aff := subFrom s a.c a.ms
@[csimp] theorem Aff.sub_fast : @Aff.sub = @Aff.subFast := by
  funext s ⟨c, ms⟩; simp only [sub, subFast, val]
  induction ms generalizing c with
  | nil => rfl
  | cons m ms ih => simp only [subFrom, ← ih, List.map_cons, List.sum_cons, List.flatMap_cons, add_assoc]; split <;> (try split) <;> simp [*]
def Aff.add (a b : Aff) : Aff := ⟨a.c + b.c, a.ms ++ b.ms⟩
def Aff.scale (n : ℕ) (a : Aff) : Aff := ⟨n * a.c, a.ms.map fun m => (n * m.1, m.2)⟩
def Aff.weight (a : Aff) (v : Var) : ℕ := ((a.ms.filter fun m => m.2 = v).map Prod.fst).sum
/-- Equal as affine forms. -/
def Aff.same (a b : Aff) : Bool := a.c = b.c ∧ ∀ v ∈ a.vars ++ b.vars, a.weight v = b.weight v
def Aff.sameFast (a b : Aff) : Bool := a = b || a.c = b.c && (a.vars ++ b.vars).all fun v => a.weight v = b.weight v
@[csimp] theorem Aff.same_fast : @Aff.same = @Aff.sameFast := by
  funext a b; rw [Bool.eq_iff_iff]; by_cases h : a = b <;> simp [same, sameFast, h, or_imp, forall_and]
def var (v : Var) : Aff := ⟨0, [(1, v)]⟩
def num (n : ℕ) : Aff := ⟨n, []⟩
def shift (n : ℕ) (v : Var) : Aff := ⟨n, [(1, v)]⟩
def volume (tops : List ℕ) : ℕ := (tops.map (· + 1)).prod
def tops (vs : List Var) : List ℕ := vs.map Var.top
/-- The number of an index in mixed radix, the last variable lowest. -/
def radix : List Var → Aff
  | [] => num 0
  | v :: vs => ⟨0, (volume (tops vs), v) :: (radix vs).ms⟩
def subBy (ps : List (Var × Aff)) (v : Var) : Aff := (ps.lookup v).getD (var v)
def leaf (id : ℕ) (args : List Var) : Factor := (.leaf id, args.map var)
def coin (k : Name) (i : ℕ := 1) : Factor := (.pow k i, [])
def ones (ks : List Name) : List Factor := ks.map (coin ·)

def Head.ids : Head → List ℕ | .leaf id | .power id => [id] | _ => []
def Head.names : Head → List Name | .vec k | .pow k _ | .bit k _ => [k] | _ => []
def Head.deg (round : ℕ) : Head → ℕ
  | .vec k | .bit k _ => if k.1 = round then 1 else 0 | .pow k i => if k.1 = round then i else 0 | _ => 0
def Head.reid (r : ℕ → ℕ) : Head → Head | .leaf id => .leaf (r id) | .power id => .power (r id) | h => h
def varsOf (fs : List Factor) : List Var := fs.flatMap fun f => f.2.flatMap Aff.vars
def subAll (s : Var → Aff) (fs : List Factor) : List Factor := fs.map fun f => (f.1, f.2.map (Aff.sub s))
def raise (k : Name) (b : ℕ) (a : Aff) (f : Factor) : List Factor :=
  if f = (.tie b, [a, f.2.getD 1 a]) then [(.tie (b + 1), f.2), (.bit k b, [f.2.getD 1 a])] else [f]
def Term.vars (t : Term) : List Var := varsOf t.fs
def Term.free (t : Term) : List Var := t.vars.filter (· ∉ t.bound)
def ids (ts : List Term) : List ℕ := ts.flatMap fun t => t.fs.flatMap (·.1.ids)
def names (ts : List Term) : List Name := ts.flatMap fun t => t.fs.flatMap (·.1.names)
def idsOn : List Factor → List ℕ → List ℕ | [], l => l | (.leaf i, _) :: fs, l | (.power i, _) :: fs, l => i :: idsOn fs l | _ :: fs, l => idsOn fs l
def namesOn : List Factor → List Name → List Name | [], l => l | (.vec k, _) :: fs, l | (.pow k _, _) :: fs, l | (.bit k _, _) :: fs, l => k :: namesOn fs l | _ :: fs, l => namesOn fs l
def idsFast (ts : List Term) : List ℕ := ts.foldr (idsOn ·.fs) []
def namesFast (ts : List Term) : List Name := ts.foldr (namesOn ·.fs) []
@[csimp] theorem ids_fast : @ids = @idsFast := funext fun ts => by
  have e (fs l) : idsOn fs l = fs.flatMap (·.1.ids) ++ l := by induction fs with | nil => rfl | cons f _ ih => obtain ⟨h, _⟩ := f; cases h <;> simp [idsOn, ih, Head.ids]
  induction ts <;> simp_all [ids, idsFast]
@[csimp] theorem names_fast : @names = @namesFast := funext fun ts => by
  have e (fs l) : namesOn fs l = fs.flatMap (·.1.names) ++ l := by induction fs with | nil => rfl | cons f _ ih => obtain ⟨h, _⟩ := f; cases h <;> simp [namesOn, ih, Head.names]
  induction ts <;> simp_all [names, namesFast]
def Term.times (f : Factor) (c : ℤ) (t : Term) : Term := ⟨c * t.coef, t.bound, f :: t.fs⟩
def Term.neg (t : Term) : Term := ⟨-t.coef, t.bound, t.fs⟩
def Term.inside (c t : Term) : Term := ⟨c.coef * t.coef, c.bound ++ t.bound, c.fs ++ t.fs⟩
def Term.reid (r : ℕ → ℕ) (t : Term) : Term := ⟨t.coef, t.bound, t.fs.map fun f => (f.1.reid r, f.2)⟩
def Claim.reid (r : ℕ → ℕ) (c : Claim) : Claim := ⟨c.pending, c.terms.map (Term.reid r)⟩
def moved (n : ℕ) (v : Var) : Var := ⟨v.top, v.name + n⟩
/-- Free variables take affine values; bound ones move out of the way. -/
def Term.inst (ps : List (Var × Aff)) (n : ℕ) (t : Term) : Term :=
  ⟨t.coef, t.bound.map (moved n), subAll (fun u => if u ∈ t.bound then var (moved n u) else subBy ps u) t.fs⟩
def Term.start (k : Name) (t : Term) : Option (ℕ × Aff) → Term
  | none => t.times (coin k) 1
  | some (b, a) => ⟨t.coef, t.bound, (.bit k b, [a]) :: t.fs.flatMap (raise k b a)⟩
def Term.deg (round : ℕ) (t : Term) : ℕ := (t.fs.map (·.1.deg round)).sum
def Claim.deg (round : ℕ) (c : Claim) : ℕ := (c.terms.map (Term.deg round)).foldr max 0
def one (f : Factor) (c : ℤ := 1) : Term := ⟨c, [], [f]⟩
/-- The claim "f = the sum of the terms". -/
def equal (f : Factor) (ts : List Term) : Claim := ⟨[], one f :: ts.map Term.neg⟩

def pull {α : Type} : ℕ → List α → Option (α × List α)
  | _, [] => none
  | 0, x :: l => some (x, l)
  | i + 1, x :: l => (pull i l).map fun p => (p.1, x :: p.2)

/-! ## Rewrites of one term into terms of the same value. Those on a factor read the first, those on a bound variable the last. -/

inductive Rw
  | rename (w : ℕ)
  | copy (a : Aff) (w : Var) (fs : List Factor)
  | order (bound : List Var) (fs : List Factor)
  | split (v1 v2 : Var)
  | cut (v1 v2 : Var)
  | single
  | count
  | untie
  | vanish
  | retie (a b : Aff)
  | digits (base : ℕ) (a1 a2 b1 b2 : Aff)
  | high (m : ℕ) (a1 a2 b1 b2 : Aff)
  | low (m : ℕ) (a1 a2 b1 b2 : Aff)
  | bitOf (m : ℕ) (a1 a2 : Aff)
  | bitAt
  | powers
  | back (t : Term) (r : Rw)

def sameFactors (fs gs : List Factor) : Prop := List.Forall₂ (fun f g : Factor => f.1 = g.1 ∧ List.Forall₂ (fun a b : Aff => a.same b) f.2 g.2) fs gs
def sameAll : List Factor → List Factor → Bool
  | f :: fs, g :: gs => (f = g ∨ f.1 = g.1 ∧ List.Forall₂ (fun a b : Aff => a.same b) f.2 g.2) && sameAll fs gs
  | [], [] => true | _, _ => false
instance (fs gs : List Factor) : Decidable (sameFactors fs gs) := decidable_of_iff (sameAll fs gs) <| by
  unfold sameFactors
  induction fs generalizing gs <;> cases gs <;> simp [sameAll, *]
  rintro - rfl; simp [List.forall₂_same, Aff.same]
instance (fs gs : List Factor) : Decidable (fs.Perm gs) := decidable_of_iff (fs = gs ∨ @List.isPerm _ instBEqOfDecidableEq fs gs) ⟨fun h => h.elim (· ▸ .refl _) (@List.isPerm_iff _ instBEqOfDecidableEq inferInstance ..).1, fun h => .inr ((@List.isPerm_iff _ instBEqOfDecidableEq inferInstance ..).2 h)⟩
instance (v : Var) (t : Term) : Decidable (v ∈ t.vars) := decidable_of_iff (t.fs.any (·.2.any (·.ms.any (·.2 = v)))) <| by simp [Term.vars, varsOf, Aff.vars]
instance (k : Name) (ts : List Term) : Decidable (k ∈ names ts) :=
  decidable_of_iff (ts.any (·.fs.any fun f => match f.1 with | .vec j | .pow j _ | .bit j _ => j.1 = k.1 && j.2 = k.2 | _ => false)) <| by
    simp only [names, List.any_eq_true, List.mem_flatMap]
    exact exists_congr fun t => and_congr_right' (exists_congr fun ⟨f, _⟩ => and_congr_right' (by cases f <;> simp [Head.names, Prod.ext_iff] <;> omega))
def Term.put (t : Term) (v : Var) (vs : List Var) (a : Aff) : Term := ⟨t.coef, t.bound.dropLast ++ vs, subAll (update var v a) t.fs⟩
def parts (base : ℕ) (a a1 a2 : Aff) : Bool := a.same ((a1.scale base).add a2) ∧ a2.most < base

def Rw.apply (t : Term) : Rw → Option (List Term)
  | .rename w => t.bound.getLast?.bind fun v => if ⟨v.top, w⟩ ∉ t.vars then some [t.put v [⟨v.top, w⟩] (var ⟨v.top, w⟩)] else none
  | .copy a w fs => if w ∉ a.vars ∧ a.most ≤ w.top ∧ sameFactors (subAll (update var w a) fs) t.fs
      then some [⟨t.coef, t.bound ++ [w], (.tie 0, [a, var w]) :: fs⟩] else none
  | .order bound fs => if bound.Perm t.bound ∧ bound.Nodup ∧ (fs.Perm t.fs ∨ sameFactors fs t.fs) then some [⟨t.coef, bound, fs⟩] else none
  | .split v1 v2 => t.bound.getLast?.bind fun v => if v.top + 1 = (v1.top + 1) * (v2.top + 1) ∧ v1 ≠ v2 ∧ v1 ∉ t.vars ∧ v2 ∉ t.vars
      then some [t.put v [v1, v2] (radix [v1, v2])] else none
  | .cut v1 v2 => t.bound.getLast?.bind fun v => if v.top = v1.top + 1 + v2.top ∧ v1 ∉ t.vars ∧ v2 ∉ t.vars
      then some [t.put v [v1] (var v1), t.put v [v2] (shift (v1.top + 1) v2)] else none
  | .single => t.bound.getLast?.bind fun v => if v.top = 0 then some [t.put v [] (num 0)] else none
  | .count => t.bound.getLast?.bind fun v => if v ∉ t.vars then some [⟨(v.top + 1) * t.coef, t.bound.dropLast, t.fs⟩] else none
  | .untie => match t.fs with
    | (.tie n, [a, b]) :: fs => if a.same b ∨ (a.most < 2 ^ n ∧ b.most < 2 ^ n) then some [⟨t.coef, t.bound, fs⟩] else none
    | (.pow _ 0, _) :: fs => some [⟨t.coef, t.bound, fs⟩]
    | _ => none
  | .vanish => if t.coef = 0 then some [] else match t.fs with
    | (.tie 0, [a, b]) :: _ => if a.most < b.c ∨ b.most < a.c then some [] else none
    | _ => none
  | .retie a' b' => match t.fs with
    | (.tie 0, [a, b]) :: fs => if (a.add b').same (a'.add b) ∨ (a.add a').same (b'.add b) then some [⟨t.coef, t.bound, (.tie 0, [a', b']) :: fs⟩] else none
    | _ => none
  | .digits base a1 a2 b1 b2 => match t.fs with
    | (.tie 0, [a, b]) :: fs => if parts base a a1 a2 ∧ parts base b b1 b2
        then some [⟨t.coef, t.bound, (.tie 0, [a1, b1]) :: (.tie 0, [a2, b2]) :: fs⟩] else none
    | _ => none
  | .high m a1 a2 b1 b2 => match t.fs with
    | (.tie n, [a, b]) :: fs => if m ≤ n ∧ parts (2 ^ m) a a1 a2 ∧ parts (2 ^ m) b b1 b2 then some [⟨t.coef, t.bound, (.tie (n - m), [a1, b1]) :: fs⟩] else none
    | _ => none
  | .low m a1 a2 b1 b2 => match t.fs with
    | (.tie n, [a, b]) :: fs => if n ≤ m ∧ parts (2 ^ m) a a1 a2 ∧ parts (2 ^ m) b b1 b2
        then some [⟨t.coef, t.bound, (.tie 0, [a1, b1]) :: (.tie n, [a2, b2]) :: fs⟩] else none
    | _ => none
  | .bitOf m a1 a2 => match t.fs with
    | (.bit k b, [a]) :: fs => if parts (2 ^ m) a a1 a2 then some [⟨t.coef, t.bound, (if b < m then (.bit k b, [a2]) else (.bit k (b - m), [a1])) :: fs⟩] else none
    | _ => none
  | .bitAt => match t.fs with
    | (.bit k b, [a]) :: fs => if a.c / 2 ^ b = a.most / 2 ^ b then some (if a.c / 2 ^ b % 2 = 1 then [⟨t.coef, t.bound, coin k :: fs⟩]
        else [⟨t.coef, t.bound, fs⟩, ⟨-t.coef, t.bound, coin k :: fs⟩]) else none
    | (.vec k, [⟨0, []⟩]) :: fs => some [⟨t.coef, t.bound, coin k :: fs⟩]
    | _ => none
  | .powers => match t.fs with
    | (.pow k i, _) :: (.pow k' j, _) :: fs => if k = k' then some [⟨t.coef, t.bound, coin k (i + j) :: fs⟩] else none
    | (.power id, a :: as) :: (.power id', b :: bs) :: fs => if id = id' ∧ as = bs then some [⟨t.coef, t.bound, (.power id, a.add b :: as) :: fs⟩] else none
    | _ => none
  | .back t' r => if r.apply t' = some [t] then some [t'] else none

/-! ## Steps on one claim, beside true claims that it may lean on and claims that are known to be false. -/

inductive Step
  | weigh (vs : List Var) (k : Name)
  | point (v : Var) (ks : List Name)
  | times (k : Name) (a : Option Aff)
  | scale (u : Term)
  | start (k : Name) (how : List (Option (ℕ × Aff)))
  | round (sent : List (ℕ × Term))
  | pad (k : Name) (t : Term)
  | use (h : Claim) (ps : List (Var × Aff)) (n : ℕ) (around : Term)
  | rw (j : ℕ) (r : Rw)
  | collect (j j' : ℕ)
  | both (a b : Step)
/-- These steps keep the claim's value. -/
def Step.even : Step → Bool | .start .. | .pad .. | .use .. | .rw .. | .collect .. | .both .. => true | _ => false

def fresh (now : ℕ) (k : Name) (c : Claim) : Prop := now ≤ k.1 ∧ k ∉ c.pending ∧ k ∉ names c.terms
instance (now : ℕ) (k : Name) (c : Claim) : Decidable (fresh now k c) := by unfold fresh; infer_instance
/-- The terms that a round adds: the sent coefficients, and that of X from the sum at 0 and 1. -/
def roundTerms (k : Name) (sent : List (ℕ × Term)) : List Term :=
  sent.flatMap fun p => [p.2.times (coin k p.1) (-1), p.2.times (coin k) (if p.1 = 0 then 2 else 1)]

def Step.apply (now : ℕ) (beside live : List Claim) (c : Claim) : Step → Option Claim
  | .weigh vs k => if fresh now k c ∧ vs.Nodup ∧ ∀ t ∈ c.terms, ∀ v ∈ vs, v ∉ t.bound
      then some ⟨c.pending, c.terms.map (Term.inside ⟨1, vs, [(.vec k, [radix vs])]⟩)⟩ else none
  | .point v ks => if (∀ k ∈ ks, fresh now k c) ∧ ks.Nodup ∧ v.top < 2 ^ ks.length ∧ ∀ t ∈ c.terms, v ∉ t.bound
      then some ⟨c.pending, c.terms.map (Term.inside ⟨1, [v], ks.mapIdx fun b k => (.bit k b, [var v])⟩)⟩ else none
  | .times k a => if fresh now k c ∧ ∀ t ∈ c.terms, ∀ x ∈ a, ∀ v ∈ x.vars, v ∉ t.bound
      then some ⟨c.pending, c.terms.map (Term.times (a.elim (coin k) fun x => (.vec k, [x])) 1)⟩ else none
  | .scale u => if ⟨[], [u]⟩ ∈ live ∧ (∀ k ∈ names [u], k.1 < now ∧ k ∉ c.pending) ∧ ∀ t ∈ c.terms, ∀ v ∈ u.vars ++ u.bound, v ∉ t.vars ++ t.bound
      then some ⟨c.pending, c.terms.map u.inside⟩ else none
  | .start k how => if k ∉ c.pending ∧ k ∉ names c.terms ∧ how.length = c.terms.length
      then some ⟨c.pending ++ [k], c.terms.zipWith (Term.start k) how⟩ else none
  | .round sent => match c.pending with
    | [] => none
    | k :: rest => if fresh now k ⟨rest, sent.map Prod.snd⟩ then some ⟨rest, c.terms ++ roundTerms k sent⟩ else none
  | .pad k t => if k ∈ c.pending then some ⟨c.pending, t.times (coin k 2) 1 :: t.times (coin k) (-1) :: c.terms⟩ else none
  | .use h ps n around => if h ∈ beside ∧ (h.pending = [] ∧ (∀ k ∈ c.pending, now ≤ k.1) ∨ h.pending = c.pending ∧ ∀ k ∈ c.pending, k ∉ names [around]) ∧
        (∀ p ∈ ps, p.2.most ≤ p.1.top) ∧ (∀ v ∈ around.vars, v.name < n) ∧ ∀ t ∈ h.terms, ∀ u ∈ t.free, ∀ v ∈ (subBy ps u).vars, v.name < n
      then some ⟨c.pending, (h.terms.map fun t => around.inside (t.inst ps n)) ++ c.terms⟩ else none
  | .rw j r => (pull j c.terms).bind fun p => (r.apply p.1).map fun ts => ⟨c.pending, ts ++ p.2⟩
  | .collect j j' => (pull j c.terms).bind fun p => (pull j' p.2).bind fun q =>
      if q.1.bound = p.1.bound ∧ q.1.fs.Perm p.1.fs then some ⟨c.pending,
        if p.1.coef + q.1.coef = 0 then q.2 else ⟨p.1.coef + q.1.coef, p.1.bound, p.1.fs⟩ :: q.2⟩ else none
  | .both a b => if a.even ∧ b.even then (a.apply now beside live c).bind fun c' => b.apply now beside live c' else none

/-- Two claims as one: every term of the second vanishes with a coin that the first does not have. -/
def merge (now : ℕ) (k : Name) (p q : Claim) : Option Claim :=
  if q.pending = p.pending ∧ fresh now k p ∧ ∀ t ∈ q.terms, ∃ f ∈ t.fs, f.1 = .vec k ∨ f.1 = .pow k 1
  then some ⟨p.pending, p.terms ++ q.terms⟩ else none

/-- Coins of past rounds or among the pending, and free variables among the parameters. -/
def closedIn (now : ℕ) (params : List Var) (pend : List Name) (ts : List Term) : Prop :=
  (∀ k ∈ names ts, k.1 < now ∨ k ∈ pend) ∧ ∀ t ∈ ts, t.free ⊆ params
instance (now ps pend ts) : Decidable (closedIn now ps pend ts) := by unfold closedIn; infer_instance
/-- A draw with so many coins a label holds all that the claim reads of this round. -/
def Claim.covered (now : ℕ) (counts : List ℕ) (c : Claim) : Prop := ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ k ∈ f.1.names, k.1 = now →
  (if f.1 = .vec k then (f.2.getD 0 (num 0)).most else 0) < counts.getD k.2 0
instance (now counts) (c : Claim) : Decidable (c.covered now counts) := by unfold Claim.covered; infer_instance

/-! ## Meaning -/

abbrev Leaves (F : Type) := ℕ → List ℕ → F
abbrev Coins (F : Type) := Name → ℕ → F
variable {F : Type} [CommRing F]

def Head.val (σ : Leaves F) (ρ : Coins F) : Head → List ℕ → F
  | .leaf id, xs => σ id xs
  | .power id, xs => σ id xs.tail ^ xs.headD 0
  | .vec k, xs => ρ k (xs.getD 0 0)
  | .pow k i, _ => ρ k 0 ^ i
  | .bit k b, xs => if xs.getD 0 0 / 2 ^ b % 2 = 1 then ρ k 0 else 1 - ρ k 0
  | .tie b, xs => if xs.getD 0 0 / 2 ^ b = xs.getD 1 0 / 2 ^ b then 1 else 0
def sumOver {R : Type} [AddCommMonoid R] : List Var → (Env → R) → Env → R
  | [], f, e => f e
  | v :: vs, f, e => ∑ i ∈ range (v.top + 1), sumOver vs f (update e v i)
def prodF (σ : Leaves F) (ρ : Coins F) (fs : List Factor) (e : Env) : F := (fs.map fun f => f.1.val σ ρ (f.2.map (Aff.val e))).prod
def Term.val (σ : Leaves F) (ρ : Coins F) (e : Env) (t : Term) : F := t.coef * sumOver t.bound (prodF σ ρ t.fs) e
def sumT (σ : Leaves F) (e : Env) (ts : List Term) (ρ : Coins F) : F := (ts.map (Term.val σ ρ e)).sum
def cube : List Name → (Coins F → F) → Coins F → F
  | [], f, ρ => f ρ
  | k :: ks, f, ρ => cube ks f (update ρ k fun _ => 0) + cube ks f (update ρ k fun _ => 1)
def Ok (e : Env) : Prop := ∀ v, e v ≤ v.top
def Ext (now : ℕ) (ρ ρ' : Coins F) : Prop := ∀ k, k.1 < now → ρ' k = ρ k
def Claim.Holds (σ : Leaves F) (ρ : Coins F) (now : ℕ) (c : Claim) : Prop :=
  ∀ e, Ok e → ∀ ρ', Ext now ρ ρ' → cube c.pending (sumT σ e c.terms) ρ' = 0
/-- The indices of a shape, in order. -/
def box : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range (n + 1)).flatMap fun i => (box ns).map (i :: ·)
/-- Every leaf is 0 outside its shape. -/
def clip (shape : List ℕ) (x : List ℕ → F) (l : List ℕ) : F := if List.Forall₂ (· ≤ ·) l shape then x l else 0
def envAt (params : List Var) (xs : List ℕ) : Env := fun v => xs.getD (params.idxOf v) 0
/-- The leaf that a body defines. -/
def bodyVal (σ : Leaves F) (ρ : Coins F) (params : List Var) (pend : List Name) (body : List Term) : List ℕ → F :=
  clip (tops params) fun xs => cube pend (sumT σ (envAt params xs) body) ρ
/-- The coins of a round, by label and place. -/
def drawAt (ρ : Coins F) (now : ℕ) (c : ℕ → ℕ → F) : Coins F := fun k => if k.1 = now then c k.2 else ρ k

end KL
