-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeTerm.lean: defines as sums of products. -/
import KL.TapeSame
namespace KL.Tape
open KL.Run (inB)

def shifted (n : ℕ) : At →ₗ[ℤ] At := ⟨⟨fun x a => if n ≤ a then x (a - n) else 0, fun _ _ => by ext; simp [ite_add_zero]⟩, fun _ _ => by ext; simp⟩
theorem shifted_at (n x a) : shifted n x a = if n ≤ a then x (a - n) else 0 := rfl
theorem Ix.get_shift (n) (x : Ix) : (x.shift n).get = shifted n x.get := by
  ext a; induction x with | nil => simp [shift] | cons b v r ih => simp only [shift, get, ih, shifted_at]; split_ifs <;> first | rfl | omega
def Body.shift (n : ℕ) : Body → Body | .run m d => .run m (d.shift n) | .list es => .list (es.map fun e => (e.1.shift n, e.2))
theorem Body.all_shift (n) (b : Body) : (b.shift n).all.map (Prod.map Ix.get id) = b.all.map fun e => (shifted n e.1.get, e.2) := by
  cases b <;> simp [shift, all, Ix.get_shift, Ix.add_get, -zsmul_eq_mul, -natCast_zsmul]
def Fac.shift (n : ℕ) (f : Fac) : Fac := if n = 0 then f else ⟨f.body.shift n, f.size, f.lo.shift n, f.hi.shift n, f.step.shift n, fun e m a => by
  obtain ⟨x, k, u⟩ := List.mem_map.1 (f.body.all_shift n ▸ List.mem_map_of_mem m)
  simp only [Ix.get_shift, show e.1.get = _ from (Prod.mk.inj u).1.symm, shifted_at]; split; exacts [f.ok x k _, by simp]⟩
def Mono.width (p : Mono) : ℕ := p.fs.foldl (fun w f => max w (max f.lo.width f.hi.width)) (max p.off.width p.win.width)
def unit : Mono := ⟨.const 1, .const 1, .nil, .nil, []⟩
/-- Products on the first axes, read where the forms point. -/
structure Read where
  ps : List Mono
  width : ℕ
  args : List (Ix × Aff)
def Read.of (ps : List Mono) (as : List Aff) : Read := ⟨ps, ps.foldl (max · ·.width) as.length, as.mapIdx fun i a => (.one i, a)⟩
def Read.scalar (x : Ex) : Read := ⟨[{ unit with scale := x }], 0, []⟩
variable (S : Alg)
/-- A deep scale is multiplied last. -/
def deeper (s x y : Ex) : Ex × Ex := if 40 < x.deep ∧ s.deep < x.deep then (x, s.prod S y) else (s.prod S x, y)
def Read.mul (b a : Read) : Read := let n := a.width
  ⟨b.ps.flatMap fun q => let s := q.scale.prod S q.extra; let off := q.off.shift n; let win := q.win.shift n; let fs := q.fs.map (·.shift n)
    a.ps.map fun p => let c := deeper S s p.scale p.extra; ⟨c.1, c.2, p.off.add 1 off, p.win.add 1 win, fs ++ p.fs⟩, n + b.width, b.args.map (fun q => (q.1.shift n, q.2)) ++ a.args⟩
def Read.mulAbreast (b a : Read) : Read := { Read.mul S { b with ps := [] } a with ps := halves (fun l => (Read.mul S.copy { b with ps := l } a).ps) (· ++ ·) 4 7 b.ps }
@[csimp] theorem Read.mul_eq : @mul = @mulAbreast := by funext S b a; rw [mulAbreast, S.copy_eq, halves_eq fun _ _ => by simp only [mul, List.flatMap_append]]; rfl
/-- The entries of a table within reach of the forms. -/
def grid (f : List ℕ → Ix × Ex) : List Aff → ℕ → Entries
  | a :: as, axis => (List.range' a.c (a.most + 1 - a.c)).flatMap fun i => (grid (f <| i :: ·) as (axis + 1)).map fun e => (.put axis i e.1, e.2)
  | [], _ => [f []]
/-- For each of n bits from b on, a weight for 0 and one for 1, or none. -/
def digits (w : ℕ → Option (Ex × Ex)) : (n b : ℕ) → Mono → Mono
  | 0, _, p => p
  | n + 1, b, p => (digits w n (b + 1) p).times S (match w b with | none => .run 2 (.one 0 (2 ^ b)) | some q => .list [(.nil, q.1), (.one 0 (2 ^ b), q.2)])
def squares : ℕ → Ex → List Ex | 0, _ => [] | n + 1, x => x :: squares n (x.prod S x)
inductive Held | table (f : List ℕ → Ex) | picks (places : Array ℕ) | sum (ps : List Mono)
/-- Leaves with their shapes, the place and number of a name's coins among the inputs, and powers to one high exponent. -/
structure Scene where
  leaf : ℕ → Option (Option (List ℕ) × Held)
  coin : Name → Option (ℕ × ℕ)
  high : ℕ
  highCoin : Name → Option ℕ
  highLeaf : ℕ → Option (List Name)
variable (find : ∀ room ps, Same S room ps) (s : Scene)
def Scene.read (id : ℕ) (as : List Aff) : Option Read := (s.leaf id).bind fun q => if q.1.all (inB (as.map Aff.most)) then Option.map (.of · as) (match q.2, as with
    | .table f, _ => some [unit.times S (.list (grid (.nil, f ·) as 0))]
    | .picks places, [a, _] => some [unit.times S (.list (grid (fun l => (.one 1 (places.getD (l.headD 0) 0), .const 1)) [a] 0))]
    | .sum ps, _ => some ps
    | _, _ => none) else none
/-- The sum over these variables. -/
def Read.close (r : Read) (vs : List Var) : List Mono := let along (f : Aff → ℕ) := r.args.foldl (fun d q => d.add (-f q.2) q.1) Ix.nil
  let runs := vs.map fun v => Body.run (v.top + 1) (along (·.weight v)); let off := along (·.c)
  r.ps.map fun p => runs.foldr (fun b q => q.times S b) { p with off := p.off.add 1 off }
def Read.closeAbreast (r : Read) (vs : List Var) : List Mono := halves (Read.close S { r with ps := · } vs) (· ++ ·) 16 6 r.ps
@[csimp] theorem Read.close_eq : @close = @closeAbreast := by funext S r vs; exact (halves_eq (fun _ _ => List.map_append) ..).symm
def number (ps : List Mono) : Option Ex := (ps.mapM fun p : Mono => if p.fs.isEmpty ∧ p.off = .nil ∧ p.win = .nil then some (p.scale.prod S p.extra) else none).map (total S 8)
def Scene.first (k : Name) : Option Ex := (s.coin k).bind fun q => if 0 < q.2 then some (S.input q.1) else none
def place : List ℕ → ℕ → Ix | [], _ => .nil | i :: l, a => .put a i (place l (a + 1))
def Scene.factor : Factor → Option Read
  | (.leaf id, as) => (s.read S id as).map fun r => if as = [] ∧ 1 < r.ps.length then (number S (r.close S [])).elim r .scalar else r
  | (.vec k, [a]) => (s.coin k).bind fun q => if a.most < q.2 then some (.of [unit.times S (.list (grid (fun l => (.nil, S.input (q.1 + l.headD 0))) [a] 0))] [a]) else none
  | (.pow k i, _) => if i = s.high then (s.highCoin k).map (.scalar <| S.input ·) else (s.first S k).map (.scalar <| raised S · i)
  | (.tie 0, [a, b]) => some ⟨[unit], 1, [(.one 0, a), (.one 0 (-1), b)]⟩
  | (.power id, a :: as) => if a = num s.high ∧ as = [] then ((s.highLeaf id).bind (·.mapM s.highCoin)).map fun l => .scalar (l.foldr (S.input · |>.prod S ·) (.const 1)) else
      let n := a.most.log2 + 1
      ((box (as.map Aff.most)).mapM fun l => ((s.read S id (l.map num)).bind fun r => number S (find .nil (r.close S [])).1).map fun x =>
        let w := squares S n x; digits S (w[·]?.map (.const 1, ·)) n 0 { unit with off := place l 1 }).map (.of · (a :: as))
  | _ => none
def bitOf (a : Aff) : Factor → Option (Name × ℕ) | (.bit k b, [a']) => if a' = a then some (k, b) else none | _ => none
/-- Bits of one form are read together. -/
def Scene.factors : ℕ → List Factor → Read → Option Read
  | _, [], r => some r
  | 0, _, _ => none
  | fuel + 1, f :: fs, r => match f with
    | (.bit k b, [a]) => (((k, b) :: fs.filterMap (bitOf a)).mapM fun q : Name × ℕ => (s.first S q.1).map (q.2, ·)).bind fun l =>
        let w (i : ℕ) := l.foldr (init := none) fun q o => if q.1 = i then let u := o.getD (.const 1, .const 1); some (((Ex.const 1).less S q.2).prod S u.1, q.2.prod S u.2) else o
        factors fuel (fs.filter (bitOf a · = none)) ((Read.of [digits S w (l.foldl (max · <| ·.1 + 1) (a.most.log2 + 1)) 0 unit] [a]).mul S r)
    | f => (s.factor S find f).bind fun x => factors fuel fs (x.mul S r)
def Scene.term (params : List Var) (t : Term) : Option (List Mono) := let vs := params ++ t.bound
  if vs.Nodup ∧ t.vars ⊆ vs then (s.factors S find t.fs.length t.fs.reverse ⟨[unit], params.length, params.mapIdx fun i v => (.one i (-1), var v)⟩).map fun r =>
    ((Read.scalar (S.int t.coef)).mul S r).close S vs else none
/-- A number that is only added on stays a list, so that a long chain of sums becomes one flat sum. -/
def Scene.passed : List Var → Term → Option (List Mono)
  | [], ⟨1, [], [(.leaf id, [])]⟩ => match s.leaf id with | some (some [], .sum ps) => some ps | _ => none
  | _, _ => none
/-- The leaf that the terms define. -/
def Scene.define (params : List Var) (ts : List Term) : Option (List Mono) := ((ts.filter (s.passed params · |>.isNone)).mapM (s.term S find params)).map fun l =>
  (find (place (tops params) 0) l.flatten).1 ++ (ts.filterMap (s.passed params)).flatten
/-- The terms that aren't passed on. -/
def Scene.fresh (params : List Var) (ts : List Term) : Option (List Mono) :=
  (halves (·.mapM (s.term S find params)) (fun x y => x.bind fun a => y.map (a ++ ·)) 2 5 ts).map fun l => (find (place (tops params) 0) l.flatten).1
/-- The same leaf, from a guess of these terms. -/
def Scene.finish (params : List Var) (ts rest : List Term) (x : Option (List Mono)) : Option (List Mono) := let own := ts.filter (s.passed params · |>.isNone)
  (if own = rest then x else s.fresh S find params own).map (· ++ (ts.filterMap (s.passed params)).flatten)
theorem Scene.finish_eq (params ts rest) : s.finish S find params ts rest (s.fresh S find params rest) = s.define S find params ts := by
  have : (if ts.filter (s.passed params · |>.isNone) = rest then s.fresh S find params rest else s.fresh S find params (ts.filter (s.passed params · |>.isNone))) = _ := ite_eq_right_iff.2 fun e => e ▸ rfl
  rw [finish, this, fresh, halves_eq fun a b => by rw [List.mapM_append]; cases a.mapM (s.term S find params) <;> cases b.mapM (s.term S find params) <;> rfl, Option.map_map]; rfl
end KL.Tape
