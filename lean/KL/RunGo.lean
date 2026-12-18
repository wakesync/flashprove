-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunGo.lean: products of factors under sums, and steps that keep their value. -/
import KL.RunCore
import KL.Math
namespace KL
def ins (m : ℕ × Var) : List (ℕ × Var) → List (ℕ × Var)
  | [] => [m]
  | n :: l => if n.2 = m.2 then (n.1 + m.1, n.2) :: l else n :: ins m l
/-- Each variable once, and none that adds nothing. -/
def Aff.norm (a : Aff) : Aff := ⟨a.c, a.ms.foldr (fun m l => if m.1 = 0 ∨ m.2.top = 0 then l else ins m l) []⟩
def weighFrom (v : Var) : List (ℕ × Var) → ℕ | [] => 0 | m :: l => if m.2 = v then m.1 + weighFrom v l else weighFrom v l
def Aff.weightFast (a : Aff) (v : Var) : ℕ := weighFrom v a.ms
@[csimp] theorem Aff.weight_fast : @Aff.weight = @Aff.weightFast := by
  funext ⟨c, ms⟩ v; simp only [weight, weightFast]; induction ms; rfl; rw [weighFrom]; split <;> simp [*]
def Aff.insAll : List (ℕ × Var) → List (ℕ × Var) | [] => [] | m :: l => if m.1 = 0 ∨ m.2.top = 0 then Aff.insAll l else ins m (Aff.insAll l)
def Aff.normFast (a : Aff) : Aff := ⟨a.c, Aff.insAll a.ms⟩
@[csimp] theorem Aff.norm_fast : @Aff.norm = @Aff.normFast := funext fun ⟨c, ms⟩ => congrArg (Aff.mk c) (by induction ms <;> simp_all [Aff.insAll])
namespace Run
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] [One F] [Loops F]

structure Node (F : Type) [Add F] [Mul F] [Zero F] [One F] [Loops F] where
  k : Kind F
  (x y : Aff)
/-- The sum over the variables of the product. -/
abbrev Summand (F : Type) [Add F] [Mul F] [Zero F] [One F] [Loops F] := List Var × List (Node F)
def Node.vars (n : Node F) : List Var := n.x.vars ++ n.y.vars
def Node.has (n : Node F) (v : Var) : Bool := n.x.ms.any (·.2 = v) || n.y.ms.any (·.2 = v)
def Node.sub (s : Var → Aff) (n : Node F) : Node F := ⟨n.k, (n.x.sub s).norm, (n.y.sub s).norm⟩
def Node.put (v : Var) (a : Aff) (n : Node F) : Node F := if n.has v then n.sub fun u => if u = v then a else var u else n
def strides (x y : Aff) : List Var → List (ℕ × ℕ)
  | [] => []
  | v :: vs => (if v ∈ vs then (0, 0) else (x.weight v, y.weight v)) :: strides x y vs
def curs (vs : List Var) (ns : List (Node F)) : List (Cur F) := ns.map fun n => ⟨n.k, n.x.c, n.y.c, strides n.x n.y vs⟩
/-- The table over us of the sums over vs of the product. -/
@[specialize] def table (us vs : List Var) (ns : List (Node F)) (tasks : Bool := false) : Array F :=
  let cs := curs (us ++ vs) ns; let acc := Array.mkEmpty (volume (tops us))
  if tasks then team (tops vs) (tops us) cs acc else fill (tops vs) (tops us) cs acc
/-- Adds the product at each index of vs to the entry out. -/
@[specialize] def scatter (vs : List Var) (out : Aff) (ns : List (Node F)) (acc : Array F) : Array F :=
  strew (tops vs) ((strides out (num 0) vs).map (·.1)) (curs vs ns) out.c 1 acc

/-- A step takes factors out by number, one after the other, and puts others in front. -/
inductive Go
  | sum (js : List ℕ) (us vs : List Var) (tasks : Bool := false)
  | spread (js : List ℕ) (us vs order : List Var)
  | eq (js : List ℕ) (low : ℕ) (x : Aff)
  | via (j : ℕ) (js : List ℕ) (left : Bool) (vs : List Var)
  | bytes (j j' : ℕ) (v : Var) (a g : Aff)
  | tidy
  | vanish (j : ℕ)
  | retie (j d : ℕ) (a b : Aff)
  | digits (j base : ℕ) (a1 a2 b1 b2 : Aff)
  | solve (j : ℕ) (v : Var)
  | narrow (j : ℕ) (v w : Var) (lo : ℕ)
  | split (v v1 v2 : Var)
  | merge (v1 v2 v : Var)
  | peel (j : ℕ) (a b : Aff)
  | factor (j base : ℕ) (a b : Aff)
  | gather (j : ℕ) (v : Var)
  | cut (j base : ℕ) (a b : Aff)
  | join (j j' base : ℕ)
  | index (j : ℕ) (a : Aff) (ms : List (ℕ × Var))
  | tile (j : ℕ) (a b : Aff)
  | fine (j : ℕ)
  | each (j : ℕ) (js : List ℕ) (vs : List Var) (s : Var)
  | pad (j : ℕ) (v w : Var)
deriving Repr
def pulls {α : Type} : List ℕ → List α → Option (List α × List α)
  | [], l => some ([], l)
  | j :: js, l => (pull j l).bind fun p => (pulls js p.2).map fun q => (p.1 :: q.1, q.2)
def eqCoins (low : ℕ) (x : Aff) : List (Node F) → Option (List F)
  | [] => some []
  | ⟨.bit c b, x', _⟩ :: ns => (eqCoins low x ns).bind fun cs => if x' = x ∧ b = low + cs.length then some (c :: cs) else none
  | _ => none
/-- The bound variables but vs, which the other factors don't have. -/
def without (bound vs : List Var) (rest : List (Node F)) : Option (List Var) := let b := bound.filter (· ∉ vs)
  if bound.isPerm (b ++ vs) ∧ ∀ n ∈ rest, ∀ v ∈ vs, !n.has v then some b else none
def covers (vs : List Var) (ns : List (Node F)) : Bool := ∀ n ∈ ns, ∀ v ∈ n.vars, v ∈ vs
def ofTens (t : Tens F) (x : Aff) (ns : List (Node F)) : List (Node F) := match t with
  | .one => ns | .last d => ⟨.look d, x, num 0⟩ :: ns | t => ⟨.tens t, x, num 0⟩ :: ns
/-- A product of a table over the quotient by base and one over the rest, if the sums of rows and columns give it. -/
@[specialize] def Tens.factor [DecidableEq F] (base : ℕ) : Tens F → Option (Tens F × Tens F)
  | .one => some (.one, .one)
  | .last d => let n := d.size / base
      let high := pushAll (fun i => sumFrom (fun j => d.getD (base * i + j) 0) base 0 0) n 0 #[]; let low := pushAll (fun j => sumFrom (fun i => d.getD (base * i + j) 0) n 0 0) base 0 #[]
      if d.size = base * high.size ∧ (List.range d.size).all fun i => d.getD i 0 = high.getD (i / base) 0 * low.getD (i % base) 0 then some (.last high, .last low) else none
  | .step L o a t b => if base ∣ L ∧ base ∣ b then (t.factor base).map fun q => (.step (L / base) o a q.1 (b / base), q.2) else none
/-- No factor, or one at a shift of v. -/
def asTens (v : Var) : List (Node F) → Option (Tens F × ℕ)
  | [] => some (.one, 0)
  | [⟨.look d, ⟨c, [(1, u)]⟩, _⟩] => if u = v then some (.last d, c) else none
  | [⟨.tens t, ⟨c, [(1, u)]⟩, _⟩] => if u = v then some (t, c) else none
  | _ => none
/-- A factor where v is the place that x picks. -/
@[specialize] def Node.gather (places : Array ℕ) (x : Aff) (v : Var) (n : Node F) : Option (Node F) :=
  let here (c d s : ℕ) := c + d * places.getD s 0; let dx := n.x.weight v; let dy := n.y.weight v
  if !n.has v then some n else if covers [v] [n] then some ⟨.look (pushAll (fun s => n.k.at (here n.x.c dx s) (here n.y.c dy s)) (x.most + 1) 0 #[]), x, num 0⟩
  else match n.k with
    | .pow base => if v ∉ n.x.vars ∧ n.y.vars ⊆ [v] then let t := pushAll (fun s => base (here n.y.c dy s)) (x.most + 1) 0 #[]; some ⟨.pow (t.getD · 0), n.x, x⟩ else none
    | .pick other => if v ∉ n.y.vars ∧ n.x.vars ⊆ [v] then some ⟨.pick (pushAll (fun s => other.getD (here n.x.c dx s) 0) (x.most + 1) 0 #[]), x, n.y⟩ else none
    | .look d => some ⟨.via d places dx, (n.x.sub fun u => if u = v then num 0 else var u).norm, x⟩
    | _ => none
/-- All values of a sum of multiples. -/
def offsets : List (ℕ × Var) → Array ℕ
  | [] => #[0]
  | m :: ms => let t := offsets ms; pushAll (fun s => m.1 * (s / t.size) + t.getD (s % t.size) 0) ((m.2.top + 1) * t.size) 0 #[]
def Tens.most : Tens F → ℕ | .one => 0 | .last d => d.size | .step _ o _ t _ => max o.most t.most
@[specialize] def Tens.fine [DecidableEq F] : Tens F → Tens F
  | .step L o a t b => .step L o.fine a t.fine b
  | t => if 64 < t.most then (t.factor 32).elim t fun q => .step 32 q.1 0 q.2 0 else t
def tieAt (j : ℕ) (ns : List (Node F)) : Option (Aff × Aff × List (Node F)) := (pull j ns).bind fun q => match q.1.k with
  | .tie 0 => some (q.1.x, q.1.y, q.2) | _ => none
def tied (a b : Aff) : Node F := ⟨.tie 0, a, b⟩
@[specialize] def Go.apply [DecidableEq F] (bound : List Var) (ns : List (Node F)) : Go → Option (Summand F)
  | .sum js us vs tasks => (pulls js ns).bind fun q => (without bound vs q.2).bind fun b =>
      if covers (us ++ vs) q.1 then some (b, ⟨.look (table us vs q.1 tasks), radix us, num 0⟩ :: q.2) else none
  | .spread js us vs order => (pulls js ns).bind fun q => (without bound vs q.2).bind fun b =>
      if covers order q.1 ∧ order.isPerm (us ++ vs) ∧ order.Nodup then some (b, ⟨.look (scatter order (radix us) q.1 (.replicate (volume (tops us)) 0)), radix us, num 0⟩ :: q.2) else none
  | .eq js low x => (pulls js ns).bind fun q => (eqCoins low x q.1).map fun cs => let t := eqTens cs.length cs
      let t := if x.most < 2 ^ (low + cs.length) then t else .step (2 ^ cs.length) .one 0 t 0
      (bound, ofTens (if low = 0 then t else .step (2 ^ low) t 0 .one 0) x q.2)
  | .via j js left vs => (pulls (j :: js) ns).bind fun q => (without bound vs q.2).bind fun b => match q.1 with
      | ⟨.mat M, x, y⟩ :: w => let a := if left then y else x; let c := if left then x else y
          if covers vs w ∧ c.vars ⊆ vs ∧ (∀ v ∈ a.vars, v ∉ vs) ∧ c.most < M.size left
          then some (b, ⟨.vec (M.times left (scatter vs c w (.replicate (M.size left) 0))), a, num 0⟩ :: q.2) else none
      | _ => none
  | .bytes j j' v a g => (pulls [j, j'] ns).bind fun q => (without bound [v] q.2).bind fun b => match q.1 with
      | [⟨.bits d, x, _⟩, ⟨.look w, z, _⟩] => if v.top = 7 ∧ parts 8 x a (var v) ∧ parts 8 z g (var v) ∧ v ∉ a.vars ∧ v ∉ g.vars ∧ g.most < 65536
          then let half := nibbles w (g.most + 1); some (b, ⟨.byte d (Loops.make (256 * (g.most + 1)) (subset half)), a, g⟩ :: q.2) else none
      | _ => none
  | .tidy => some (bound.filter (·.top ≠ 0), ns.map fun n => ⟨n.k, n.x.norm, n.y.norm⟩)
  | .vanish j => (tieAt j ns).bind fun q => if q.1.most < q.2.1.c ∨ q.2.1.most < q.1.c then some ([], [⟨.look #[], num 0, num 0⟩]) else none
  | .retie j d a b => (tieAt j ns).bind fun q => if 0 < d ∧ (q.1.add (b.scale d)).same (q.2.1.add (a.scale d)) then some (bound, tied a b :: q.2.2) else none
  | .digits j base a1 a2 b1 b2 => (tieAt j ns).bind fun q => if parts base q.1 a1 a2 ∧ parts base q.2.1 b1 b2 then some (bound, tied a1 b1 :: tied a2 b2 :: q.2.2) else none
  | .solve j v => (tieAt j ns).bind fun q => (without (F := F) bound [v] []).bind fun b => let a := if q.1 = var v then q.2.1 else q.1
      if (q.1 = var v ∨ q.2.1 = var v) ∧ v ∉ a.vars ∧ a.most ≤ v.top then some (b, q.2.2.map (Node.put v a)) else none
  | .narrow j v w lo => (tieAt j ns).bind fun q => (without (F := F) bound [v] []).bind fun b =>
      let x := if v ∈ q.1.vars then q.2.1 else q.1; let y := if v ∈ q.1.vars then q.1 else q.2.1; let d := y.weight v
      if lo + w.top ≤ v.top ∧ (∀ n ∈ ns, !n.has w) ∧ (lo = 0 ∨ y.most + d * (lo - 1) < x.c + d * v.top) ∧ (lo + w.top = v.top ∨ x.most < y.c + d * (lo + w.top + 1))
      then some (b ++ [w], ns.map (Node.put v (shift lo w))) else none
  | .split v v1 v2 => (without (F := F) bound [v] []).bind fun b =>
      if v.top + 1 = (v1.top + 1) * (v2.top + 1) ∧ v1 ≠ v2 ∧ ∀ n ∈ ns, !n.has v1 ∧ !n.has v2 then some (b ++ [v1, v2], ns.map (Node.put v (radix [v1, v2]))) else none
  | .merge v1 v2 v => (without (F := F) bound [v1, v2] []).bind fun b => let L := v2.top + 1
      let q := ns.partition fun n => n.x.weight v1 = L * n.x.weight v2 ∧ n.y.weight v1 = L * n.y.weight v2
      let r := q.2.partition (·.has v1)
      (asTens v1 r.1).bind fun o => (asTens v2 r.2).bind fun t =>
        if v.top + 1 = (v1.top + 1) * L ∧ v1 ≠ v2 ∧ ∀ n ∈ ns, !n.has v then some (b ++ [v], ofTens (if q.2.isEmpty then .one else .step L o.1 o.2 t.1 t.2) (var v)
          (q.1.map (Node.sub fun u => if u = v2 then var v else if u = v1 then num 0 else var u))) else none
  | .peel j a b => (pull j ns).bind fun q => match q.1 with
      | ⟨.tens (.step L o c t d), x, _⟩ => if parts L x a b then some (bound, ofTens o ((num c).add a) (ofTens t ((num d).add b) q.2)) else none
      | ⟨.pow base, x, y⟩ => if x.same (a.add b) then some (bound, ⟨.pow base, a, y⟩ :: ⟨.pow base, b, y⟩ :: q.2) else none
      | _ => none
  | .factor j base a b => (pull j ns).bind fun q => match q.1 with
      | ⟨.tens t, x, _⟩ => if parts base x a b then (t.factor base).map fun u => (bound, ofTens u.1 a (ofTens u.2 b q.2)) else none
      | _ => none
  | .gather j v => (pull j ns).bind fun q => (without (F := F) bound [v] []).bind fun b => match q.1 with
      | ⟨.pick places, x, ⟨c, [(1, u)]⟩⟩ => let z : Aff := ⟨0, x.ms⟩; let all := pushAll (fun s => places.getD (x.c + s) 0) (z.most + 1) 0 #[]
          let fits (i : ℕ) : Bool := c ≤ i ∧ i ≤ c + v.top
          if u = v ∧ v ∉ x.vars then (q.2.mapM (Node.gather (all.map (· - c)) z v)).map fun l =>
            (b, if all.all fits then l else ⟨.look (all.map fun i => if fits i then 1 else 0), z, num 0⟩ :: l) else none
      | _ => none
  | .cut j base a b => (pull j ns).bind fun q => match q.1 with
      | ⟨.pick places, x, y⟩ => let z : Aff := ⟨0, x.ms⟩; let part (f : ℕ → ℕ) (w : Aff) : Node F := ⟨.pick (pushAll (fun s => f (places.getD (x.c + s) 0)) (z.most + 1) 0 #[]), z, w⟩
          if parts base y a b then some (bound, part (· / base) a :: part (· % base) b :: q.2) else none
      | _ => none
  | .join j j' base => (pulls [j, j'] ns).bind fun q => match q.1 with
      | [⟨.pick high, x, a⟩, ⟨.pick low, x', b⟩] => let z : Aff := ⟨0, x.ms⟩
          if x'.ms = x.ms ∧ b.most < base then some (bound, ⟨.pick (pushAll (fun s => let l := low.getD (x'.c + s) 0
            base * (if l < base then high.getD (x.c + s) 0 else a.most + 1) + l % base) (z.most + 1) 0 #[]), z, (a.scale base).add b⟩ :: q.2) else none
      | _ => none
  | .index j a ms => (pull j ns).bind fun q => match q.1 with
      | ⟨.look d, x, _⟩ => if x.same (a.add ⟨0, ms⟩) then some (bound, ⟨.via d (offsets ms) 1, a, radix (ms.map (·.2))⟩ :: q.2) else none
      | _ => none
  | .tile j a b => (pull j ns).bind fun q => match q.1 with
      | ⟨.mat M, x, y⟩ => if parts M.tile x a b ∧ y.most < M.size false then some (bound, ⟨.mat M.tiles, a, (b.scale (M.size false)).add y⟩ :: q.2) else none
      | _ => none
  | .fine j => (pull j ns).bind fun q => match q.1 with
      | ⟨.tens t, x, y⟩ => let u := t.fine; if u.most < t.most then some (bound, ⟨.tens u, x, y⟩ :: q.2) else none
      | _ => none
  | .pad j v w => (pull j ns).bind fun q => (without (F := F) bound [v] []).bind fun b => match q.1 with
      | ⟨.look d, x, _⟩ => if x = var v ∧ d.size ≤ v.top + 1 ∧ v.top ≤ w.top ∧ ∀ n ∈ ns, !n.has w then some (b ++ [w], ns.map (Node.put v (var w))) else none
      | _ => none
  | .each j js vs s => (pulls (j :: js) ns).bind fun q => (without bound vs q.2).bind fun b => match q.1 with
      | ⟨.mat M, x, y⟩ :: w => if covers (s :: vs) w ∧ y.vars ⊆ vs ∧ (∀ v ∈ s :: x.vars, v ∉ vs) ∧ y.most < M.size false
          then some (b, ⟨.vecs ((Array.range (s.top + 1)).map fun t => M.times false (scatter vs y (w.map (Node.put s (num t))) (.replicate (M.size false) 0))), x, var s⟩ :: q.2) else none
      | _ => none
end Run
end KL
