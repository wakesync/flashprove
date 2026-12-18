-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunTerm.lean: how leaves are held, and terms evaluated by steps that an untrusted choice names. -/
import KL.RunFind
import KL.MontRun
import KL.ThirdWord
namespace KL.Run
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] [One F] [Loops F] [DecidableEq F]

@[specialize] def steps (lazy : Bool) (hole : Var) : ℕ → Summand F → Summand F
  | 0, q => q
  | fuel + 1, q => match (next lazy q.1 (q.2.mapIdx (Node.seen hole))).findSome? fun gs => (gs ()).findSome? fun g => (Go.apply q.1 q.2 g).map (·, g matches .merge ..) with
    | some (q', more) => steps lazy hole fuel ((if more then chained q'.1 (q'.2.flatMap fun n => [n.x, n.y]) else []).foldl (fun q g => (Go.apply q.1 q.2 g).getD q) q')
    | none => q
def Node.nil (n : Node F) : Bool := match n.k with | .look d => d.isEmpty | _ => false
@[specialize] def plus (acc : Option (Array F)) (d : Array F) : Option (Array F) := some (match acc with | none => d | some a => a.zipWith (· + ·) d)
/-- Adds the table over the hole. No table yet stands for zeros. -/
@[specialize] def finish (hole : Var) (q : Summand F) (acc : Option (Array F)) : Option (Array F) :=
  if q.2.any Node.nil then acc else let e := ending q.1 (q.2.mapIdx (Node.seen hole))
  match tieAt e.1 q.2 with
  | some (out, h, ns) => if h = var hole ∧ hole ∉ out.vars ∧ hole ∉ q.1 ∧ (∀ n ∈ ns, !n.has hole) ∧ e.2.isPerm q.1 then
        let other (_ : Unit) := some (scatter e.2 out ns (match acc with | none => .replicate (hole.top + 1) 0 | some a => a))
        match ns with
        | [⟨.look d, x, _⟩] => if x.same (radix e.2) ∧ out.same x ∧ e.2.Nodup ∧ d.size = hole.top + 1 ∧ volume (tops e.2) = d.size then plus acc d else other ()
        | _ => other ()
      else plus acc (table [hole] q.1 q.2)
  | none => plus acc (table [hole] q.1 q.2)
def above (vs : List Var) : ℕ := vs.foldr (fun v a => max (v.name + 1) a) 0
@[specialize] def addPart (params : List Var) (acc : Option (Array F)) (q : Summand F) : Option (Array F) :=
  if q.2.any Node.nil then acc else if q.1.isEmpty ∧ params.isEmpty then plus acc (table [] [] q.2) else if direct params q then plus acc (table params q.1 q.2) else
  let hole : Var := ⟨volume (tops params) - 1, above (params ++ q.1 ++ q.2.flatMap Node.vars)⟩
  if params.Nodup ∧ ∀ v ∈ params, v ∉ q.1 then finish hole (steps false hole 9999 (params ++ q.1, ⟨.tie 0, (radix params).norm, (var hole).norm⟩ :: q.2)) acc
  else plus acc (table params q.1 q.2)
def chunks {α : Type} (n : ℕ) : ℕ → List α → List (List α)
  | 0, l => [l]
  | fuel + 1, l => if l.length ≤ n then [l] else l.take n :: chunks n fuel (l.drop n)
/-- The table over the parameters of the sum of the parts. -/
@[specialize, irreducible] def lay (params : List Var) (qs : List (Summand F)) : Array F :=
  let all := if shares (volume (tops params)) ((qs.filter (!·.2.any Node.nil)).map (·.1)) || volume (tops params) ≤ 2 ^ 21 && 16 ≤ qs.countP (·.2.any (·.k matches .pow _)) then
      ((chunks (qs.length / 48 + 1) 48 qs).map fun c => Task.spawn (prio := .max) fun _ => c.foldl (addPart params) none).foldl (fun a t => match t.get with | none => a | some d => plus a d) none
    else qs.foldl (addPart params) none
  match all with | none => .replicate (volume (tops params)) 0 | some a => a

def inB : List ℕ → List ℕ → Bool
  | [], [] => true
  | i :: l, n :: ns => i ≤ n && inB l ns
  | _, _ => false
def unflat : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _ :: ns, j => j / volume ns :: unflat ns (j % volume ns)
def flatAff : List ℕ → List Aff → Aff
  | _ :: ns, a :: as => (a.scale (volume ns)).add (flatAff ns as)
  | _, _ => num 0
/-- A leaf as a sum of parts, with its table if someone asks. -/
structure Form (F : Type) [Add F] [Mul F] [Sub F] [Zero F] [One F] [Loops F] [DecidableEq F] where
  params : List Var
  parts : List (Summand F)
  t : Thunk (Task (Array F))
  nodup : params.Nodup
  ok : t.get.get = lay params parts
@[inline] def wordOf (a : Third.Y) (h : ℕ) : Word.W := ⟨a.word h, 0, (UInt64.toNat_lt _).trans (by decide)⟩
def Form.room (f : Form Third.Y) (bits : Bool) : List ℕ := (if bits then [63] else []) ++ (tops f.params ++ [1])
def Form.entry (f : Form Third.Y) (bits : Bool) (j : ℕ) : Word.W := let d := f.t.get.get
  if bits then let n := 2 * d.size; if (d.getD (j % n / 2) 0).word (j % 2) >>> (j / n).toUInt64 &&& 1 = 1 then 1 else 0 else wordOf (d.getD (j / 2) 0) (j % 2)
@[inline] def extWordOf (a : Ef) (h : ℕ) : Word.W := ⟨(a.co h).v, 0, (UInt64.toNat_lt _).trans (by decide)⟩
def Form.word (f : Form Late.X) (j : ℕ) : Word.W := extWordOf (f.t.get.get.getD (j / (extTop + 1)) 0) (j % (extTop + 1))
/-- How a leaf is held. picks is one-hot in its last index; late holds residues, third elements of G as words or bits, ext elements of E. -/
inductive Rep (F : Type) [Add F] [Mul F] [Sub F] [Zero F] [One F] [Loops F] [DecidableEq F]
  | tab (shape : List ℕ) (d : Array F) | bits (shape : List ℕ) (d : ByteArray) | pick (t n : ℕ) (places : Array ℕ) | mat (M : Mat F) | fn (f : List ℕ → F)
  | form (f : Form F) | picks (shape : List ℕ) (places : Array ℕ) | wide (M : Mat F) (bare : F) | vec (shape : List ℕ) (u : Vec F)
  | late (c : Word.Modulus) (f : Form (Word.Mont c)) (e : Word.W = F) | third (f : Form Third.Y) (bits : Bool) (e : Word.W = F)
  | ext (f : Form Late.X) (e : Word.W = F) | spot (i : ℕ)
def Rep.val : Rep F → List ℕ → F
  | .tab shape d, l => if inB l shape then d.getD (flat shape l) 0 else 0
  | .bits shape d, l => if inB l shape then if bitAt d (flat shape l) then 1 else 0 else 0
  | .pick t n places, l => if inB l [t, n] then if l.getD 1 0 = places.getD (l.headD 0) 0 then 1 else 0 else 0
  | .mat M, l => if l.length = 2 then M.f (l.headD 0) (l.getD 1 0) else 0
  | .fn f, l => f l
  | .form f, l => if inB l (tops f.params) then f.t.get.get.getD (flat (tops f.params) l) 0 else 0
  | .picks shape places, l => if inB l shape then if l.getLastD 0 = places.getD (flat shape.dropLast l) 0 then 1 else 0 else 0
  | .wide M z, l => if l = [] then z else M.f (l.headD 0) (l.getD 1 0)
  | .vec shape u, l => if inB l shape then u.get (flat shape l) else 0
  | .late _ f e, l => if inB l (tops f.params) then cast e (f.t.get.get.getD (flat (tops f.params) l) 0).out else 0
  | .third f b e, l => if inB l (f.room b) then cast e (f.entry b (flat (f.room b) l)) else 0
  | .ext f e, l => if inB l (tops f.params ++ [extTop]) then cast e (f.word (flat (tops f.params ++ [extTop]) l)) else 0
  | .spot i, l => if l.headD 0 = i then 1 else 0
/-- Leaves by name, and the coins of a name with the value past their end. -/
structure View (F : Type) [Add F] [Mul F] [Sub F] [Zero F] [One F] [Loops F] [DecidableEq F] where
  rep : ℕ → Rep F
  coin : ℕ × ℕ → Array F × F
def View.σ (s : View F) (id : ℕ) : List ℕ → F := (s.rep id).val
def View.ρ (s : View F) (k : ℕ × ℕ) (j : ℕ) : F := (s.coin k).1.getD j (s.coin k).2

def Rep.node (r : Rep F) (as : List Aff) : Node F :=
  let most := as.map Aff.most
  let any : Node F := ⟨.fn fun j => r.val (unflat most j), flatAff most as, num 0⟩
  match r, as with
  | .tab shape d, _ => if inB most shape then ⟨.look d, flatAff shape as, num 0⟩ else any
  | .bits shape d, _ => if inB most shape then ⟨.bits d, flatAff shape as, num 0⟩ else any
  | .pick t n places, [x, y] => if inB most [t, n] then ⟨.pick places, x, y⟩ else any
  | .form f, _ => if inB most (tops f.params) then ⟨.look f.t.get.get, flatAff (tops f.params) as, num 0⟩ else any
  | .picks shape places, _ => if inB most shape then ⟨.pick places, flatAff shape.dropLast as, as.getLastD (num 0)⟩ else any
  | .wide M _, [x, y] => ⟨.mat M, x, y⟩
  | .vec shape u, _ => if inB most shape then ⟨.vec u, flatAff shape as, num 0⟩ else any
  | .late _ f e, _ => if inB most (tops f.params) then let d := f.t.get.get; ⟨.fn fun j => cast e (d.getD j 0).out, flatAff (tops f.params) as, num 0⟩ else any
  | .mat M, [x, y] => ⟨.mat M, x, y⟩
  | .spot i, [x] => ⟨.tie 0, x, num i⟩
  | .third f b e, _ => if inB most (f.room b) then ⟨.fn fun j => cast e (f.entry b j), flatAff (f.room b) as, num 0⟩ else any
  | .ext f e, _ => if inB most (tops f.params ++ [extTop]) then ⟨.fn fun j => cast e (f.word j), flatAff (tops f.params ++ [extTop]) as, num 0⟩ else any
  | _, _ => any
@[specialize] def View.node (s : View F) : Factor → Node F
  | (.leaf id, as) => (s.rep id).node as
  | (.power id, as) => let r := s.rep id; let most := as.tail.map Aff.most
      ⟨.pow fun j => r.val (unflat most j), as.headD (num 0), flatAff most as.tail⟩
  | (.vec k, as) => let q := s.coin k; let a := as.getD 0 (num 0); ⟨if a.most < q.1.size then .look q.1 else .fn fun j => q.1.getD j q.2, a, num 0⟩
  | (.pow k i, _) => ⟨.look #[power (s.ρ k 0) i], num 0, num 0⟩
  | (.bit k b, as) => ⟨.bit (s.ρ k 0) b, as.getD 0 (num 0), num 0⟩
  | (.tie b, as) => ⟨.tie b, as.getD 0 (num 0), as.getD 1 (num 0)⟩
/-- A part at these arguments, its variables named from n on. -/
def Summand.inst (params : List Var) (as : List Aff) (n : ℕ) (q : Summand F) : Summand F := let new (v : Var) : Var := ⟨v.top, n + q.1.idxOf v⟩
  (q.1.map new, q.2.map (Node.sub fun v => if v ∈ q.1 then var (new v) else as.getD (params.idxOf v) (num 0)))
/-- A product as parts, beside so many parts. -/
@[specialize] def View.expand (s : View F) : List Factor → (n beside : ℕ) → List (Summand F)
  | [], _, _ => [([], [])]
  | f :: fs, n, beside =>
    let plain (_ : Unit) := let m := (s.node f).sub var; (expand s fs n beside).map fun q => (q.1, m :: q.2)
    match f.1 with
    | .leaf id => match s.rep id with
      | .form g => if inB (f.2.map Aff.most) (tops g.params) ∧ opens (volume (tops g.params)) g.parts.length beside then
            let rest := expand s fs (n + (g.parts.map (·.1.length)).foldr max 0) (beside * g.parts.length)
            g.parts.flatMap fun q => let q := q.inst g.params f.2 n; rest.map fun r => (q.1 ++ r.1, q.2 ++ r.2)
          else plain ()
      | _ => plain ()
    | _ => plain ()
variable [IntCast F]
@[specialize] def View.parts (s : View F) (params : List Var) (ts : List Term) : List (Summand F) := ts.flatMap fun t =>
  (s.expand t.fs (above (params ++ t.bound ++ t.vars)) (if t.fs.any fun f => f.1.ids.any (s.rep · matches .mat _ | .wide ..) then 5 else 1)).map fun q => (t.bound ++ q.1, if t.coef = 1 then q.2 else ⟨.look #[IntCast.intCast t.coef], num 0, num 0⟩ :: q.2)
/-- The table over the parameters of the sum of the terms. -/
@[specialize] def View.table (s : View F) (params : List Var) (ts : List Term) : Array F := lay params (s.parts params ts)
/-- The leaf that the terms define. A large one is laid out only if a reader needs that. -/
@[specialize] def View.define (s : View F) (params : List Var) (ts : List Term) : Rep F :=
  if h : params.Nodup ∧ 4096 < volume (tops params) then
    let qs := ((s.parts params ts).map (steps true ⟨0, 0⟩ 9999)).filter (!·.2.any Node.nil)
    .form ⟨params, qs, .mk fun _ => .spawn (prio := .max) fun _ => lay params qs, h.1, rfl⟩
  else .tab (tops params) (s.table params ts)

/-- Leaves by name, and by round the coins of each label with the value past their end. -/
structure Store (F : Type) [Add F] [Mul F] [Sub F] [Zero F] [One F] [Loops F] [DecidableEq F] where
  leaves : List (ℕ × Rep F)
  coins : List (ℕ × Array (Array F) × F)
def Store.rep (s : Store F) (id : ℕ) : Rep F := (s.leaves.lookup id).getD (.fn fun _ => 0)
def Store.coin (s : Store F) (k : ℕ × ℕ) : Array F × F := let q := (s.coins.lookup k.1).getD (#[], 0); (q.1.getD k.2 #[], q.2)
def Store.σ (s : Store F) (id : ℕ) : List ℕ → F := (s.rep id).val
def Store.ρ (s : Store F) (k : ℕ × ℕ) (j : ℕ) : F := (s.coin k).1.getD j (s.coin k).2
def Store.set (s : Store F) (id : ℕ) (r : Rep F) : Store F := ⟨(id, r) :: s.leaves, s.coins⟩

def Store.view (s : Store F) : View F := ⟨s.rep, s.coin⟩
@[specialize] def Store.eval (s : Store F) (params : List Var) (ts : List (Term × List Go)) : Array F := s.view.table params (ts.map (·.1))
end KL.Run
