-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bridge.lean: the system that a schedule's file makes with the branches' functions, and the check that the file's rules imply theirs. -/
import KL.Sparse
import KL.BridgeTape
import KL.Guard
import KL.SpecLayout
namespace KL.Bridge
open _root_.KL.Even Spec Ends FlashProve FlashProve.Compiler VerifiableInference

/-! ## How tensors are read -/
/-- A tensor's entry, with a run of axes for each index. -/
structure Entry where
  n : Nm
  groups : List (List Var)
  body : List Term
variable {p : ℕ}
def read (E : List Entry) (σ : Leaves (ZMod p)) (n : Nm) (l : List ℕ) : ZMod p :=
  (E.find? (·.n = n)).elim 0 fun x => if List.Forall₂ (fun g i => i < volume (tops g)) x.groups l then sumT σ (envAt x.groups.flatten (x.groups.zipWith digits l).flatten) x.body 0 else 0
def tensors (kind : Kind) (laid : List Entry) (w : List ℕ → ZMod p) : Tensors := fun i key l => (read laid (fun _ => w) ⟨kind, i, key⟩ l).valMinAbs
variable [Big p]
/-- Where the word that names the branch lies in the committed rows, and each branch's weights and safeguard. -/
structure Layout where
  word : List Term
  laid : List (List Entry)
def Layout.branch (L : Layout) (w : List ℕ → ZMod p) : ℕ := (sumT (fun _ => w) (fun _ => 0) L.word 0).val
def Layout.at (L : Layout) (kind : Kind) (w s : List ℕ → ZMod p) : Tensors := tensors kind (L.laid.getD (L.branch w) []) s
/-- Public data: all entries, or for each index but the last the place of a 1. -/
inductive Datum | dense (l : Array ℤ) | pick (l : Array ℕ) | digit (a : ByteArray) (low width : ℕ)
def Datum.val (shape : List ℕ) (x : Datum) (l : List ℕ) : ℤ := if In l shape then match x with
  | .dense a => a.getD (flat shape l) 0 | .pick a => if l.getLastD 0 = a.getD (flat shape.dropLast l) 0 then 1 else 0
  | .digit a low width => if l.getLastD 0 = Word.digitOf a low width (flat shape.dropLast l) then 1 else 0 else 0
def Datum.shown (shape : List ℕ) (x : Datum) : Shown := ⟨x.val shape, match shape, x with
  | [n, m], .pick a => some ⟨(n, m, a), fun _ _ => by simp [Datum.val, In, flat, volume, ite_and]⟩ | _, _ => none, match shape, x with
  | [n, m], .digit a low w => if h : 2 ^ w ≤ m + 1 then some ⟨(a, low, w, n), fun i x v y => by simp [Datum.val, In, flat, volume, show i ≤ n from x, Nat.le_of_lt_succ (y.trans_le h)]⟩ else none | _, _ => none⟩
def publicOf (part : KL.Part) (data : List (ℕ × Datum)) : Public :=
  data.foldl (fun P q => let s := (part.data.lookup q.1).getD []; let x := (data.lookup q.1).getD (.dense #[]); P.insert q.1 (x.shown s)) {}
/-- Public tensors that vary with the batch: name, leaf and axes. -/
abbrev Free := List (Nm × ℕ × List Var)
/-- What the files give. -/
structure Files extends Pair where
  (onceData batchData guardData : Public)
  layout : Layout
  (plan frame guardFrame : Bytes)
  free : Free := []
def Files.ownIds (X : Files) : List ℕ := X.batch.own.map (·.1)
/-- Sums on the committed rows with their ranges, such as the form of labels. An entry named tidy has the least (negated from 2 ^ 64 on, or from 2 ^ 128 on) and the most as its layer. -/
def neat (laid : List Entry) : List Said := laid.filterMap fun x =>
  if x.n.kind = .weight ∧ x.n.key = "tidy" ∧ names x.body = [] ∧ ∀ i ∈ ids x.body, i = wts then some (⟨none, [], x.body⟩, (x.n.layer / 2 ^ 128 : ℕ) - (x.n.layer / 2 ^ 64 % 2 ^ 64 : ℕ), (x.n.layer % 2 ^ 64 : ℕ)) else none
def Layout.tidy (L : Layout) : List Said := neat (L.laid.headD [])
def Tidy (l : List Said) (w : List ℕ → ZMod p) : Prop := ∀ q ∈ l, ∀ e, Ok e → ∃ n : ℤ, q.2.1 ≤ n ∧ n ≤ q.2.2 ∧ sumT (fun _ => w) e q.1.terms 0 = n
section
variable (L : Layout) (bs : List Branch) (w s : List ℕ → ZMod p)
/-- **What a yes means**: the committed word names a branch, which speaks of the tensors that it reads. -/
def Branched : Prop := ∃ b ∈ bs[L.branch w]?, b.Format (L.at .weight w w)
def Format : Prop := Branched L bs w ∧ Tidy L.tidy w
def claim (prompt reply : List ℕ) : Prop := ∃ b ∈ bs[L.branch w]?, b.claim (L.at .weight w w) prompt reply
def IsRight (prompt reply : List ℕ) (verdict : ℕ) : Prop := ∃ b ∈ bs[L.branch w]?, b.IsRight (L.at .weight w w) (L.at .guard w s) prompt reply verdict
end
/-- The modes of a batch, with their data, and a client's numbers. -/
structure Modes (p : ℕ) where
  Mode : Type
  describe : Mode → Bytes
  data : Mode → Leaves (ZMod p)
  own : Mode → Request → ℕ → String → List ℕ → ℤ
/-- Of the ground, the domain and the makers of matrices are read. -/
def systemAt (X : Files) (h : X.modulus = p) (G : Ground p) (once guard : Leaves (ZMod p)) (M : Modes p) (Z : Terms) (bs : List Branch) : Guarded p :=
  { X.toPair, G with
    prime := h, Mode := M.Mode, describe := M.describe, frame := X.frame, guardFrame := X.guardFrame, onceData := once, batchData := M.data, guardData := guard
    inputs m prompt reply := let r := request prompt reply; if r.Valid Z then some fun i => Z.leaves X.ownIds (M.own m r i) else none
    unveil _ := Z.unveil X.ownIds, Shaped _ := True, Format := Format X.layout bs, claim _ := claim X.layout bs, IsRight _ := IsRight X.layout bs }
def system (X : Files) (h : X.modulus = p) (G : Ground p) (once batch guard : Leaves (ZMod p)) (Z : Terms) (bs : List Branch) : Guarded p :=
  systemAt X h G once guard ⟨Unit, fun _ => X.plan, fun _ => batch, fun _ => (·.own Z)⟩ Z bs

/-! ## Rules as terms. Tensors are further leaves, from far on. -/
abbrev far : ℕ := 2 ^ 40
structure Names where
  all : Array Nm
  number : Nm → ℕ
def Names.id (N : Names) (n : Nm) : Option ℕ := if N.all[N.number n]? = some n then some (far + N.number n) else none
def affOf : Ix → Aff | .on vs => radix vs | .num n => num n
def above (ts : List Term) : ℕ := ts.foldl (fun n t => t.fs.foldl (fun n f => f.2.foldl (fun n a => a.ms.foldl (fun n m => max n (m.2.name + 1)) n) n) (t.bound.foldl (fun n v => max n (v.name + 1)) n)) 0
def times (A B : List Term) : Option (List Term) :=
  if ∀ a ∈ A, ∀ b ∈ B, (∀ v ∈ b.bound, v ∉ a.vars) ∧ ∀ v ∈ a.bound, v ∉ b.vars then some (A.flatMap fun a => B.map a.inside) else none
def lower (m : ℕ) (N : Names) : Ex → List Term → Option (List Term)
  | .num c, acc => some (⟨c, [], []⟩ :: acc)
  | .leaf n ixs, acc => (N.id n).map fun i => one (.leaf i, ixs.map affOf) :: acc
  | .tie a b, acc => some (one (.tie 0, [a, b]) :: acc)
  | .add a b, acc => (lower m N b acc).bind (lower m N a)
  | .sum v a, acc => (lower m N a []).map fun A => A.map (fun t => ⟨t.coef, v :: t.bound, t.fs⟩) ++ acc
  | .mul (.num c) b, acc => (lower m N b []).map fun B => B.map (fun t => ⟨c * t.coef, t.bound, t.fs⟩) ++ acc
  | .mul a b, acc => (lower m N a []).bind fun A => (lower m N b []).bind fun B => let n := above (A ++ B)
      ((collect m A).mapM (re var ([moved n ·]))).bind fun A => ((collect m B).mapM (re var ([moved (2 * n) ·]))).bind fun B => (times A B).map (· ++ acc)
def entryDef (N : Names) (E : List Entry) (ok : ℕ → Bool) (n : Nm) : Option (ℕ × Eqn) := (N.id n).bind fun i => (E.find? (·.n = n)).bind fun x =>
  if x.groups.flatten.Nodup ∧ (∀ t ∈ x.body, t.free ⊆ x.groups.flatten) ∧ (ids x.body).all ok then some (i, ⟨none, x.groups.map radix, x.body⟩) else none
def allIn : List ℕ → (List ℕ → Bool) → Bool
  | [], f => f []
  | n :: ns, f => (List.range (n + 1)).all fun i => allIn ns fun l => f (i :: l)
def datum (D : Data) (n : Nm) : List ℕ → ℤ := ((D.lookup n).map (·.2)).getD fun _ => 0

def zeroAt (G : Guide) (m : ℕ) (N : Names) (S : Scene) (cond : Option Aff) (ps : List (Var × Aff)) (a : Ex) : List String :=
  match (lower m N a []).bind fun ts => Eqn.sub (subBy ps) ⟨none, [], ts⟩ with | some g => S.zero G m ⟨cond, [], g.terms⟩ | none => ["a rule binds an axis twice"]
/-- Rules that follow from some equations, whatever the leaves are called. Layers share them. -/
structure Block where
  cond : Option Aff
  ps : List (Var × Aff)
  hyps : List Said
  route : Route
  goals : Array Ex
def Block.solid (G : Guide) (m : ℕ) (N : Names) (D : Defs) (b : Block) : Bool := let S := Even.scene G m b.hyps.toArray D [] [] b.route; b.goals.all (zeroAt G m N S b.cond b.ps · = [])
/-- Untrusted: a block, the names of its leaves here, and where its equations are found; and for each rule its copy and number there. -/
structure Copies where
  all : List (ℕ × List (ℕ × ℕ) × List (ℕ ⊕ ℕ)) := []
  places : Array (Option (ℕ × ℕ)) := #[]
def sameEx (N : Names) (r : ℕ → ℕ) : Ex → Ex → Bool
  | .num a, .num b => a = b | .tie a b, .tie c d => a = c ∧ b = d
  | .leaf n x, .leaf k y => (N.id k).any (fun j => N.id n = some (r j)) ∧ x.map affOf = y.map affOf
  | .add a b, .add c d | .mul a b, .mul c d => sameEx N r a c && sameEx N r b d
  | .sum v a, .sum w b => v = w && sameEx N r a b
  | _, _ => false
def asSaid (id : ℕ) (d : Eqn) : Said := (⟨d.cond, [], (equal (.leaf id, d.head) d.terms).terms⟩, 0, 0)
/-- What a branch's scenes in one program share. -/
structure Stage where
  G : Guide
  m : ℕ
  N : Names
  data : Data
  laid : List Entry
  word : List Term
  d : ℕ
  pub : Public
  defs : Defs
  free : Free
  blocks : Array (Option Block) := #[]
  kept : Std.HashSet ℕ := {}
def freeDef (N : Names) (q : Nm × ℕ × List Var) (all : Free) : Option (ℕ × Eqn) := (N.id q.1).bind fun i =>
  if q.1.kind = .data ∧ all.lookup q.1 = some q.2 ∧ q.2.1 < far then some (i, ⟨none, q.2.2.map var, [one (leaf q.2.1 q.2.2)]⟩) else none
def stage (G : Guide) (m : ℕ) (N : Names) (data : Data) (L : Layout) (d : ℕ) (pub : Public) (D : Defs) (defs : List (ℕ × Eqn)) (free : Free) (blocks : List Block) : Stage :=
  let all := data.foldl (fun P q => ((N.id q.1).map (P.insert · (datum data q.1))).getD P) pub
  let D := (D.addAll (publicDefs all defs)).addAll (free.filterMap (freeDef N · free))
  ⟨G, m, N, data, L.laid.getD d [], L.word, d, pub, D, free, (par (fun b => if b.solid G m N D then some b else none) blocks).toArray,
    .ofList (D.toList.flatMap fun q => q.1 :: q.2.flatMap (ids ·.terms))⟩
/-- Untrusted: where the tables and stored tensors lie, and the tensors that are read. -/
structure View where
  cells : List Entry := []
  used : List Nm := []
  own : List (String × List Var) := []
  route : Route := {}
  copies : Copies := {}
namespace Stage
variable (A : Stage)
def based : List String := (parAll (fun q => let f := datum A.data q.1
  need ((q.1.kind = .data ∧ A.free.lookup q.1 = none) ∧ allIn q.2.1 fun l => let x := q.2.2 l; f l = x ∧ 2 * |x| < A.m) fun _ => s!"datum {q.1.key}") A.data).flatten
def laidDef (n : Nm) : Option (ℕ × Eqn) := match n.kind with | .weight => entryDef A.N A.laid (· = wts) n | .guard => entryDef A.N A.laid (· = guardWts) n | _ => none
def ownDef (own : String → ℕ) (q : String × List Var) : Option (ℕ × Eqn) :=
  (A.N.id ⟨.own, 0, q.1⟩).bind fun i => if own q.1 < far then some (i, ⟨none, q.2.map var, [one (leaf (own q.1) q.2)]⟩) else none
def scene (hyps : List Said) (own : String → ℕ) (v : View) : Scene := Even.scene A.G A.m (hyps.filter fun h => (ids h.1.terms).all (· < far)).toArray A.defs
  (v.used.filterMap A.laidDef) ((v.used.filterMap fun n => if n.kind = .cell then entryDef A.N v.cells (· < far) n else none) ++ v.own.filterMap (A.ownDef own)) v.route
def entry (cond : Option Aff) (ps : List (Var × Aff)) (n : Nm) (first : List Aff) (ixs : List Ix) : Option Eqn :=
  (A.N.id n).map fun i => ⟨cond, [], [one (.leaf i, first ++ ixs.map fun x => (affOf x).sub (subBy ps))]⟩
def copied (S : Scene) (cond : Option Aff) (ps : List (Var × Aff)) (c : ℕ × List (ℕ × ℕ) × List (ℕ ⊕ ℕ)) : Option (Block × List (ℕ × ℕ)) := (A.blocks.getD c.1 none).bind fun b =>
  if b.cond = cond ∧ b.ps = ps ∧ (∀ x ∈ c.2.1, ¬ A.kept.contains x.1) ∧ c.2.2.map (Sum.elim (S.hyps[·]?) fun i => (S.defs.getD i []).head?.map (asSaid i)) =
    b.hyps.map fun h => some (⟨h.1.cond, h.1.head, h.1.terms.map (.reid (reidBy c.2.1))⟩, h.2) then some (b, c.2.1) else none
def zeros (S : Scene) (cond : Option Aff) (ps : List (Var × Aff)) (l : List Ex) (C : Copies) : List String := let found := (par (A.copied S cond ps) C.all).toArray
  (par (fun a : Ex × ℕ => if (C.places.getD a.2 none).any fun q => (found.getD q.1 none).any fun c => c.1.goals[q.2]?.any (sameEx A.N (reidBy c.2) a.1) then [] else
    zeroAt A.G A.m A.N S cond ps a.1) l.zipIdx).flatten
/-- The rules hold where the axes take these values. -/
def rules (S : Scene) (cond : Option Aff) (ps : List (Var × Aff)) (R : Rules) (C : Copies) : List String :=
  S.word A.G A.m A.word A.d ++ need (∀ x ∈ ps, x.2.most ≤ x.1.top) (fun _ => "axes") ++ A.zeros S cond ps R.zero C ++
  (par (fun q : Spec.Cell × ℕ => let k : Var := ⟨q.2 - 1, far⟩; match A.entry cond ps q.1.table [var k] q.1.ixs with
    | some g => need (∀ a ∈ cond.toList ++ q.1.ixs.map fun x => (affOf x).sub (subBy ps), k ∉ a.vars) (fun _ => "plane") ++ S.ranged A.G A.m g 0 1 | none => ["name"]) R.bits).flatten ++
  (par (fun q => match A.entry cond ps q.1 [] q.2.1 with
    | some g => need (2 * |q.2.2.1| < A.m ∧ 2 * |q.2.2.2| < A.m) (fun _ => "range") ++ S.ranged A.G A.m g q.2.2.1 q.2.2.2 | none => ["name"]) R.within).flatten
end Stage
/-- Untrusted: a table's branch and number there, its axes in those of the file, and the digits of its place, card, row and lane. -/
structure Seat where
  (d j : ℕ)
  view : View
  ps : List (Var × Aff)
  (place card row lane : List Var)
/-- The cell's planes are all rows of the leaf T, but for some that are 0. -/
def shapeFaults (A : Stage) (S : Scene) (cell : Spec.Cell) (width T top : ℕ) (rows : List Var) (h : Seat) : List String :=
  let cond := tidyA (radix h.place); let gs := [h.place, h.card, h.row, h.lane]; let used := volume (tops h.row)
  match rows, A.entry cond h.ps cell.table [var ⟨width - 1, far⟩] cell.ixs with
    | [c, r, l], some g => need ((0 < width ∧ T < far) ∧ gs.flatten.Nodup ∧ (g.terms.foldl (grow A.G S.defs cond 400) []).map tidy = [tidy (one (.leaf T, gs.map radix))] ∧
        [h.place, h.card, h.lane].map (volume <| tops ·) = [top + 1, c.top + 1, l.top + 1]) (fun _ => "the table's rows") ++
        if r.top < used then [] else S.zero A.G A.m ⟨var ⟨top, 0⟩, [], [one (.leaf T, [var ⟨top, 0⟩, var ⟨c.top, 1⟩, shift used ⟨r.top - used, 2⟩, var ⟨l.top, 3⟩])]⟩
    | _, _ => ["the table's shape"]
def tableFaults (A : Stage) (tb : Tab) (base : List ℕ) (t : Table) (h : Seat) : List String :=
  let mine := t.T :: t.inner; let at' := some (tidyA (radix t.ps))
  let S := A.scene (said A.pub t.rests ++ t.rules.flatMap (saidBy at') ++ t.wholes.map fun w => (⟨at', [], w.1⟩, w.2)) (fun _ => wts) h.view
  need (.format ∈ t.rests.debts ∧ (∀ i ∈ wts :: guardWts :: base ++ t.rests.ids, i ∉ mine) ∧ (∀ q ∈ A.free, q.2.1 ∈ base) ∧
    ∀ x ∈ h.view.cells, x.n ∈ tb.cell.table :: tb.inner ∨ ∀ i ∈ ids x.body, i ∉ mine) (fun _ => "the table's own leaves") ++
  A.rules S (tidyA (radix h.place)) h.ps tb.own h.view.copies ++ shapeFaults A S tb.cell tb.width t.T t.top t.rows h

/-- Untrusted: all hints for one program. -/
structure Hints where
  names : ℕ → Names := fun _ => ⟨#[], fun _ => 0⟩
  data : ℕ → List (ℕ × Eqn) := fun _ => []
  views : ℕ → View := fun _ => {}
  seats : Table → Seat := fun _ => ⟨0, 0, {}, [], [], [], [], []⟩
  blocks : ℕ → List Block := fun _ => []
  lawData : List (ℕ × Eqn) := []
  laws : Law → Route × Option (Spot × ℕ × Var) := fun _ => ({}, none)
def tag (s : String) (l : List String) : List String := l.map (s ++ ": " ++ ·)
variable (G : Guide) (m : ℕ) (L : Layout) (part : KL.Part) (pub : Public) (H : Hints)
def Hints.defs : Defs := Defs.addAll {} (publicDefs pub H.lawData)
/-- A map, times itself. -/
def twice (pub : Public) (free : Free) (L : Law) : Bool := L.gives.debts = [] ∧ L.gives.claims.all fun c => decide (c.pending = [] ∧ names c.terms = []) && match c.terms with
  | ⟨_, _, [(.leaf i, [a, x]), (_, [_, y])]⟩ :: _ => (i ∈ free.map (·.2.1) ∨ pub[i]?.any (·.hot.isSome)) ∧
    (Eqn.opened G m {} ⟨none, [], ⟨-1, [], [(.leaf i, [a, x]), (.leaf i, [a, y])]⟩ :: ⟨1, [], [(.tie 0, [x, y]), (.leaf i, [a, x])]⟩ :: c.terms⟩).terms = []
  | _ => false
/-- A span's depth, from the list of first spans. The layout's own lists have an axis named 2. -/
def deep (free : Free) (L : Law) : Bool := L.gives.debts = [] ∧ L.gives.claims.all fun c => decide (c.pending = [] ∧ names c.terms = []) && free.head?.any fun f => free.any fun d => (c.terms.take 2).any fun
  | ⟨k, _, [(_, [a, y])]⟩ => let n := (d.2.2.getD 1 pos).top; let x : Var := ⟨n, above c.terms⟩; let u : Aff := ⟨a.c, a.ms.filter (¬ n + 1 ∣ ·.1)⟩
    (d.1.key = "layout/depth" ∧ d.2.2.getD 1 pos = ⟨n, 2⟩) ∧ (u.most ≤ n ∧ x ∉ a.vars ++ u.vars ++ y.vars) ∧
      (Eqn.opened G m {} ⟨none, [], ⟨-k, [], [(.leaf d.2.1, [a, y])]⟩ :: ⟨k, [x], [(.tie 0, [u, y.add (var x)]), (.leaf f.2.1, [a, var x])]⟩ :: c.terms⟩).terms = []
  | _ => false
/-- A claim of R defines the leaf on this shape as the sum. -/
def defines (R : Props) (a : ℕ) (shape : List ℕ) (ts : List Term) : Bool := R.claims.any fun c => match c.terms with
  | ⟨_, _, [(.leaf b, args)]⟩ :: _ => b = a ∧ let vs := args.flatMap (·.vars); vs.Nodup ∧ tops vs = shape ∧ c = equal (leaf a vs) ts
  | _ => false
def only (R : Props) (p : Claim → Bool) : Props := ⟨R.claims.filter p, R.debts⟩
def shows (R : Props) (q : Said) : Bool := (q.2.1 ≤ 0 ∧ 0 ≤ q.2.2) ∧ ⟨[], q.1.terms⟩ ∈ R.claims ∨ let ts := q.1.terms.map Term.neg; let own := only R (·.terms.tail = ts)
  R.debts.any fun | .within a s lo hi => q.2 = (lo, hi) ∧ defines own a s q.1.terms | _ => false
@[noinline] def ending (R : Props) (ts : List Term) : Props := only R (·.terms.tail = ts)
@[noinline] def owing (own : Props) (q : Said) : Bool := own.debts.any fun | .within a s lo hi => q.2 = (lo, hi) ∧ defines own a s q.1.terms | _ => false
def showsOnce (R : Props) (q : Said) : Bool := (q.2.1 ≤ 0 ∧ 0 ≤ q.2.2) ∧ ⟨[], q.1.terms⟩ ∈ R.claims ∨ owing (ending R (q.1.terms.map Term.neg)) q
@[csimp] theorem shows_eq : @shows = @showsOnce := rfl
def showsAll (tidy : List Said) (R : Props) : Bool := tidy.isEmpty || let R := only R fun c => (ids c.terms.tail).all (· = wts); (par (shows R) tidy).all id
/-- What the format says of the rows. -/
def tidyLaw (tidy : List Said) (L : Law) : Bool := .format ∈ L.needs.debts ∧ (L.gives.claims.all fun c => tidy.any fun q => q.2 = (0, 0) ∧ c = ⟨[], q.1.terms⟩) ∧ L.gives.debts.all fun
  | .within a s lo hi => let own := only L.needs (ids ·.terms.head?.toList = [a]); tidy.any fun q => q.2 = (lo, hi) ∧ defines own a s q.1.terms
  | .among a s V top => let own := only L.needs (ids ·.terms.head?.toList = [a]); tidy.any fun q => defines own a s q.1.terms ∧ pub[V]?.any fun f => let all := Std.HashSet.ofList ((List.range (top + 1)).map (f [·]))
      (List.range (q.2.2 - q.2.1 + 1).toNat).all fun k => all.contains (q.2.1 + k)
  | _ => false
/-- Public numbers, also with one more, keep a range. -/
def spanLaw (L : Law) : Bool := L.gives.claims = [] ∧ L.gives.debts.all fun
  | .within a [n] lo hi => let keeps (V n : ℕ) := pub[V]?.any fun f => (List.range (n + 1)).all fun k => lo ≤ f [k] ∧ f [k] ≤ hi
    keeps a n ∨ L.needs.claims.any fun c => match c.terms with
      | [⟨_, _, [(_, [⟨_, [(_, v)]⟩])]⟩, ⟨_, [u], [_, (.leaf V, _)]⟩, ⟨x, _, _⟩] => (v.top = n ∧ u.top + 1 = n ∧ lo ≤ -x ∧ -x ≤ hi) ∧ keeps V u.top ∧
        c = equal (leaf a [v]) [⟨1, [u], [(.tie 0, [var v, var u]), leaf V [u]]⟩, one (.tie 0, [var v, num n]) (-x)]
      | _ => false
  | _ => false
def lawsFaults (D : Defs) (free : Free := []) (tidy : List Said := []) : List String :=
  need (∀ i ∈ pub.keys, i ∈ part.book.base ∧ i < far) (fun _ => "data") ++ (par (fun L => if taped L then need (tapeLaw pub m part.laws L) fun _ => "a tape" else if tidyLaw pub tidy L then [] else if spanLaw pub L then [] else if twice G m pub free L then [] else if dataLaw pub m L then [] else if deep G m free L then [] else lawFaults G m pub D L (H.laws L).1 (H.laws L).2) part.laws).flatten
/-- One program against the branches' data, tables and rules. -/
def partFaults (free : Free) (own : String → ℕ) (owns : List ℕ) (bs : List (Data × List Tab × Rules)) : List String :=
  let D := H.defs pub; let stages := parIdx (fun d b => (stage G m (H.names d) b.1 L d pub D (H.data d) free (H.blocks d), b.2)) bs
  lawsFaults G m part pub H D free L.tidy ++ stages.flatMap (·.1.based) ++
  (parIdx (fun d R => match stages[d]? with
    | some (A, _, rules) => tag s!"branch {d}" (need (∀ x ∈ (H.views d).cells, ∀ i ∈ ids x.body, i ∉ owns) (fun _ => "own") ++
        A.rules (A.scene (said pub R) own (H.views d)) none [] rules (H.views d).copies)
    | none => ["no such branch"]) part.rules).flatten ++
  (par (fun t => let h := H.seats t; match stages[h.d]?.bind fun q => q.2.1[h.j]?.map (q.1, ·) with
    | some (A, tb) => tag s!"table {h.view.route.say t.T}" (tableFaults A tb part.book.base t h)
    | none => [s!"table {h.view.route.say t.T} has no Tab"]) part.tables).flatten
/-- **The check**: no fault. -/
def faults (X : Files) (Z : Terms) (bs : List Branch) (once batch guard : Hints) : List String := let m := X.modulus; let own := X.ownIds
  need (m = prime ∧ bs.length < m ∧ (∀ i ∈ ids X.layout.word, i = wts) ∧ (own.Nodup ∧ X.once.rules.all (showsAll X.layout.tidy)) ∧ own.length = Z.keys.length ∧ (∀ i ∈ wts :: guardWts :: X.batch.book.base, i ∉ mask :: own) ∧
    (X.verdicts = 0 ∨ Z.keys[own.idxOf X.told]? = some "verdict") ∧ X.guard.once.tables = [] ∧ ∀ q ∈ X.free, q.1.kind = .data ∧ q.2.1 ∈ X.batch.book.base) (fun _ => "the files' form") ++
  tag "once" (partFaults G m X.layout X.once X.onceData once [] (fun _ => wts) [] (bs.map fun b => (b.onceData, [], b.once))) ++
  partFaults G m X.layout X.batch X.batchData batch X.free (fun key => own.getD (Z.keys.idxOf key) mask) (mask :: own) (bs.map fun b => (b.data, b.tabs, b.rules)) ++
  tag "safeguard" (lawsFaults G m X.guard.once X.guardData guard {})
def beside (f g : Unit → List String) : List String := let a := Task.spawn f .dedicated; let b := g (); a.get ++ b
def faultsAbreast (X : Files) (Z : Terms) (bs : List Branch) (once batch guard : Hints) : List String := let m := X.modulus; let own := X.ownIds
  need (m = prime ∧ bs.length < m ∧ (∀ i ∈ ids X.layout.word, i = wts) ∧ (own.Nodup ∧ X.once.rules.all (showsAll X.layout.tidy)) ∧ own.length = Z.keys.length ∧ (∀ i ∈ wts :: guardWts :: X.batch.book.base, i ∉ mask :: own) ∧
    (X.verdicts = 0 ∨ Z.keys[own.idxOf X.told]? = some "verdict") ∧ X.guard.once.tables = [] ∧ ∀ q ∈ X.free, q.1.kind = .data ∧ q.2.1 ∈ X.batch.book.base) (fun _ => "the files' form") ++
  beside (fun _ => tag "once" (partFaults G m X.layout X.once X.onceData once [] (fun _ => wts) [] (bs.map fun b => (b.onceData, [], b.once)))) (fun _ =>
  partFaults G m X.layout X.batch X.batchData batch X.free (fun key => own.getD (Z.keys.idxOf key) mask) (mask :: own) (bs.map fun b => (b.data, b.tabs, b.rules))) ++
  tag "safeguard" (lawsFaults G m X.guard.once X.guardData guard {})
@[csimp] theorem faults_eq : @faults = @faultsAbreast := by funext; simp only [faults, faultsAbreast, beside, Task.spawn, List.append_assoc]
end KL.Bridge
