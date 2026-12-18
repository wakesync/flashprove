-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a function declares, as a list of events, and what it means that these are the rules of a branch (KL.Spec). -/
import Dyadic.Site
import Dyadic.Shape
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec
variable [Setting]

/-- Tables and weights of the text beside the tensors of the rules. An honest prover keeps tighter bounds on whole tensors. -/
structure Both where
  (θ : Tabs F) (W : Spec.World) (honest : Bool)
  /-- The sites that the log has. -/
  lodged : Bfloat.Site.V → Prop := ⊤
/-- The world has long tensors too, so it isn't small. -/
structure Based (D : Data) (W : Spec.World) : Prop where
  data : ∀ q ∈ D, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → W q.1 l = q.2.2 l
/-- The tensor has these values at matching indices. -/
def Is (x : Both) (D : Dict) (a : Tensor.V) (g : Env → ℤ) : Prop := a.Good ∧ ∀ η e, Match D η e → a.val x.θ η = g e
def Equals (x : Both) (D : Dict) (a : Tensor.V) (g : Env → ℚ) : Prop := a.Good ∧ ∀ η e, Match D η e → a.rat x.θ η = g e
/-- The values are those of the long tensor n, which counts 2 ^ -point. -/
def Long (x : Both) (n : Nm) (groups : List Axes) (point : ℕ) (f : Tabs F → Place → ℚ) : Prop :=
  ∀ η, InRange η → f x.θ η = x.W n (groups.map (index · η)) / 2 ^ point
/-- The tensor is the one named n, with an index for each group of axes. -/
def Called (x : Both) (n : Nm) (groups : List Axes) (a : Tensor.V) : Prop :=
  ∀ η, InRange η → a.val x.θ η = x.W n (groups.map (index · η))
def Spread (x : Both) (n : Nm) (groups : List Axes) (t : Grid.V) : Prop :=
  ∀ η, InRange η → ∀ k < t.table.width, t.at x.θ η k = x.W n (k :: groups.map (index · η))
/-- The entry of the table is the cell's. -/
def Sits (x : Both) (D : Dict) (t : Grid.V) (c : Spec.Cell) : Prop :=
  t.Good ∧ ∀ η e, Match D η e → ∀ k < t.table.width, t.at x.θ η k = c.bits x.W e k
/-- The groups have the axes, but for some with a single index. -/
def Covers (groups : List Axes) (axes : Axes) : Prop :=
  groups.flatten.Nodup ∧ groups.flatten ⊆ axes ∧ ∀ a ∈ axes, a.size ≠ 1 → a ∈ groups.flatten
/-- The names of committed tensors in the rules. -/
class Booked where
  (has float : String → Nm → List Axes → Prop)

inductive Event
  | table (t : Grid.V) (n : Nm) (groups : List Axes)
  | kept (a : Atom.V) (n : Nm) (groups : List Axes)
  | weight (w : Atom.V)
  | entry (t : Grid.V) (products : List (Tensor.V × Tensor.V))
  | own (t : Grid.V) (a : Tensor.V)
  | whole (t : Grid.V) (a : Atom.V) (bits : ℕ)
  | rule (a : Tensor.V)
  /-- The list of clamps before and after. -/
  | clamps (old new : List (ℕ × List Tensor.V))
  | chunks (t : Grid.V) (keeps : Bool)
  | last (ts : List Grid.V)
  | hashed (among : Grid.V → Bool) (tables : List Table.V)
  | spent (weights : List Atom.V)
  | taken (closing : List Ruled.V) (due : List Tensor.V)
  | seen (r : Relation.V)
  | long (f : Tabs F → Place → ℚ) (n : Nm) (groups : List Axes) (point : ℕ) (axes : Axes)
  | coded (t : Grid.V) (forms : List Form)
  | exact (a : Tensor.V)
  | site (x : Bfloat.Site.V)
  | named (a : Atom.V)
  /-- The exact constraints that a stage takes, and the sites that it checks. -/
  | batched (due : List Tensor.V) (sites : List Bfloat.Site.V)
abbrev Log := List Event
def changed (r : Relation.V) (t : Grid.V) (f : Ruled.V → Ruled.V) (r' : Relation.V) : Prop :=
  (∃ y ∈ r.tables, Grid.frame.V y.toGrid = Grid.frame.V t) ∧
    r' = { r with tables := r.tables.map fun y => if y.toGrid.table.id = t.table.id then f y else y }
def onTable (f : Table.V → Table.V) (y : Ruled.V) : Ruled.V := { y with toGrid := { y.toGrid with table := f y.toGrid.table } }
/-- An integer form of the table with the value of a. -/
def FormOf (t : Grid.V) (a : Tensor.V) (f : Form) : Prop :=
  (∃ u, Tensor.form?.V (Grid.form.V t 0 0 + a) = some (u, f)) ∧ f.const.den = 1 ∧ ∀ q ∈ f.coefs, q.2.den = 1
def Slight (q : ℚ) : Prop := Bf16.Grid 133 q ∧ |q| ≤ 2 ^ 128
namespace Event
/-- How the state changes while the count goesD from n to n'. -/
def Step (r : Relation.V) (n : ℕ) (r' : Relation.V) (n' : ℕ) : Event → Prop
  | table t .. => (n ≤ t.table.id ∧ t.table.id < n') ∧ (t.Good ∧ t.table.rules = []) ∧
      r' = { r with tables := r.tables ++ [⟨t, [], [], []⟩], unhashed := r.unhashed ++ if t.table.hashed then [t] else [] }
  | kept a .. => (Proper a.axes ∧ ∀ i ∈ a.reads, i < n') ∧ r' = r
  | weight w => w ∈ r.weights ∧ r' = r
  | entry t products => ∃ rule : EntryRule, List.Forall₂ (fun p q => FormOf t p.1 q.1 ∧ FormOf t p.2 q.2) products rule ∧
      changed r t (onTable fun y => { y with rules := (y.rules ++ [rule]).sortBy (·.length ≤ ·.length) }) r'
  | own t a => changed r t (fun y => { y with rules := y.rules ++ [a] }) r'
  | whole t a bits => changed r t (fun y => { y with wholes := y.wholes ++ [(a, bits)] }) r'
  | rule a => ∃ ids, r' = { r with rules := r.rules.push (Tensor.on.V a (Tensor.sized.V a true), ids) }
  | clamps old new => old = r.clamps ∧ r' = { r with clamps := new }
  | chunks t keeps => changed r t (onTable ({ · with keepsChunks := keeps })) r'
  | last ts => r' = { r with unhashed := r.unhashed.filter (·.table.id ∉ ts.map (·.table.id)) ++ ts }
  | hashed among tables => r' = { r with unhashed := r.unhashed.filter (!among ·) } ∧ tables =
      (r.unhashed.filter among).filterMap fun t => (r.tables.find? (·.toGrid.table.id = t.table.id)).map (·.toGrid.table)
  | spent ws => r' = { r with weights := r.weights.filter (·.name ∉ ws.map (·.name)) }
  | taken closing due => ∃ ids : List ℕ, ∃ p : Tensor.V × List ℕ → Bool, (ids.Nodup ∧ closing.length = ids.length) ∧
      closing = ids.filterMap (fun id => r.tables.find? (·.toGrid.table.id = id)) ∧ due = (r.rules.toList.filter p).map (·.1) ∧
      r' = { r with tables := r.tables.filter (·.toGrid.table.id ∉ ids), rules := r.rules.filter (!p ·) }
  | seen s => s = r ∧ r' = r
  | long f _ _ _ A => (Proper A ∧ ∀ θ η ξ, (∀ v ∈ A, η v = ξ v) → f θ η = f θ ξ) ∧ r' = r
  | coded t forms => changed r t (onTable ({ · with coded := forms })) r'
  | exact _ | site _ | named _ | batched .. => True ∧ r' = r
variable (x : Both)
def name : Event → Option Nm | table _ n _ | kept _ n _ | long _ n .. => some n | _ => none
def Laid : Event → Prop
  | table t _ g => Covers g (Grid.axes.V t) 
  | kept a n g => Covers g a.axes ∧ n.key ∈ ["noise#stored", "safeguard/steps"] | long _ n g _ A => Covers g A ∧ n.kind = .long | _ => True
def Given [Booked] : Event → Prop
  | table t n g => Spread x n g t 
  | site y => x.lodged y
  | weight w => (∀ n g, Booked.has w.name n g → Called x n g w) ∧ ∀ n g, Booked.float w.name n g → Long x n g 133 (w : Tensor.V).rat
  | _ => True
def Kept : Event → Prop | kept a n g => Called x n g a | long f n g k _ => Long x n g k f | _ => True
/-- A world can hold it, and sums lie on their grids. -/
def Whole : Event → Prop
  | kept a .. => ∀ η, InRange η → ∃ z : ℤ, (a : Tensor.V).val x.θ η = z
  | long f _ _ k _ => ∀ η, InRange η → Bf16.Grid k (f x.θ η)
  | site y => ∀ η, InRange η → y.Gridded x.θ η
  | _ => True
def Good : Event → Prop
  | kept a .. | whole _ a _ => (a : Tensor.V).Good
  | named a => (a : Tensor.V).Good ∧ a.carried ∧ ∃ b, a.kind = .named b
  | own _ a | rule a | exact a => a.Good | site y => y.Good ∧ y.table.Good ∧ y.entry ∈ Bf16.entries
  | entry t l => t.Good ∧ ∀ p ∈ l, p.1.Good ∧ p.2.Good | _ => True
/-- What it asks at these indices. -/
def At (η : Place) : Event → Prop
  | table t .. => ∀ k < t.table.width, Bit (t.at x.θ η k)
  | entry _ l => Vanishes (l.map fun p => p.1.val x.θ η * p.2.val x.θ η).sum
  | own _ a | rule a => Vanishes (a.val x.θ η)
  | exact a => a.val x.θ η = 0
  | site y => y.At x.θ x.honest η
  | named a => x.honest → Slight ((a : Tensor.V).rat x.θ η)
  | _ => True
def owner : Event → Option ℕ | table t .. | entry t _ | own t _ | whole t .. => some t.table.id | _ => none
def Holds (v : Event) : Prop := v.Kept x ∧ ∀ η, InRange η → v.At x η
end Event
inductive Steps : Relation.V → ℕ → Log → Relation.V → ℕ → Prop
  | nil {r n n'} : n ≤ n' → Steps r n [] r n'
  | cons {r n v s m l r' n'} : n ≤ m → v.Step r n s m → Steps s m l r' n' → Steps r n (v :: l) r' n'

variable [Booked] {α β : Type}
def Shaped (r : Relation.V) : Prop := ∀ w ∈ r.weights, (w : Tensor.V).Good ∧ ∀ n g, Booked.has w.name n g ∨ Booked.float w.name n g → w.axes = g.flatten
abbrev RV := StateT Relation.V V
/-- **m declares a log that meets Q.** -/
def Does (m : RV α) (Q : α → Log → Prop) : Prop :=
  ∀ r n, Shaped r → Gives (m r) n fun y n' => ∃ l, Steps r n l y.2 n' ∧ Q y.1 l
abbrev Known := Both → Prop
/-- What is known once these tables and stored tensors have their names. -/
def Known.after (H : Known) (l : Log) : Known := fun x => H x ∧ (∀ v ∈ l, v.Given x) ∧ ∀ v ∈ l, v.Kept x
/-- Prescribed tables have sites, and no tabs. -/
def Owns (H : Known) (tabs : List Tab) (t : Grid.V) (n : Nm) (g : List Axes) (l : Log) : Prop := True
def Prescribed (H : Known) (tabs : List Tab) : Log → Prop
  | [] => True
  | v :: l => (∀ x, H x → v.Whole x) ∧ Prescribed (fun x => H x ∧ v.Kept x) tabs l
/-- **The log means the rules R**, names these tensors, and its prescribed tables are among the tabs. -/
structure Says (H : Known) (l : Log) (names : List Nm) (R : Known) (tabs : List Tab) : Prop where
  names : (l.filterMap (·.name)).Perm names
  laid : ∀ v ∈ l, v.Laid
  good : ∀ x, H.after l x → ∀ v ∈ l, v.Good
  all : ∀ x, H x → (∀ v ∈ l, v.Given x) → ((∀ v ∈ l, v.Holds x) ↔ R x)
  one : Prescribed (fun x => H x ∧ ∀ v ∈ l, v.Given x) tabs l
/-- The rules, and for an honest prover the promised bounds. -/
def Rules.known (R : Rules) (promised : Rules := {}) : Known := fun x => R.Hold x.W ∧ (x.honest → promised.Hold x.W)
/-- The log puts these ahead of the list of clamps, and plans no stage. -/
def Clamps : Log → List (ℕ × List Tensor.V) → Prop
  | [], c => c = []
  | .clamps old new :: l, c => ∃ a b, new = a ++ old ∧ Clamps l b ∧ c = b ++ a
  | .hashed .. :: _, _ | .taken .. :: _, _ | .spent _ :: _, _ | .exact _ :: _, _ | .site _ :: _, _ | .named _ :: _, _ | .batched .. :: _, _ => False
  | _ :: l, c => Clamps l c

/-! ## With exact constraints and sites -/
abbrev XV := StateT Bfloat.Sites.V RV
def Event.Alters (s s' : Bfloat.Sites.V) (v : Event) : Prop :=
  (match v with
    | .exact a => s'.exact.toList = s.exact.toList ++ [a] 
    | .batched due sites => (due ++ s'.exact.toList).Perm s.exact.toList ∧ sites ⊆ s.all
    | _ => s'.exact = s.exact) ∧ s'.all = (match v with | .site y => [y] | _ => []) ++ s.all ∧
  s'.named = (match v with | .named a => [a] | _ => []) ++ s.named ∧ s'.copies = s.copies
inductive Alters : Bfloat.Sites.V → Log → Bfloat.Sites.V → Prop
  | nil {s s'} : (Event.last []).Alters s s' → Alters s [] s'
  | cons {s v u l s'} : v.Alters s u → Alters u l s' → Alters s (v :: l) s'
/-- Numbers that were placed before have their values. -/
def Cached (s : Bfloat.Sites.V) : Prop := ∀ q ∈ s.numbers, Shows q.2 q.1.1 (fun η => q.1.2.getD (index q.1.1 η) 0) ∧ ∀ c ∈ q.1.2, Dyad c
def Declares (m : XV α) (Q : α → Log → Prop) : Prop := ∀ s r n, Cached s → Shaped r →
  Gives (m s r) n fun y n' => ∃ l, (Steps r n l y.2 n' ∧ Alters s l y.1.2 ∧ Cached y.1.2) ∧ Q y.1.1 l
end Readable.Direct.Dy
