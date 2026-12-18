-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a function declares, as a list of events, and what it means that these are the rules of a branch (KL.Spec). -/
import Direct.RelationTwin
import Direct.TensorAlgebra
import Direct.Shape
noncomputable section
namespace Readable.Direct
open KL KL.Spec
variable [Setting]

/-- Tables and weights of the text beside the tensors of the rules. An honest prover keeps tighter bounds on whole tensors. -/
structure Both where
  (θ : Tabs F) (W : Spec.World) (honest : Bool)
  small : ∀ n l, 2 * |W n l| < Spec.prime
/-- The tensor has these values at matching indices. -/
def Is (x : Both) (D : Dict) (a : Tensor.V) (g : Env → ℤ) : Prop := a.Good ∧ ∀ η e, Match D η e → a.val x.θ η = g e
/-- The tensor is the one named n, with an index for each group of axes. -/
def Called (x : Both) (n : Nm) (groups : List Axes) (a : Tensor.V) : Prop :=
  ∀ η, InRange η → a.val x.θ η = x.W n (groups.map (index · η))
def Spread (x : Both) (n : Nm) (groups : List Axes) (t : Grid.V) : Prop :=
  ∀ η, InRange η → t.live η → ∀ k < t.table.width, t.at x.θ η k = x.W n (k :: groups.map (index · η))
/-- The cells are 0 where the table is dead. -/
def Unlit (x : Both) (n : Nm) (groups : List Axes) (t : Grid.V) : Prop :=
  ∀ η, InRange η → ¬t.live η → ∀ k < t.table.width, x.W n (k :: groups.map (index · η)) = 0
/-- The entry of the table is the cell's. -/
def Sits (x : Both) (D : Dict) (t : Grid.V) (c : Spec.Cell) : Prop :=
  t.Good ∧ ∀ η e, Match D η e → ∀ k < t.table.width, t.at x.θ η k = c.bits x.W e k
/-- The groups have the axes, but for some with a single index. -/
def Covers (groups : List Axes) (axes : Axes) : Prop :=
  groups.flatten.Nodup ∧ groups.flatten ⊆ axes ∧ ∀ a ∈ axes, a.size ≠ 1 → a ∈ groups.flatten
/-- The names of committed tensors in the rules. -/
class Booked where
  has : String → Nm → List Axes → Prop
  /-- The same for a tensor on axes with masks, and what is known of a model's words. -/
  (on : String → Nm → List Axes → Axes → Prop := fun _ _ _ _ => False) (worded : Spec.World → Prop := fun _ => True)
def Booked.names [Booked] (name : String) (n : Nm) (g : List Axes) : Prop := has name n g ∨ ∃ A, on name n g A

inductive Event
  | table (t : Grid.V) (n : Nm) (groups : List Axes)
  | kept (a : Atom.V) (n : Nm) (groups : List Axes)
  | weight (w : Atom.V)
  | entry (t : Grid.V) (products : List (Tensor.V × Tensor.V))
  | own (t : Grid.V) (a : Tensor.V)
  | whole (t : Grid.V) (a : Atom.V) (bits : ℕ)
  | rule (a : Tensor.V)
  /-- A constraint with its masks. -/
  | ruled (a : Tensor.V)
  /-- The list of clamps before and after. -/
  | clamps (old new : List (ℕ × List Tensor.V))
  | chunks (t : Grid.V) (keeps : Bool)
  | last (ts : List Grid.V)
  | hashed (among : Grid.V → Bool) (tables : List Table.V)
  | spent (weights : List Atom.V)
  | taken (closing : List Ruled.V) (due : List Tensor.V)
  | seen (r : Relation.V)
abbrev Log := List Event
def changed (r : Relation.V) (t : Grid.V) (f : Ruled.V → Ruled.V) (r' : Relation.V) : Prop :=
  (∃ y ∈ r.tables, Grid.frame.V y.toGrid = Grid.frame.V t) ∧
    r' = { r with tables := r.tables.map fun y => if y.toGrid.table.id = t.table.id then f y else y }
def onTable (f : Table.V → Table.V) (y : Ruled.V) : Ruled.V := { y with toGrid := { y.toGrid with table := f y.toGrid.table } }
/-- An integer form of the table with the value of a. -/
def FormOf (t : Grid.V) (a : Tensor.V) (f : Form) : Prop :=
  (∃ u, Tensor.form?.V (Grid.form.V t 0 0 + a) = some (u, f)) ∧ f.const.den = 1 ∧ ∀ q ∈ f.coefs, q.2.den = 1
/-- The table is live where these axes are. -/
def _root_.Readable.Grid.V.Under (t : Grid.V) (A : Axes) : Prop := ∀ η, Alive (many A) η → t.live η
theorem _root_.Readable.Tensor.V.Fair.bound {a : Atom.V} (g : (a : Tensor.V).Fair) : a.bound ≤ 94 := by
  have := (Atom.V.good_iff.1 (fair_atom.1 g).1).1.reach; unfold Atom.V.bound; split <;> omega
namespace Event
/-- How the state changes while the count goes from n to n'. -/
def Step (r : Relation.V) (n : ℕ) (r' : Relation.V) (n' : ℕ) : Event → Prop
  | table t .. => (n ≤ t.table.id ∧ t.table.id < n') ∧ (t.Fair ∧ t.table.rules = []) ∧
      r' = { r with tables := r.tables ++ [⟨t, [], [], []⟩], unhashed := r.unhashed ++ if t.table.hashed then [t] else [] }
  | kept a .. => (Proper a.axes ∧ ∀ i ∈ a.reads, i < n') ∧ r' = r
  | weight w => w ∈ r.weights ∧ r' = r
  | entry t products => ∃ rule : EntryRule, List.Forall₂ (fun p q => FormOf t p.1 q.1 ∧ FormOf t p.2 q.2) products rule ∧
      changed r t (onTable fun y => { y with rules := (y.rules ++ [rule]).sortBy (·.length ≤ ·.length) }) r'
  | own t a => t.Under (among (Grid.sized.V t) a.axes) ∧ changed r t (fun y => { y with rules := y.rules ++ [a] }) r'
  | whole t a bits => (∀ θ η, (a : Tensor.V).Fair → ¬t.live η → (a : Tensor.V).val θ η = 0) ∧ changed r t (fun y => { y with wholes := y.wholes ++ [(a, bits)] }) r'
  | rule a => ∃ ids, r' = { r with rules := r.rules.push (Tensor.on.V a (Tensor.sized.V a true), ids) }
  | ruled a => ∃ ids, r' = { r with rules := r.rules.push (a, ids) }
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
variable (x : Both)
def name : Event → Option Nm | table _ n _ | kept _ n _ => some n | _ => none
def Laid : Event → Prop | table t _ g => Covers g (Grid.axes.V t) | kept a _ g => Covers g a.axes | _ => True
def Given [Booked] : Event → Prop
  | table t n g => Spread x n g t | weight w => ∀ n g, Booked.names w.name n g → Called x n g w | _ => True
def Kept : Event → Prop | kept a n g => Called x n g a | table t n g => Unlit x n g t | _ => True
def Good : Event → Prop
  | kept a .. | whole _ a _ => (a : Tensor.V).Fair | own _ a | ruled a => a.Fair | rule a => a.Good
  | entry t l => t.Fair ∧ ∀ p ∈ l, p.1.Fair ∧ p.2.Fair | _ => True
/-- What it asks at these indices. -/
def At (η : Place) : Event → Prop
  | table t .. => ∀ k < t.table.width, Bit (t.at x.θ η k)
  | entry _ l => (l.map fun p => p.1.val x.θ η * p.2.val x.θ η).sum = 0
  | own _ a | rule a | ruled a => a.val x.θ η = 0
  | whole _ a bits => Small (2 ^ if x.honest then bits else a.bound) ((a : Tensor.V).val x.θ η)
  | _ => True
def owner : Event → Option ℕ | table t .. | entry t _ | own t _ | whole t .. => some t.table.id | _ => none
/-- Where it asks it. -/
def live (η : Place) : Event → Prop | table t .. | entry t _ | own t _ | whole t .. => t.live η | _ => True
def Holds (v : Event) : Prop := v.Kept x ∧ ∀ η, InRange η → v.live η → v.At x η
end Event
inductive Steps : Relation.V → ℕ → Log → Relation.V → ℕ → Prop
  | nil {r n n'} : n ≤ n' → Steps r n [] r n'
  | cons {r n v s m l r' n'} : n ≤ m → v.Step r n s m → Steps s m l r' n' → Steps r n (v :: l) r' n'

variable [Booked] {α β : Type}
def Plainly (w : Atom.V) : Prop := ∀ n g, Booked.has w.name n g → (w : Tensor.V).Good
def Shaped (r : Relation.V) : Prop := ∀ w ∈ r.weights, (w : Tensor.V).Fair ∧ Plainly w ∧ (∀ n g, Booked.has w.name n g → w.axes = g.flatten) ∧
  ∀ n g A, Booked.on w.name n g A → Bordered w A ∧ ∀ θ η, InRange η → ¬Alive A η → (w : Tensor.V).val θ η = 0
abbrev RV := StateT Relation.V V
/-- **m declares a log that meets Q.** -/
def Does (m : RV α) (Q : α → Log → Prop) : Prop :=
  ∀ r n, Shaped r → Gives (m r) n fun y n' => ∃ l, Steps r n l y.2 n' ∧ Q y.1 l
abbrev Known := Both → Prop
/-- What is known once these tables and stored tensors have their names. -/
def Known.after (H : Known) (l : Log) : Known := fun x => H x ∧ (∀ v ∈ l, v.Given x) ∧ ∀ v ∈ l, v.Kept x
/-- The table's own constraints, which stand in l, give those of one of the tabs. -/
def Owns (H : Known) (tabs : List Tab) (t : Grid.V) (n : Nm) (g : List Axes) (l : Log) : Prop :=
  ∃ b ∈ tabs, ∃ D : Dict, D.Valid ∧ (b.cell.table = n ∧ b.width = t.table.width) ∧ Spells D b.cell.ixs g ∧ ∀ x, H x →
    (∀ v ∈ l, ∀ k ∈ v.name, k ∈ b.inner → v.Kept x) → ∀ η e, Match D η e → (∀ v ∈ l, v.owner = t.table.id → v.At x η) → b.own.At x.W e
/-- It doesn't read the table. -/
def Event.Apart (t : Grid.V) : Event → Prop | .kept a .. => t.table.id ∉ a.reads | _ => True
/-- ξ is in the place of η: only slots and lanes differ. -/
def _root_.Readable.Grid.V.Mates (t : Grid.V) (η ξ : Place) : Prop := InRange ξ ∧ ∀ v ∉ t.slots ++ t.lanes, ξ v = η v
/-- The same at live entries, from the constraints of a whole place. -/
def Pins (H : Known) (tabs : List Tab) (t : Grid.V) (n : Nm) (g : List Axes) (l : Log) : Prop :=
  ∃ b ∈ tabs, (b.cell.table = n ∧ b.width = t.table.width) ∧ ∀ η, InRange η → t.live η → ∃ e, Ok e ∧ vals e b.cell.ixs = g.map (index · η) ∧ ∀ x, H x →
    (∀ v ∈ l, ∀ k ∈ v.name, k ∈ b.inner ∨ v.Apart t → v.Kept x) → (∀ ξ, t.Mates η ξ → t.live ξ → ∀ v ∈ l, v.owner = t.table.id → v.At x ξ) → b.own.At x.W e
theorem Owns.pins {H tabs t n g l} (h : Owns H tabs t n g l) : Pins H tabs t n g l :=
  let ⟨b, m, _, V, y, z, k⟩ := h; ⟨b, m, y, fun η r d => let ⟨e, u⟩ := V.env r; ⟨e, u.ok, z η e u, fun x a c q =>
    k x a (fun v i n j p => c v i n j (.inl p)) η e u (q η ⟨r, fun _ _ => rfl⟩ d)⟩⟩
def Prescribed (H : Known) (tabs : List Tab) : Log → Prop
  | [] => True
  | v :: l => (∀ t n g, v = .table t n g → t.table.hashed = false → Pins H tabs t n g (v :: l)) ∧ Prescribed (fun x => H x ∧ v.Kept x) tabs l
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
  | .hashed .. :: _, _ | .taken .. :: _, _ | .spent _ :: _, _ => False
  | _ :: l, c => Clamps l c
end Readable.Direct
