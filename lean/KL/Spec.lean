-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Spec.lean: a function's rules on named integer tensors, apart from how they are laid, and what its author owes. -/
import KL.Sums
namespace KL.Spec
open Finset Function

inductive Kind | weight | guard | data | own | cell | long
deriving DecidableEq, Repr
/-- A tensor: weights, the safeguard's words, public data, a client's or bit check's own numbers, a table, stored tensor or advice, or exact numbers of any length. -/
structure Nm where
  kind : Kind
  layer : ℕ
  key : String
deriving DecidableEq, Repr
/-- An index: axes in mixed radix, or a number. An axis here may stand for a run of the planner's. -/
inductive Ix | on (vs : List Var) | num (n : ℕ)
def Ix.val (e : Env) : Ix → ℕ | .on vs => (radix vs).val e | .num n => n
def vals (e : Env) (ixs : List Ix) : List ℕ := ixs.map (Ix.val e)
inductive Ex
  | num (c : ℤ) | leaf (n : Nm) (ixs : List Ix) | tie (a b : Aff) | add (a b : Ex) | mul (a b : Ex) | sum (v : Var) (a : Ex)
/-- A table's first index is the plane. -/
abbrev World := Nm → List ℕ → ℤ
def Ex.val (W : World) : Ex → Env → ℤ
  | .num c, _ => c
  | .leaf n ixs, e => W n (vals e ixs)
  | .tie a b, e => if a.val e = b.val e then 1 else 0
  | .add a b, e => a.val W e + b.val W e
  | .mul a b, e => a.val W e * b.val W e
  | .sum v a, e => ∑ i ∈ range (v.top + 1), a.val W (update e v i)
instance : Add Ex := ⟨.add⟩
instance : Mul Ex := ⟨.mul⟩
instance : Neg Ex := ⟨.mul (.num (-1))⟩
instance : Sub Ex := ⟨fun a b => a + -b⟩
instance : IntCast Ex := ⟨.num⟩
instance (n : ℕ) : OfNat Ex n := ⟨.num n⟩
def Ex.sums (vs : List Var) (a : Ex) : Ex := vs.foldr .sum a
def Ex.total (l : List Ex) : Ex := l.foldr .add (.num 0)

/-- A table's entry. -/
structure Cell where
  table : Nm
  ixs : List Ix
def Cell.plane (t : Cell) (k : ℕ) : Ex := .leaf t.table (.num k :: t.ixs)
/-- The planes from first on under these coefficients. -/
def Cell.form (t : Cell) (first : ℕ) : List ℤ → Ex
  | [] => .num 0
  | c :: cs => .num c * t.plane first + t.form (first + 1) cs
def Cell.number (t : Cell) (first n : ℕ) : Ex := t.form first ((List.range n).map (2 ^ ·))
def Cell.bits (t : Cell) (W : World) (e : Env) (k : ℕ) : ℤ := W t.table (k :: vals e t.ixs)

/-- Tensors that are 0 in the field, tables with their widths, and tensors within ranges. -/
structure Rules where
  zero : List Ex := []
  bits : List (Cell × ℕ) := []
  within : List (Nm × List Ix × ℤ × ℤ) := []
instance : Append Rules := ⟨fun a b => ⟨a.zero ++ b.zero, a.bits ++ b.bits, a.within ++ b.within⟩⟩
def Rules.all (l : List Rules) : Rules := ⟨l.flatMap (·.zero), l.flatMap (·.bits), l.flatMap (·.within)⟩
def prime : ℤ := 2 ^ 128 - 9 * 2 ^ 32 + 1
structure Rules.At (R : Rules) (W : World) (e : Env) : Prop where
  zero : ∀ a ∈ R.zero, prime ∣ a.val W e
  bits : ∀ q ∈ R.bits, ∀ k < q.2, q.1.bits W e k = 0 ∨ q.1.bits W e k = 1
  within : ∀ q ∈ R.within, q.2.2.1 ≤ W q.1 (vals e q.2.1) ∧ W q.1 (vals e q.2.1) ≤ q.2.2.2
def Rules.Hold (R : Rules) (W : World) : Prop := ∀ e, Ok e → R.At W e
theorem Rules.At.of_all {l R W e} (h : (Rules.all l).At W e) (m : R ∈ l) : R.At W e :=
  ⟨fun a ha => h.zero a (List.mem_flatMap.2 ⟨R, m, ha⟩), fun a ha => h.bits a (List.mem_flatMap.2 ⟨R, m, ha⟩), fun a ha => h.within a (List.mem_flatMap.2 ⟨R, m, ha⟩)⟩
theorem Rules.Hold.of_all {l R W} (h : (Rules.all l).Hold W) (m : R ∈ l) : R.Hold W := fun e he => (h e he).of_all m

/-- A prescribed table: its own and entry rules, with the definitions and ranges of the stored tensors that read it (inner). -/
structure Tab where
  cell : Cell
  width : ℕ
  inner : List Nm
  own : Rules
/-- Committed tensors by layer and key. -/
abbrev Tensors := ℕ → String → List ℕ → ℤ
def World.weights (W : World) : Tensors := fun i k => W ⟨.weight, i, k⟩
def World.guard (W : World) : Tensors := fun i k => W ⟨.guard, i, k⟩
/-- Public tensors with their shapes. -/
abbrev Data := List (Nm × List ℕ × (List ℕ → ℤ))
/-- Entries are the least residues in size, and the public tensors have their values. -/
structure Based (D : Data) (W : World) : Prop where
  small : ∀ n l, 2 * |W n l| < prime
  data : ∀ q ∈ D, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → W q.1 l = q.2.2 l
/-- **One setting**, whatever else the rules read; it may rest on the format. -/
def Tab.One (t : Tab) (D : Data) (Format : Tensors → Prop) : Prop := ∀ W W' e, Ok e → Based D W → Based D W' → Format W.weights →
  (∀ n ∉ t.cell.table :: t.inner, W' n = W n) → t.own.At W e → t.own.At W' e → ∀ k < t.width, t.cell.bits W' e k = t.cell.bits W e k

/-- Cards, slots and spans of a batch. A token's tensor is read at [card, slot, position, ...]. -/
structure Batch where
  (cards slots spans : ℕ)
  /-- Requests share slots. -/
  packed : Bool := false
def Batch.card (B : Batch) : Var := ⟨B.cards - 1, 0⟩
def Batch.slot (B : Batch) : Var := ⟨B.slots - 1, 1⟩
def Batch.span (B : Batch) : Var := ⟨B.spans - 1, 2⟩
def pos : Var := ⟨31, 3⟩
def Batch.token (B : Batch) : List Ix := [.on [B.card], .on [B.slot], .on [B.span, pos]]
def Batch.ok (B : Batch) : Prop := 0 < B.cards ∧ B.cards ≤ 8 ∧ 0 < B.slots ∧ 0 < B.spans ∧ B.spans ≤ 32
def embedded : Nm := ⟨.cell, 0, "embedded"⟩

/-- A model between its two ends: its function on the embedded rows, and its rules. -/
structure Body where
  /-- The axis of the stream and of the head's inputs, the probed layers, and the sizes of an embedded entry, a probed one and the head's. -/
  channel : Var
  /-- The axis of the head's inputs, if it is another. -/
  inputs : Var := channel
  (probes most : ℕ)
  Format : Tensors → Prop
  /-- The head's input, each probe's input and whether a cap acted, by position and channel. -/
  out : Tensors → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ
  probed : Tensors → (ℕ → ℕ → ℤ) → (layer : ℕ) → ℕ → ℕ → ℤ
  capped : Tensors → (ℕ → ℕ → ℤ) → (layer : ℕ) → ℕ → ℤ
  outName : Nm
  probedName : ℕ → Nm
  cappedEx : Batch → ℕ → Ex
  data : Batch → Data
  tabs : Batch → List Tab
  /-- All rules of a batch, the tables' own among them; and those of the one-time program. -/
  rules : Batch → Rules
  onceData : Data
  once : Rules
/-- **What a body owes for soundness.** Rows under n read only rows under n. -/
structure Body.Forced (M : Body) (B : Batch) : Prop where
  format : ∀ W, Based M.onceData W → M.once.Hold W → M.Format W.weights
  one : ∀ t ∈ M.tabs B, t.One (M.data B) M.Format
  forces : ∀ W (u : ℕ → ℕ → ℤ) e n, Ok e → Based (M.data B) W → M.Format W.weights → (M.rules B).Hold W → n ≤ 32 * B.spans →
    (∀ t < n, ∀ c ≤ M.channel.top, W embedded [e B.card, e B.slot, t, c] = u t c ∧ |u t c| ≤ (M.most : ℤ)) →
    let t := (radix [B.span, pos]).val e; t < n → (∀ c ≤ M.inputs.top, W M.outName [e B.card, e B.slot, t, c] = M.out W.weights u t c ∧ |M.out W.weights u t c| ≤ 2 ^ 15 + 7) ∧
      ∀ c ≤ M.channel.top, ∀ i < M.probes, W (M.probedName i) [e B.card, e B.slot, t, c] = M.probed W.weights u i t c ∧ |M.probed W.weights u i t c| ≤ 2 ^ 15 + 7 ∧
        (M.cappedEx B i).val W e = M.capped W.weights u i t ∧ 0 ≤ M.capped W.weights u i t ∧ M.capped W.weights u i t < 2 ^ 7
end KL.Spec
