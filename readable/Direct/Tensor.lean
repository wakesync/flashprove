-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What atoms, terms and tensors mean, given the tables and the weights. -/
import Direct.Paging
import Protocol.Hiding.Bounds
noncomputable section
open scoped Classical
namespace Readable
open Direct Finset
local notation "𝔽" => Direct.F
variable [Setting] (θ : Tabs 𝔽)

/-- Whether each slot of the table counts as a place. -/
def Grid.V.Abreast (t : Grid.V) : Prop := t.table.slots ≠ volume t.slots ∧ t.table.J1 < volume t.j1
/-- The plane of the entry with these indices on the axes. -/
def Grid.V.bit (t : Grid.V) (θ : Tabs 𝔽) (is : List ℕ) (plane : ℕ) : 𝔽 :=
  let j1 := flat.V t.j1 is.tail; let rest := is.drop (1 + t.j1.length + t.along.length); let inner := flat.V (t.j2 ++ t.slots) rest
  θ t.table.id [is.headD 0, if t.Abreast then j1 % t.table.J1 else j1, flat.V t.along (is.drop (1 + t.j1.length)),
    (if t.Abreast then t.table.width * (j1 / t.table.J1)
      else Table.rows.V t.table * (inner / t.table.slots) + t.table.width * (inner % t.table.slots)) + plane,
    flat.V t.lanes (rest.drop (t.j2.length + t.slots.length))]
/-- The entry of an atom of this kind, given that of the sum of its parts. Commitments have numbers like tables. -/
def Kind.V.val (k : Kind.V) (θ : Tabs 𝔽) (axes : Axes) (is : List ℕ) (parts : 𝔽) : 𝔽 := match k with
  | .form t f => f.const + ∑ p ∈ range t.table.width, f.coef p * t.bit θ is p
  | .varying t i c => let chunk := if c.shape[1]! = 1 then 0 else flat.V t.j1 is.tail
    c [i, chunk, 0] + ∑ p ∈ range (c.shape[2]! - 1), c [i, chunk, 1 + p] * t.bit θ is p
  | .weight commitment part .. => θ commitment [part, flat.V axes is]
  | .named _ | .pending => parts
  | .known e | .map _ e => e is
  | .link _ c t _ e => c.through t.j1 e is
/-- Whether masks on single entries count. -/
def Kind.V.Whole (k : Kind.V) (name : String) : Prop := match k with
  | .named _ | .pending => False | .known _ | .map .. => name ≠ "ones" | _ => True
mutual
def Atom.V.val : Atom.V → List ℕ → 𝔽
  | { name, axes, kind, parts, masks, .. }, is =>
    ind (Opened (kind.Whole name) (masked axes masks) is) * kind.val θ axes is (sumVal axes parts (assign 0 (axes.zip is)))
def sumVal (free : Axes) : List TermV → (Axis → ℕ) → 𝔽
  | [], _ => 0
  | t :: l, η => TermOf.val free t η + sumVal free l η
/-- The term, summed over its variables that aren't free. -/
def TermOf.val (free : Axes) : TermV → (Axis → ℕ) → 𝔽
  | ⟨c, fs⟩ => sumOn ((variablesOf.V fs).removeAll free) fun η => c * prodVal fs η
def prodVal : List FactorV → (Axis → ℕ) → 𝔽
  | [], _ => 1
  | f :: l, η => factorVal f η * prodVal l η
def factorVal : FactorV → (Axis → ℕ) → 𝔽
  | (a, vs), η => a.val (vs.map η)
end
/-- What terms of the running claim add up to. -/
def owed (ts : List TermV) : 𝔽 := sumVal θ [] ts 0
def Tensor.V.val (a : Tensor.V) (η : Axis → ℕ) : 𝔽 := sumVal θ a.axes a.terms η

/-- For the first n indices, at most one entry is 1; all others are 0. -/
def OneHot (n : ℕ) (shape : List ℕ) (e : Values) : Prop := ∀ is js, List.Forall₂ (· < ·) is shape → List.Forall₂ (· < ·) js shape →
  is.take n = js.take n → e is * e js = if is = js then e is else 0
/-- What a tag stands for. -/
def Atom.V.core (a : Atom.V) : Values → Values := fun c => match a.kind with
  | .varying _ _ x => x.entry | _ => a.val fun id l => c (id :: l)
def Atom.tagged.V (a : Atom.V) : Direct.V Atom.V := V.newTag a.core >>= fun tag => pure { a with tag }
@[den] theorem den_tagged {ω} : den ω Atom.tagged Atom.tagged.V := fun ω _ a b h => by
  have k := den_newTag (ω := ω) b.core; unfold Atom.tagged Atom.tagged.V; generalize newTag = x at k; show den _ _ _; twin
twin Atom.numbered knownOn vectorOn dense numbers mapOf stored publicSum chunksOf
twin gates TermOf.again TermOf.switched told maskOn Atom.localTo
/-- Public atoms without a tag are words, ones or a mask once more, by their numbers. -/
def fixedEntry (id : ℕ) (axes : Axes) (is : List ℕ) : 𝔽 := let x := (id - 2 ^ 63).unpair
  if id < 2 ^ 60 then if flat.V axes is < volume axes then wordNo (id - 2 ^ 59 + flat.V axes is) else 0
  else if id < 2 ^ 63 then 1 else maskValue ⟨x.1, x.2.unpair.1, x.2.unpair.2⟩ (is.headD 0)
/-- The constant of form i, from the coefficients w on (form, chunk, plane). -/
def Atom.V.const (w : Atom.V) (i : ℕ) : Tensor.V :=
  Tensor.fix.V (Tensor.fix.V ⟨w.axes, w.parts⟩ ((Atom.sized.V w).take 1) i) [(Atom.sized.V w).getLast!] 0
structure Atom.V.Beside (a w : Atom.V) (i : ℕ) (c : (Axis → ℕ) → 𝔽) : Prop where
  (axes : ∀ v ∈ w.axes, v.copy = 0) (some : w.axes ≠ []) (within : (w.const i).axes ⊆ a.axes)
  free : ∀ s ∈ w.parts, ∀ f ∈ s.factors, ∀ v ∈ f.2, v.copy = 0 → v ∈ w.axes
  const : ∀ θ η, InRange η → Alive (Atom.sized.V a) η → (w.const i).val θ η = c η
/-- The bits of a whole tensor in the rules. -/
def Atom.V.bound (a : Atom.V) : ℕ := if a.reach = 92 then 94 else a.reach
structure TermOf.Fits (t : TermV) : Prop where
  coef : (t.coef.den : 𝔽) ≠ 0
  vars : ∀ f ∈ t.factors, sizes f.2 = sizes f.1.axes ∧ ∀ v ∈ f.2, v.masks = []
structure Atom.V.Fine (a : Atom.V) : Prop where
  nodup : a.axes.Nodup
  axes : ∀ v ∈ a.axes, 0 < v.size ∧ v.masks = []
  masks : Fitted (Atom.sized.V a)
  (onLimb : a.onLimb = none) (reach : a.reach ≤ 92)
  parts : a.parts ≠ [] → ∀ θ η, InRange η → a.val θ (a.axes.map η) = ind (Alive (many (Atom.sized.V a)) η) * sumVal θ a.axes a.parts η
  reads : ∀ θ θ', (∀ i ∈ a.reads, θ i = θ' i) → a.val θ = a.val θ'
  kind : match a.kind with
    | .form t f => a.axes = Grid.axes.V t ∧ a.masks = t.masks ∧ (f.const.den : 𝔽) ≠ 0 ∧ ∀ p, ((f.coef p).den : 𝔽) ≠ 0
    | .varying t i c => a.axes = Grid.axes.V t ∧ a.masks = t.masks ∧ ∀ w, a.beside = [w] →
      a.Beside w i fun η => c [i, if c.shape[1]! = 1 then 0 else flat.V t.j1 (t.j1.map η), 0]
    | .known e => a.point ≠ [] → a.origin.2.2 = 0 → ∀ n, sizes a.axes = [n] → 1 < n → ∀ j < n, e [j] = eqAtV a.point j
    | .map n e => OneHot n (sizes a.axes) e
    | .link n c t _ e => OneHot n (sizes a.axes) (c.through t.j1 e)
    | _ => True
  tagged : a.tag.number ≠ none → a.tag.meant = a.core
  untagged : a.tag.number = none → match a.kind with
    | .form .. | .weight .. => True
    | .named false => a.id = 0
    | .map 0 e => a.name ≠ "ones" ∧ e = fun is => if flat.V a.axes is = a.id - 2 ^ 62 then 1 else 0
    | .map 1 e => a.name ≠ "ones" ∧ e = fun is => if is.headD 0 = flat.V a.axes.tail is.tail then 1 else 0
    | .known e => a.id ≠ 0 ∧ (a.name = "ones" ↔ a.id = 2 ^ 61) ∧ (a.name = "ones" → a.axes.length = 1) ∧ e = fixedEntry a.id a.axes
    | _ => False
inductive Atom.V.Good : Atom.V → Prop
  | intro {a} : a.Fine → (∀ t ∈ a.parts, t.Fits) → (∀ t ∈ a.parts, ∀ f ∈ t.factors, Good f.1) → (∀ b ∈ a.beside, Good b) → Good a
structure TermOf.Good (t : TermV) : Prop extends t.Fits where
  atoms : ∀ f ∈ t.factors, f.1.Good
theorem Atom.V.good_iff {a : Atom.V} : a.Good ↔ a.Fine ∧ (∀ t ∈ a.parts, t.Good) ∧ ∀ b ∈ a.beside, b.Good :=
  ⟨fun ⟨x, y, z, b⟩ => ⟨x, fun t m => ⟨y t m, z t m⟩, b⟩, fun ⟨x, y, b⟩ => ⟨x, fun t m => (y t m).1, fun t m => (y t m).2, b⟩⟩
end Readable
