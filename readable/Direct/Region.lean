-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What regions and their members mean. -/
import Direct.Paging
import Direct.BinaryState
import Direct.StageRowsMath
import Direct.Coding
import Protocol.Hiding.Pages
noncomputable section
open scoped Classical
namespace Readable
open KL Direct Finset
twin_structure Region Addressed MemberClaim
variable [Setting]
local notation "c" => cardCount
/-- On bits that keep the entry constraints, the forms are bits, which fix the planes. -/
def Direct.Decodes (rules : List EntryRule) (width : ℕ) (forms : List Readable.Form) : Prop :=
  let Kept (x : ℕ → F) := (∀ p < width, Bit (x p)) ∧ ∀ rule ∈ rules, ruleAt rule width x = 0
  ∀ x, Kept x → (∀ f ∈ forms, Bit (Direct.Form.of f width x)) ∧ ∀ y, Kept y → (∀ f ∈ forms, Direct.Form.of f width x = Direct.Form.of f width y) → ∀ p < width, x p = y p
namespace Table.V
variable (t : Table.V) (θ : Tabs F)
/-- It may lie in pages. -/
structure Housable : Prop where
  coded : t.coded ≠ [] → t.paged = none ∧ t.hashed ∧ t.align = 4 ∧ t.zeros = 0 ∧ Decodes t.rules t.width t.coded
  (align : 0 < t.align) (zeros : t.zeros ≤ t.width ∧ (t.hashed = false ∨ t.paged.isSome → t.zeros = 0))
  live : t.paged.isSome → Paging ∧ 0 < t.J1 * t.A * t.J2 ∧ ∀ n < t.J1 * t.J2, Bit (t.liveAt n)
theorem Housable.bare {t : Table.V} (h : t.Housable) (p : t.paged.isSome) : t.coded = [] := by_contra fun n => by simp [(h.coded n).1] at p
def ByChunk (P : F → (ℕ → F) → Prop) : Prop :=
  ∀ j1 < t.J1, ∀ j2 < t.J2, ∀ a < t.A, ∀ card < c, ∀ lane < 32, P (t.liveAt (t.J2 * j1 + j2)) (t.slab.entry θ card j1 a j2 · lane)
def Dark : Prop := t.ByChunk θ fun live x => live ≠ 1 → ∀ row < Table.rows.V t, x row = 0
/-- Bits, which keep the entry constraints in live chunks and are 0 in the others. -/
def Lives : Prop := t.Dark θ ∧
  t.ByChunk θ fun live x => (∀ row < Table.rows.V t, Bit (x row)) ∧ (live = 1 → Obeys t.rules t.slots t.width t.zeros (Table.rows.V t) x)
end Table.V
namespace Region.V
variable (R : Region.V) (θ : Tabs F)
abbrev id := R.toTable.id
abbrev ids := R.members.map (·.id)
structure Fine : Prop where
  table : let t := R.toTable; [t.J1, t.J2, t.slots, t.width, t.align, t.zeros] = [R.labels.pages, 1, 256, 1, 4, 0] ∧
    t.rules = [] ∧ t.coded = [] ∧ t.paged = none ∧ (t.hashed = false → t.keepsChunks)
  members : List.Forall₂ (fun t y => t.Housable ∧ t.paged = some y.2 ∧ t.A = R.toTable.A ∧ Table.rows.V t ≤ 256 ∧ 2 ∣ Table.rows.V t ∧
    y.2.bounds.prod = t.J1 * t.J2) R.members R.labels.members
  (dealt : R.labels.OneToOne) (apart : (R.id :: R.ids).Nodup) (pos : 0 < R.labels.pages ∧ 0 < c)
  (wide : ∀ t ∈ R.members, 0 < Table.rows.V t) (classed : classed)
/-- Member i, read off the pages T. -/
def view (T : Values) (i : ℕ) : Values := let t := R.members[i]!; let rows := Table.rows.V t
  clip (t.slab.shape c) fun l => ∑ p ∈ range R.labels.pages,
    if R.labels.deal p = some (i, t.J2 * l[1]! + l[3]! / rows) then T [l[0]!, p, l[2]!, l[3]! % rows, l[4]!] else 0
/-- The pages, filled with the members' chunks. -/
def gather : Values := clip (R.toTable.slab.shape c) fun l => (R.labels.deal l[1]!).elim 0 fun y => let t := R.members[y.1]!
  if l[3]! < Table.rows.V t then t.slab.entry θ l[0]! (y.2 / t.J2) l[2]! (y.2 % t.J2) l[3]! l[4]! else 0
def Viewed : Prop := ∀ i < R.members.length, θ R.members[i]!.id = R.view (θ R.id) i
def Clean : Prop := θ R.id = R.gather θ ∧ ∀ t ∈ R.members, t.Lives θ
/-- The member of a page; the blank pages come last. -/
def kind (p : ℕ) : ℕ := (R.labels.deal p).elim R.members.length (·.1)
def _root_.Readable.Direct.Slab.page (t : Slab) (p : ℕ) : Slab := { t with J1 := 1, J2 := 1, first := t.number p 0 0 }
def groups (t : Slab) : List (List Slab) :=
  (List.range (R.members.length + 1)).map fun k => ((List.range t.J1).filter (R.kind · = k)).map t.page
end Region.V
namespace Direct
def Layout.gramOf (L : Layout) (X : Wide F) (g : List Slab) (i j : ℕ) : F := (g.map (L.gram X · i j)).sum
variable (Rs : List Region.V)
/-- The region of a table, and its number there. -/
def regionOf (id : ℕ) : Option (Region.V × ℕ) := (Rs.find? (id ∈ ·.ids)).map fun R => (R, R.ids.idxOf id)
def housed (θ : Tabs F) : Tabs F := fun id => (regionOf Rs id).elim (θ id) fun y => y.1.view (θ y.1.id) y.2
/-- Members have the words of their pages. -/
def virtual (Ω : Hashes) : Hashes := fun h => (regionOf Rs h.id).elim (Ω h) fun y card j1 a k => ∑ p ∈ range y.1.labels.pages,
  if y.1.labels.deal p = some (y.2, h.J2 * j1 + 2 * k / h.rows) then Ω (Table.asHashed.V y.1.toTable) card p a (2 * k % h.rows / 2) else 0
/-- It is under a root, itself or by its region. -/
def Roofed (b : Binary.V) (h : Hashed) : Prop := (regionOf Rs h.id).elim h (Table.asHashed.V ·.1.toTable) ∈ b.hashed
end Direct
def Addressed.V.operand (x : Addressed.V) : Values := fun l =>
  ∑ p ∈ range x.region.labels.pages, x.onPage [l[0]!, l[1]!, p] * x.region.labels.labelIs p l[2]!
def Addressed.V.worth (x : Addressed.V) : F := overAll x.weights.shape fun l => x.weights l * x.operand l
def Addressed.V.Fits (x : Addressed.V) : Prop := ∃ m n, x.onPage.shape = [m, n, x.region.labels.pages] ∧
  x.weights.shape = [m, n, 2 ^ x.region.labels.bits] ∧ x.region.toTable.J1 = x.region.labels.pages
end Readable
