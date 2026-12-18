-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of sites whose sums are 0. -/
import Dyadic.Clean
import Dyadic.Copied
import Mixed.Lodged
import Direct.IndexBits
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List Bfloat KL
section
variable {α : Type} {first width : α → ℕ} {l : List α} {a : ℕ}
theorem tiled_le (h : l.map first = starts (l.map width) a) : ∀ x ∈ l, a ≤ first x ∧ first x + width x ≤ a + (l.map width).sum := by
  induction l generalizing a with
  | nil => nofun
  | cons y l ih =>
    simp only [map_cons, starts_cons, cons.injEq, forall_mem_cons, sum_cons] at h ⊢
    exact ⟨by omega, fun x m => by have := ih h.2 x m; omega⟩
theorem tiled_one (h : l.map first = starts (l.map width) a) {k} : ∀ x ∈ l, ∀ y ∈ l, first x ≤ k ∧ k < first x + width x →
    first y ≤ k ∧ k < first y + width y → x = y := by
  induction l generalizing a with
  | nil => nofun
  | cons z l ih =>
    simp only [map_cons, starts_cons, cons.injEq, forall_mem_cons] at h ⊢; have := tiled_le h.2
    exact ⟨⟨fun _ _ => trivial, fun y m _ _ => by have := this y m; omega⟩, fun x m => ⟨fun _ _ => by have := this x m; omega, ih h.2 x m⟩⟩
end
variable [Setting] (all : List Site.V) (y : Ruled.V) (Θ : Tabs F)
def Quiet : Prop := ∀ x ∈ all, x.id = y.id → x.entry.shape ≠ .logistic ∧
  ∀ η, InRange η → x.S.rat Θ η = 0 ∧ Bf16.Alike x.entry.still (x.bits Θ η) 0 x.entry.width
def idlePlanes : List ℤ := (Site.on.V all y.toGrid).flatMap (·.entry.idle)
/-- The sites lie end to end. -/
def Lined : Prop := let sites := Site.on.V all y.toGrid; let widths := sites.map (·.entry.width)
  sites.map (·.first) = starts widths ∧ widths.sum = y.toGrid.table.width ∧ ∀ x ∈ sites, Grid.frame.V x.table = Grid.frame.V y.toGrid
/-- The table's name is its own, and its sites share no plane. -/
def Tenanted : Prop := ∀ x ∈ all, (x.table.table.name = y.toGrid.table.name ↔ x.id = y.id) ∧ (x.id = y.id → Grid.frame.V x.table = Grid.frame.V y.toGrid ∧
  ∀ z ∈ all, z.id = y.id → ∀ k, x.first ≤ k ∧ k < x.first + x.entry.width → z.first ≤ k ∧ k < z.first + z.entry.width → x = z)
variable {all y Θ}
theorem Lined.owns [Bfloat] (h : Lined all y) (n : ∀ x ∈ all, x.table.table.name = y.toGrid.table.name ↔ x.id = y.id) {some} (s : some ⊆ all) : Tenanted some y :=
  fun x m => ⟨n x (s m), fun i => have u := mem_on.2 ⟨s m, i⟩; ⟨h.2.2 x u, fun z v j _ => tiled_one h.1 x u z (mem_on.2 ⟨s v, j⟩)⟩⟩
theorem idle_at {l : List Site.V} {n} (e : l.map (·.first) = starts (l.map (·.entry.width)) n) {k} (lt : k < (l.map (·.entry.width)).sum) :
    ∃ x ∈ l, ∃ j < x.entry.width, n + k = x.first + j ∧ (l.flatMap (·.entry.idle)).getD k 0 = x.entry.still j := by
  induction l generalizing n k with
  | nil => simp at lt
  | cons x l ih =>
    rw [map_cons, map_cons, show starts (x.entry.width :: l.map (·.entry.width)) n = n :: starts (l.map (·.entry.width)) (n + x.entry.width) by
      cases l <;> simp [starts], cons.injEq] at e
    have len : x.entry.idle.length = x.entry.width := by simp [Bf16.Entry.idle]
    by_cases c : k < x.entry.width
    · exact ⟨x, .head _, k, c, by rw [e.1], by rw [flatMap_cons, getD_append _ _ _ _ (len ▸ c), Bf16.Entry.idle_at c]⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    obtain ⟨z, m, j, a, b, d⟩ := ih e.2 (k := k) (by simpa using lt)
    exact ⟨z, .tail _ m, j, a, by omega, by rw [flatMap_cons, getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left, d]⟩
/-- **A table whose sites are still is idle.** -/
theorem idles [Bfloat] {θ bit side} (G : y.Good) (card : y.toGrid.card.size = cardCount) (T : Tame Θ) (lined : Lined all y) (down : tabsP Θ y.id = θ y.id)
    (clean : y.toGrid.table.Clean θ) (still : ∀ x ∈ all, x.id = y.id → ∀ η, InRange η → Bf16.Alike x.entry.still (x.bits Θ η) 0 x.entry.width) :
    Tenancy.Idles ⟨bit, side, idlePlanes all y⟩ y.toGrid.table θ := by
  have planes := (at_columns G.grid (θ := Θ) (Q := fun v => ∀ k < y.toGrid.table.width, v k = ((idlePlanes all y).getD k 0 : ℤ))).1 fun η r k lt => by
    obtain ⟨x, m, j, a, b, c⟩ := idle_at lined.1 (lined.2.1 ▸ lt); obtain ⟨z, e⟩ := T.whole y.toGrid η k lt
    have := still x (mem_on.1 m).1 (mem_on.1 m).2 η r j j.zero_le (by omega)
    rw [Site.V.bits, (at_frame (lined.2.2 x m)).1, ← b, zero_add, e] at this
    rw [idlePlanes, c, e, ← this]; simp
  intro j1 a j2 b i c k d lane e row lt; unfold Tenancy.at; split; swap
  · exact (clean j1 a j2 b i c k d lane e).2.1 row lt (not_lt.1 ‹_›)
  rename_i u; have pos : 0 < y.toGrid.table.width := Nat.pos_of_ne_zero fun z => by simp [z] at u
  have := planes j1 a j2 b i c k (card ▸ d) lane e (row / _) ((Nat.div_lt_iff_lt_mul pos).2 u) _ (Nat.mod_lt row pos)
  simp only [Nat.div_add_mod] at this
  exact (congrFun down.symm _).trans ((congrArg (Dya.into _) this).trans (map_intCast ..))
end Readable.Direct.Dy
