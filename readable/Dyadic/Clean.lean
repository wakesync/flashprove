-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of bits in the stage's words. -/
import Dyadic.Reference
import Dyadic.ToP
import Dyadic.Decodes
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL List Readable.Bfloat Bfloat
variable [Setting] {θ : Tabs F} {t : Grid.V} {y : Ruled.V} {c : F}
theorem Bit.down (h : Bit c) : Direct.Bit (Dya.into Direct.F c) := by rcases h with rfl | rfl; exacts [.inl (map_zero _), .inr (map_one _)]
theorem Bit.zero (h : Bit c) : Dya.into Direct.F c = 0 ↔ c = 0 := by rcases h with rfl | rfl <;> simp
theorem ruleAt_down (rule w) (x : ℕ → F) : ruleAt rule w (fun i => Dya.into Direct.F (x i)) = Dya.into _ (ruleAt rule w x) := by
  simp [ruleAt, Form.at, map_list_sum, Function.comp_def]
theorem clean_iff (G : y.toGrid.Good) (card : y.toGrid.card.size = cardCount) (n : y.rules = []) (h : Tame θ) {b} :
    y.toGrid.table.Clean (tabsP θ) ↔ y.toGrid.Padded θ ∧ ∀ η, InRange η → y.At θ b η := by
  have : (∀ η, InRange η → y.At θ b η) ↔ ∀ η, InRange η → ∀ rule ∈ y.toGrid.table.rules, Vanishes (ruleAt rule y.toGrid.table.width (y.toGrid.at θ η)) :=
    forall₂_congr fun _ _ => ⟨(·.entries), fun k => ⟨fun _ _ => h _ _ rfl, k, by simp [n]⟩⟩
  rw [this, at_columns G (Q := fun x => ∀ rule ∈ y.toGrid.table.rules, Vanishes (ruleAt rule y.toGrid.table.width x))]
  simp only [Grid.V.Padded, Grid.V.Columns, Table.V.Clean, Table.V.Columns, card, ← forall_and, G.plain.2]
  iterate 5 refine forall₂_congr fun _ _ => ?_
  rw [forall_and (α := ℕ)]
  exact ⟨fun k => ⟨fun i a z => (h _ _ rfl).zero.1 (k.2.1 i a z), fun s a q m => (ruleAt_down ..).symm.trans (k.2.3 s a q m)⟩,
    fun k => ⟨fun _ _ => (h _ _ rfl).down, fun i a z => (h _ _ rfl).zero.2 (k.1 i a z), nofun, fun s a q m => (ruleAt_down ..).trans (k.2 s a q m)⟩⟩
theorem fill_clip {P} (G : t.Good) (card : t.card.size = cardCount) (e : θ t.table.id = t.fill P) :
    clip (t.table.slab.shape cardCount) (tabsP θ t.table.id) = tabsP θ t.table.id := by
  refine funext fun l => ite_eq_left_iff.2 fun out => .symm (.trans (congrArg (Dya.into Direct.F)
    ((congrFun e l).trans (dif_neg fun ⟨_, η, r, k, lt, is, _⟩ => out ?_))) (map_zero _))
  have h {A} (m : A ∈ t.groups) := index_lt r (group_pos G m)
  simp only [Grid.V.groups, mem_cons, forall_eq_or_imp, ← G.sizes.1, ← G.sizes.2.1, ← G.sizes.2.2, G.lanes] at h
  have a := r _ (G.axes.2.2 t.card (.head _))
  have b := digits_lt ((Nat.div_lt_iff_lt_mul (slots_pos G)).2 h.2.2.2.1) (row_lt (rows_fit G) (Nat.mod_lt (index (t.j2 ++ t.slots) η) (slots_pos G)) lt)
  simp only [is, Grid.V.spot, Slab.shape, Table.V.slab, forall₂_cons, Forall₂.nil, and_true, Grid.V.rows] at b ⊢; omega
theorem Ruled.V.Good.plain (G : y.Good) (c : y.toGrid.table.coded = []) : y.toGrid.table.Plain :=
  ⟨G.grid.plain.1, (absurd c ·), G.grid.align, by simp [G.grid.plain.2]⟩
theorem at_of_clean (card : y.toGrid.card.size = cardCount) (G : y.Good) (plain : y.rules = [] ∧ y.wholes = []) (t : Tame θ)
    (c : y.toGrid.table.Clean (tabsP θ)) : ∀ η, InRange η → y.At θ false η := ((clean_iff G.grid card plain.1 t).1 c).2
variable [Bfloat] {first all ys}
theorem Plated.plain (P : Plated first all ys) (m : y ∈ ys) (coded : y.toGrid.table.coded = [] ∨ Covered all y) : y.toGrid.table.Plain := by
  obtain ⟨G, -, -, l, -⟩ := P.tables y m
  refine coded.elim G.plain fun c => ⟨G.grid.plain.1, fun n => ?_, G.grid.align, by simp [G.grid.plain.2]⟩
  obtain ⟨x, u⟩ := exists_mem_of_ne_nil _ (mt map_eq_nil_iff.2 c.1); obtain ⟨-, -, -, a, b⟩ := of_decide_eq_true (l x u)
  exact ⟨(a.resolve_left (by simpa using n)).1, b, G.grid.plain.2, Site.V.decodes (P.good x (mem_on.1 u).1) (l x u) n⟩
theorem Plated.bits (P : Plated first all ys) (m : y ∈ ys) (free : y.hashed = false) (l) : Bit (reference all θ ys y.id l) :=
  P.prescribed m free ▸ setting_bit l
theorem Plated.refers (card : y.toGrid.card.size = cardCount) (P : Plated first all ys) (m : y ∈ ys) (free : y.hashed = false) (Ω) :
    y.toGrid.table.Refers Ω (tabsP (reference all θ ys)) := by
  have G := (P.tables y m).1.grid; have e := P.prescribed (θ := θ) m free
  rw [Table.V.Refers, if_neg (by simp [free])]
  exact ⟨fill_clip G card e, fun j1 a j2 b i c n f lane g row x => ⟨(P.bits m free _).down,
    fun z => (P.bits m free _).zero.2 (fill_padded G e j1 a j2 b i c n (card ▸ f) lane g row x z)⟩⟩
end Readable.Direct.Dy
