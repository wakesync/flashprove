-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps between stages, which no log records. -/
import Dyadic.Relation
import Dyadic.Closing
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL Finset Bfloat
variable [Setting] {α β : Type} {A : Axes} {t : Grid.V} {s : Sites.V} {r : Relation.V} {n : ℕ}
theorem gives_next {m : XV α} {k : α → XV β} {Q R} (h : Gives (m s r) n Q) (g : ∀ y n', n ≤ n' → Q y n' → Gives (k y.1.1 y.1.2 y.2) n' R) :
    Gives ((m >>= k) s r) n R := h.bind g
theorem gives_lift {m : RV α} {k : α → XV β} {Q R} (h : Gives (m r) n Q) (g : ∀ y n', n ≤ n' → Q y n' → Gives (k y.1 s y.2) n' R) :
    Gives ((StateT.lift m >>= k : XV β) s r) n R := h.bind g
/-- m only places numbers. -/
def Places (m : XV α) (Q : α → Prop) : Prop := ∀ s r n, Cached s → Gives (m s r) n fun y _ =>
  ((∃ known, y.1.2 = { s with numbers := known }) ∧ Cached y.1.2 ∧ y.2 = r) ∧ Q y.1.1
namespace Places
variable {m : XV α} {Q : α → Prop} {R : β → Prop}
theorem pure {y} (h : Q y) : Places (pure y) Q := fun _ _ _ c => .pure ⟨⟨⟨_, rfl⟩, c, rfl⟩, h⟩
theorem bind {k : α → XV β} (h : Places m Q) (g : ∀ y, Q y → Places (k y) R) : Places (m >>= k) R := fun s r n c =>
  gives_next (h s r n c) fun _ _ _ ⟨⟨⟨_, a⟩, b, d⟩, q⟩ => (g _ q _ _ _ b).mono fun _ _ _ ⟨⟨⟨_, e⟩, f, u⟩, v⟩ => ⟨⟨⟨_, by rw [e, a]⟩, f, u.trans d⟩, v⟩
theorem lift {m : V α} (h : Makes m Q) : Places (StateT.lift (StateT.lift m)) Q := fun _ _ n c => (h n).bind fun _ _ _ q => .pure ⟨⟨⟨_, rfl⟩, c, rfl⟩, q⟩
theorem mapM {k : α → XV β} {l : List α} {S : α → β → Prop} (h : ∀ y ∈ l, Places (k y) (S y)) : Places (l.mapM k) (List.Forall₂ S l) := by
  induction l with
  | nil => exact pure .nil
  | cons y l ih => rw [List.mapM_cons]; exact (h y (by simp)).bind fun _ p => (ih fun y m => h y (by simp [m])).bind fun _ q => pure (.cons p q)
theorem placed {first values} (b : Bare A) (d : ∀ c ∈ values, Dyad c) : Places (placed.V A first values) fun y => y.axes = A ∧
    ∀ θ, Has y θ fun η => (if first ≤ index A η then values.getD (index A η - first) 0 else 0 : ℚ) := fun s r n c => by
  let all := (List.replicate first 0 ++ values).rightpad (Readable.volume A) 0
  have e i : all.getD i 0 = if first ≤ i then values.getD (i - first) 0 else 0 := by
    simp only [all, List.rightpad, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, List.length_append, List.length_replicate]
    split_ifs <;> first | rfl | omega | (rw [List.getElem?_eq_none (by omega)]; rfl) | rw [List.getElem?_eq_none (by omega)]
  have k {a} (h : Shows a A fun η => (all.getD (index A η) 0 : ℚ)) := And.intro h.1 fun θ => (h.2 θ).congr fun η _ => congrArg (fun q : ℚ => (q : F)) (e _)
  show Gives (((s.numbers.lookup (A, all)).elim _ _ : XV _) s r) _ _
  cases u : s.numbers.lookup (A, all) with
  | some a => obtain ⟨_, _, v, -⟩ := List.lookup_eq_some_iff.1 u; exact .pure ⟨⟨⟨_, rfl⟩, c, rfl⟩, k (c ((A, all), a) (by simp [v])).1⟩
  | none =>
    refine (makes_exactNumbers b (by simp; omega) n).bind fun a _ _ h => .pure ⟨⟨⟨_, rfl⟩, List.forall_mem_cons.2 ⟨⟨h, ?_⟩, c⟩, rfl⟩, k h⟩
    simp only [List.rightpad, List.forall_mem_append, List.mem_replicate]
    exact ⟨⟨fun _ z => z.2 ▸ .zero, d⟩, fun _ z => z.2 ▸ .zero⟩
theorem powers {count step} (b : Bare A) : Places (placed.V A 0 (Bfloat.powers count step)) fun y =>
    ∀ θ, Has y θ fun η => if index A η < count then 2 ^ (step * index A η) else 0 := fun s r n c =>
  (placed b (by simp [Bfloat.powers]) s r n c).mono fun _ _ _ => .imp_right fun h θ => (h.2 θ).congr fun η _ => by
    by_cases u : index A η < count <;> simp [Bfloat.powers, u]
theorem numberIn {count} (F : Fields t [("on", 1)] true) : Places (numberIn.V t 0 count) fun a => ∀ θ, Has a θ <| sumOn (t.slots ++ t.lanes) fun ξ =>
    t.at θ ξ 0 * if index t.slots ξ < count then 2 ^ (32 * index t.slots ξ + index t.lanes ξ) else 0 := by
  have p := F.good.axes.of_sub (B := t.slots ++ t.lanes) (F.good.axes.1.sublist (by simp [Grid.axes.V])) (by simp [Grid.axes.V])
  have b := List.forall_mem_append.1 p.2.1
  refine (powers b.1).bind fun u hu => (powers b.2).bind fun v hv => ?_
  rw [F.field]
  have h θ := ((Has.run (θ := θ) (first := 0) (n := 1) F.good F.width.ge).mul ((hu θ).mul (hv θ))).summed p.1 p.2.1
  refine (lift fun _ => (gives_stored ((h 0).1.sized _ ▸ (h 0).1.axes.2.1)).mono fun _ _ _ q => q.2.2).bind fun a q => pure fun θ =>
    (q _ _ (h θ)).congr fun η r => sumOn_congr r fun ξ s _ => ?_
  simp [offset, F.good.lanes ▸ index_lt s (A := t.lanes) (by simp [F.good.lanes]), pow_add]
end Places
theorem gives_table [Outline] {name j1 along j2 slots lane fields hashed align fill lanes} (p : Bare (j1 ++ along ++ j2 ++ slots ++ lanes)) :
    Gives (table.V name j1 along j2 slots lane fields hashed align fill lanes r) n fun y n' => let t := y.1
      (n ≤ t.table.id ∧ t.table.id < n') ∧ (t.table.rules = [] ∧ t.table.coded = [] ∧ t.table.name = name) ∧ Fields t fields hashed ∧
      y.2 = { r with tables := r.tables ++ [⟨t, [], [], []⟩], unhashed := r.unhashed ++ if hashed then [t] else [] } ∧
      t.card = Model.card ∧ t.j1 = j1 ∧ t.along = along ∧ t.j2 = j2 ∧ t.slots = slots ∧ t.lanes = lanes := by
  refine Gives.require.lifted fun _ _ le s => Gives.fresh.lifted fun id _ _ i => Gives.require.lifted fun _ _ le' q => .pure ?_
  simp only [Bare, List.forall_mem_append] at p
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := p
  refine (fun G => ⟨⟨le.trans i.1, i.2.trans_le le'⟩, ⟨rfl, rfl, rfl⟩, ⟨G, rfl, rfl, fun key => ?_⟩, rfl, rfl, bare_eq a, bare_eq b, bare_eq c, bare_eq d, rfl⟩) ?_; swap
  · exact congrArg (fun y : ℕ × ℕ => Grid.V.run _ y.1 y.2) (lookup_fields fields key)
  · refine ⟨proper_of (of_decide_eq_true q).1 ?_, ?_, (of_decide_eq_true s).2.1, ⟨by rw [bare_eq a], by rw [bare_eq b], ?_⟩, ⟨chunksOf_none a b c, rfl⟩,
      (of_decide_eq_true s).2.2.2⟩
    · simp only [Grid.axes.V, Grid.place.V, bare_eq a, bare_eq b, bare_eq c, bare_eq d, List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨⟨rfl, ⟨(a · · |>.2), (b · · |>.2)⟩, (c · · |>.2)⟩, (d · · |>.2)⟩, (e · · |>.2)⟩
    · simp only [List.forall_mem_map, List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨⟨⟨rfl, (a · · |>.2)⟩, (b · · |>.2)⟩, (c · · |>.2)⟩, (d · · |>.2)⟩
    · rw [bare_eq c, bare_eq d]; exact Nat.div_mul_cancel (max_dvd (by simp) fun k m => (of_decide_eq_true (List.mem_filter.1 m).2).2.1)
/-- A change of the newest table. -/
theorem gives_change {φ y ys} (e : r.tables = ys ++ [y]) (old : ∀ u ∈ ys, u.id ≠ t.table.id) (new : y.id = t.table.id) :
    Gives (Grid.change.V t φ r) n fun z _ => z.2 = { r with tables := ys ++ [φ y] } :=
  Gives.require.bind fun _ _ _ _ => .pure (by
    simp only [e, List.map_append, List.map_cons, if_pos new, List.map_nil]; rw [List.map_congr_left fun u m => if_neg (old u m), List.map_id'])
end Readable.Direct.Dy
