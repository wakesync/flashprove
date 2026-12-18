-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where the entries of a table on named axes lie among its rows. -/
import Direct.Closing
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open List
variable [Setting] {θ θ' : Tabs F} {η ξ : Place} {t : Grid.V} {k j : ℕ} {y : Ruled.V} {honest : Bool}

theorem exists_indices {gs : List Axes} {is} (n : gs.flatten.Nodup) (h : Forall₂ (fun A i => i < Readable.volume A) gs is) :
    ∃ η, InRange η ∧ gs.map (index · η) = is := by
  induction h with
  | nil => exact ⟨0, .zero, rfl⟩
  | cons p _ ih =>
    obtain ⟨a, b, c⟩ := nodup_append.1 n; obtain ⟨η, r, rfl⟩ := ih b; obtain ⟨ξ, s, u, rfl⟩ := exists_index a r p
    exact ⟨ξ, s, congrArg _ (map_congr_left fun B m => index_congr fun v x => u v fun z => c v z v (mem_flatten.2 ⟨B, m, x⟩) rfl)⟩
theorem volume_pos {A : Axes} (h : ∀ v ∈ A, 0 < v.size) : 0 < Readable.volume A := List.prod_pos (by simpa using h)
theorem indices_inj {gs : List Axes} (p : ∀ v ∈ gs.flatten, 0 < v.size) (r : InRange η) (s : InRange ξ)
    (h : gs.map (index · η) = gs.map (index · ξ)) : ∀ v ∈ gs.flatten, η v = ξ v := fun v m =>
  let ⟨A, a, b⟩ := mem_flatten.1 m
  index_inj r s (volume_pos fun w x => p w (mem_flatten.2 ⟨A, a, x⟩)) (map_inj_left.1 h A a) v b

abbrev _root_.Readable.Grid.V.rows (t : Grid.V) : ℕ := Table.rows.V t.table
def _root_.Readable.Grid.V.groups (t : Grid.V) : List Axes := [[t.card], t.j1, t.along, t.j2 ++ t.slots, t.lanes]
/-- Card, j1, a, long row and lane of plane k. -/
def _root_.Readable.Grid.V.spot (t : Grid.V) (η : Place) (k : ℕ) : List ℕ := let i := index (t.j2 ++ t.slots) η
  [η t.card, index t.j1 η, index t.along η, t.rows * (i / t.table.slots) + (t.table.width * (i % t.table.slots) + k), index t.lanes η]
/-- P holds of all places and lanes, as functions of the row. -/
def _root_.Readable.Grid.V.Columns (t : Grid.V) (θ : Tabs F) (P : (ℕ → F) → Prop) : Prop :=
  ∀ j1 < t.table.J1, ∀ j2 < t.table.J2, ∀ a < t.table.A, ∀ card < t.card.size, ∀ lane < 32,
    P fun row => θ t.table.id [card, j1, a, t.rows * j2 + row, lane]
theorem groups_flatten : t.groups.flatten = Grid.axes.V t := by simp [Grid.V.groups, Grid.axes.V, Grid.place.V]
theorem at_congr (h : ∀ v ∈ Grid.axes.V t, η v = ξ v) (e : θ t.table.id = θ' t.table.id) : t.at θ η = t.at θ' ξ := by
  funext k; simp only [Grid.V.at, map_congr_left h, Grid.V.bit, e]
variable (G : t.Fair)
include G
theorem live_congr (h : ∀ v ∈ Grid.axes.V t, η v = ξ v) : t.live η ↔ t.live ξ :=
  alive_congr (by rwa [Grid.sized.V, bare_masked, G.axes.2.1.unmasked.bare])
theorem at_spot : t.at θ η k = θ t.table.id (t.spot η k) := by rw [G.at_eq, add_assoc]; rfl
theorem rows_fit : t.table.slots * t.table.width ≤ t.rows := by
  have := G.align; have := Nat.div_add_mod (t.table.slots * t.table.width + t.table.align - 1) t.table.align
  have := Nat.mod_lt (t.table.slots * t.table.width + t.table.align - 1) G.align
  simp only [Grid.V.rows, Table.rows.V, roundUp, ceilDiv]; rw [mul_comm _ t.table.align]; omega
theorem group_pos {A} (m : A ∈ t.groups) : 0 < Readable.volume A :=
  volume_pos fun v x => G.axes.2.2 v (groups_flatten ▸ mem_flatten.2 ⟨A, m, x⟩)
theorem slots_pos : 0 < t.table.slots := Nat.pos_of_mul_pos_left (G.sizes.2.2 ▸ group_pos G (by simp [Grid.V.groups]))
theorem long_inj {a b c d} (x : b < t.rows) (z : d < t.rows) (h : t.rows * a + b = t.rows * c + d) : a = c ∧ b = d := by
  have u := congrArg (· % t.rows) h; have w := congrArg (· / t.rows) h
  simpa [Nat.mul_add_div (Nat.zero_lt_of_lt x), Nat.mod_eq_of_lt, Nat.div_eq_of_lt, x, z] using And.intro w u
theorem spot_inj (r : InRange η) (s : InRange ξ) (a : k < t.table.width) (b : j < t.table.width) (h : t.spot η k = t.spot ξ j) :
    k = j ∧ ∀ v ∈ Grid.axes.V t, η v = ξ v := by
  simp only [Grid.V.spot, cons.injEq, and_true] at h
  obtain ⟨p, q⟩ := long_inj G (row_lt (rows_fit G) (Nat.mod_lt _ (slots_pos G)) a) (row_lt (rows_fit G) (Nat.mod_lt _ (slots_pos G)) b) h.2.2.2.1
  have u := congrArg (· % t.table.width) q; have w := congrArg (· / t.table.width) q
  simp only [Nat.mul_add_div (Nat.zero_lt_of_lt a), Nat.mul_add_mod, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, a, b, add_zero] at u w
  refine ⟨u, groups_flatten ▸ indices_inj (groups_flatten ▸ G.axes.2.2) r s ?_⟩
  have : index (t.j2 ++ t.slots) η = index (t.j2 ++ t.slots) ξ := by rw [← Nat.div_add_mod (index _ η) t.table.slots, p, w, Nat.div_add_mod]
  simp only [Grid.V.groups, map_cons, index_one, h, this, map_nil]
theorem exists_spot {card j1 a j2 slot lane} (h : card < t.card.size ∧ j1 < t.table.J1 ∧ a < t.table.A ∧ j2 < t.table.J2 ∧ lane < 32)
    (s : slot < t.table.slots) : ∃ η, InRange η ∧ ∀ k, t.spot η k = [card, j1, a, t.rows * j2 + (t.table.width * slot + k), lane] := by
  obtain ⟨η, r, e⟩ := exists_indices (gs := t.groups) (is := [card, j1, a, t.table.slots * j2 + slot, lane]) (groups_flatten ▸ G.axes.1)
    (.cons (by simpa using h.1) <| .cons (G.sizes.1 ▸ h.2.1) <| .cons (G.sizes.2.1 ▸ h.2.2.1) <| .cons (G.sizes.2.2 ▸ by nlinarith [h.2.2.2.1]) <|
      .cons (G.lanes ▸ h.2.2.2.2) .nil)
  simp only [Grid.V.groups, map_cons, index_one, cons.injEq] at e
  exact ⟨η, r, fun k => by simp [Grid.V.spot, e, Nat.mul_add_div (slots_pos G), Nat.mod_eq_of_lt, Nat.div_eq_of_lt, s]⟩
theorem at_columns {Q : (ℕ → F) → Prop} : (∀ η, InRange η → Q (t.at θ η)) ↔
    t.Columns θ fun x => ∀ slot < t.table.slots, Q fun k => x (t.table.width * slot + k) := by
  refine ⟨fun h j1 a j2 b _ c card d lane e slot s => ?_, fun h η r => ?_⟩
  · obtain ⟨η, r, u⟩ := exists_spot G ⟨d, a, c, b, e⟩ s
    simpa only [← u, ← at_spot G] using h η r
  · have lt {A} (m : A ∈ t.groups) := index_lt r (group_pos G m)
    simp only [Grid.V.groups, mem_cons, forall_eq_or_imp] at lt
    rw [show t.at θ η = _ from funext fun k => at_spot G]
    exact h _ (G.sizes.1 ▸ lt.2.1) _ ((Nat.div_lt_iff_lt_mul (slots_pos G)).2 (G.sizes.2.2 ▸ lt.2.2.2.1)) _ (G.sizes.2.1 ▸ lt.2.2.1) _
      (by simpa using lt.1) _ (G.lanes ▸ lt.2.2.2.2.1) _ (Nat.mod_lt _ (slots_pos G))
omit G
/-- What the stage shows of a table's rows. -/
def _root_.Readable.Grid.V.Kept (t : Grid.V) (x : ℕ → F) : Prop :=
  (∀ i < t.rows, Bit (x i)) ∧ Obeys t.table.rules t.table.slots t.table.width t.table.zeros t.rows x
def _root_.Readable.Grid.V.Padded (t : Grid.V) (θ : Tabs F) : Prop := t.Columns θ fun x => ∀ i < t.rows, t.table.slots * t.table.width ≤ i → x i = 0
/-- **In the stage's words.** -/
theorem kept_iff (G : t.Fair) : t.Columns θ t.Kept ↔ t.Padded θ ∧ ∀ η, InRange η →
    (∀ k < t.table.width, Bit (t.at θ η k)) ∧ ∀ rule ∈ t.table.rules, ruleAt rule t.table.width (t.at θ η) = 0 := by
  rw [at_columns G (Q := fun x => (∀ k < t.table.width, Bit (x k)) ∧ ∀ rule ∈ t.table.rules, ruleAt rule t.table.width x = 0)]
  have (x : ℕ → F) : t.Kept x ↔ (∀ i < t.rows, t.table.slots * t.table.width ≤ i → x i = 0) ∧ ∀ slot < t.table.slots,
      (∀ k < t.table.width, Bit (x (t.table.width * slot + k))) ∧ ∀ rule ∈ t.table.rules, ruleAt rule t.table.width (fun k => x (t.table.width * slot + k)) = 0 := by
    rw [Grid.V.Kept, G.plain.1]
    refine ⟨fun h => ⟨h.2.1, fun s a => ⟨fun k b => h.1 _ (row_lt (rows_fit G) a b), h.2.3 s a⟩⟩, fun h => ⟨fun i a => ?_, h.1, nofun, fun s a => (h.2 s a).2⟩⟩
    by_cases c : t.table.slots * t.table.width ≤ i; · exact .inl (h.1 i a c)
    have p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (not_le.1 c))
    exact Nat.div_add_mod i _ ▸ (h.2 _ ((Nat.div_lt_iff_lt_mul p).2 (not_le.1 c))).1 _ (Nat.mod_lt _ p)
  simp only [Grid.V.Padded, Grid.V.Columns, this, imp_and, forall_and]
/-- Columns with the same entries and zeros behind them are equal. -/
theorem columns_agree (G : t.Fair) {card j1 a j2 lane} (h : card < t.card.size ∧ j1 < t.table.J1 ∧ a < t.table.A ∧ j2 < t.table.J2 ∧ lane < 32)
    (pad : ∀ i < t.rows, t.table.slots * t.table.width ≤ i → θ t.table.id [card, j1, a, t.rows * j2 + i, lane] = 0) (pad' : t.Padded θ')
    (e : ∀ η, InRange η → ∀ slot < t.table.slots, (∀ k, t.spot η k = [card, j1, a, t.rows * j2 + (t.table.width * slot + k), lane]) →
      ∀ k < t.table.width, t.at θ η k = t.at θ' η k) :
    ∀ i < t.rows, θ t.table.id [card, j1, a, t.rows * j2 + i, lane] = θ' t.table.id [card, j1, a, t.rows * j2 + i, lane] := fun i x => by
  by_cases c : t.table.slots * t.table.width ≤ i
  · exact (pad i x c).trans (pad' _ h.2.1 _ h.2.2.2.1 _ h.2.2.1 _ h.1 _ h.2.2.2.2 i x c).symm
  have p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (not_le.1 c)); have s := (Nat.div_lt_iff_lt_mul p).2 (not_le.1 c)
  obtain ⟨η, r, u⟩ := exists_spot G h s
  simpa only [at_spot G, u, Nat.div_add_mod] using e η r _ s u _ (Nat.mod_lt i p)
/-- A table with these entries, and 0 elsewhere. -/
def _root_.Readable.Grid.V.fill (t : Grid.V) (P : Place → ℕ → F → Prop) (l : List ℕ) : F := open Classical in
  if h : ∃ c, ∃ η, InRange η ∧ ∃ k < t.table.width, l = t.spot η k ∧ P η k c then h.choose else 0
theorem fill_padded (G : t.Fair) {P} (e : θ t.table.id = t.fill P) : t.Padded θ := fun j1 _ j2 _ a _ card _ lane _ i x z => by
  refine e ▸ dif_neg fun ⟨_, η, _, k, lt, h, _⟩ => ?_
  simp only [Grid.V.spot, cons.injEq] at h
  have p := Nat.mod_lt (index (t.j2 ++ t.slots) η) (slots_pos G)
  exact (row_lt le_rfl p lt).not_ge ((long_inj G x (row_lt (rows_fit G) p lt) h.2.2.2.1).2 ▸ z)
theorem fill_at (G : t.Fair) {P} (e : θ t.table.id = t.fill P) (r : InRange η) (lt : k < t.table.width) {c} (h : P η k c) :
    ∃ ξ, InRange ξ ∧ (∀ v ∈ Grid.axes.V t, η v = ξ v) ∧ P ξ k (t.at θ η k) := by
  have x : ∃ c, ∃ ξ, InRange ξ ∧ ∃ j < t.table.width, t.spot η k = t.spot ξ j ∧ P ξ j c := ⟨c, η, r, k, lt, rfl, h⟩
  obtain ⟨ξ, s, j, a, b, p⟩ := x.choose_spec; obtain ⟨rfl, u⟩ := spot_inj G r s lt a b
  exact ⟨ξ, s, u, by rwa [at_spot G, e, Grid.V.fill, dif_pos x]⟩
theorem fill_none (G : t.Fair) {P} (e : θ t.table.id = t.fill P) (r : InRange η)
    (h : ∀ ξ, InRange ξ → (∀ v ∈ Grid.axes.V t, η v = ξ v) → ∀ c, ¬P ξ k c) (lt : k < t.table.width) : t.at θ η k = 0 := by
  rw [at_spot G, e]; refine dif_neg fun ⟨c, ξ, s, j, a, b, p⟩ => ?_
  obtain ⟨rfl, u⟩ := spot_inj G r s lt a b; exact h ξ s u c p
/-- Its dead entries are 0. -/
def _root_.Readable.Grid.V.Dark (t : Grid.V) (θ : Tabs F) : Prop := ∀ η, InRange η → ¬t.live η → ∀ k < t.table.width, t.at θ η k = 0
theorem fill_dark (G : t.Fair) {P : Place → ℕ → F → Prop} (e : θ t.table.id = t.fill fun η k c => t.live η ∧ P η k c) : t.Dark θ :=
  fun _ r d _ => fill_none G e r fun _ _ u _ p => d ((live_congr G u).2 p.1)
end Readable.Direct
