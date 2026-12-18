-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables on named axes that may lie in pages, in the stage's words. -/
import Direct.Rest
import Direct.Chunks
import Direct.Copies
import Direct.StageSeats
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List
variable [Setting] {t : Grid.V} {θ : Tabs F} {η : Place} {y z : Ruled.V} {x : Stage.V}
theorem sizes_pos (G : t.Fair) : 0 < t.card.size ∧ 0 < t.table.J1 ∧ 0 < t.table.A ∧ 0 < t.table.J2 :=
  ⟨G.axes.2.2 _ mem_cons_self, G.sizes.1 ▸ group_pos G (by simp [Grid.V.groups]), G.sizes.2.1 ▸ group_pos G (by simp [Grid.V.groups]),
    Nat.pos_of_mul_pos_right (G.sizes.2.2 ▸ group_pos G (by simp [Grid.V.groups]))⟩
theorem live_chunk (G : t.Fair) (r : InRange η) : t.table.liveAt (t.table.J2 * index t.j1 η + index (t.j2 ++ t.slots) η / t.table.slots) = ind (t.live η) := by
  refine .trans ?_ (G.paged.1 η r).symm
  cases e : t.table.paged; · simp only [Table.V.liveAt, e, Option.elim]
  have s := (G.paged.2 _ e).2; have p := slots_pos G; have := G.sizes.2.2
  rw [volume_append, ← s] at this
  rw [index_append, index_append, ← s, (two_digits (s ▸ index_lt r (s ▸ p))).1, Nat.eq_of_mul_eq_mul_right p this]
theorem by_chunk (G : t.Fair) (card : t.card.size = cardCount) {Q : F → (ℕ → F) → Prop} : (∀ η, InRange η → Q (ind (t.live η)) (t.at θ η)) ↔
    t.table.ByChunk θ fun live x => ∀ slot < t.table.slots, Q live fun k => x (t.table.width * slot + k) := by
  refine ⟨fun h j1 a j2 b i c n d lane e slot s => ?_, fun h η r => ?_⟩
  · obtain ⟨η, r, u⟩ := exists_indices (gs := t.groups) (is := [n, j1, i, t.table.slots * j2 + slot, lane]) (groups_flatten ▸ G.axes.1)
      (.cons (by simpa [card] using d) <| .cons (G.sizes.1 ▸ a) <| .cons (G.sizes.2.1 ▸ c) <| .cons (G.sizes.2.2 ▸ digits_lt b s) <| .cons (G.lanes ▸ e) .nil)
    simp only [Grid.V.groups, map_cons, index_one, cons.injEq] at u
    have := h η r; rw [← live_chunk G r, show t.at θ η = _ from funext fun k => at_spot G] at this
    simpa only [Grid.V.spot, u, two_digits s] using! this
  · have lt {A} (m : A ∈ t.groups) := index_lt r (group_pos G m)
    simp only [Grid.V.groups, mem_cons, forall_eq_or_imp] at lt
    rw [show t.at θ η = _ from funext fun k => at_spot G, ← live_chunk G r]
    exact h _ (G.sizes.1 ▸ lt.2.1) _ ((Nat.div_lt_iff_lt_mul (slots_pos G)).2 (G.sizes.2.2 ▸ lt.2.2.2.1)) _ (G.sizes.2.1 ▸ lt.2.2.1) _
      (by simpa [card] using lt.1) _ (G.lanes ▸ lt.2.2.2.2.1) _ (Nat.mod_lt _ (slots_pos G))
/-- **In the stage's words.** -/
theorem lives_grid (G : t.Fair) (card : t.card.size = cardCount) : t.table.Lives θ ↔ t.Padded θ ∧ t.Dark θ ∧ ∀ η, InRange η → t.live η →
    (∀ k < t.table.width, Bit (t.at θ η k)) ∧ ∀ rule ∈ t.table.rules, ruleAt rule t.table.width (t.at θ η) = 0 := by
  have a := by_chunk (θ := θ) G card (Q := fun l x => l ≠ 1 → ∀ k < t.table.width, x k = 0)
  have b := by_chunk (θ := θ) G card (Q := fun l x => l = 1 → (∀ k < t.table.width, Bit (x k)) ∧ ∀ rule ∈ t.table.rules, ruleAt rule t.table.width x = 0)
  simp only [ne_eq, ind_eq_one] at a b
  have key (l : F) (x : ℕ → F) : (l ≠ 1 → ∀ i < t.rows, x i = 0) ∧ (∀ i < t.rows, Bit (x i)) ∧ (l = 1 → Obeys t.table.rules t.table.slots t.table.width 0 t.rows x) ↔
      (∀ i < t.rows, t.table.slots * t.table.width ≤ i → x i = 0) ∧ (∀ s < t.table.slots, ¬l = 1 → ∀ k < t.table.width, x (t.table.width * s + k) = 0) ∧
      ∀ s < t.table.slots, l = 1 → (∀ k < t.table.width, Bit (x (t.table.width * s + k))) ∧
        ∀ rule ∈ t.table.rules, ruleAt rule t.table.width (fun k => x (t.table.width * s + k)) = 0 := by
    have all {P : F → Prop} (z : P 0) (pad : ∀ i < t.rows, t.table.slots * t.table.width ≤ i → x i = 0)
        (h : ∀ s < t.table.slots, ∀ k < t.table.width, P (x (t.table.width * s + k))) : ∀ i < t.rows, P (x i) := fun i a => by
      by_cases c : t.table.slots * t.table.width ≤ i; · rwa [pad i a c]
      have p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (not_le.1 c))
      exact Nat.div_add_mod i _ ▸ h _ ((Nat.div_lt_iff_lt_mul p).2 (not_le.1 c)) _ (Nat.mod_lt _ p)
    by_cases e : l = 1 <;> simp only [e, ne_eq, not_true, not_false_iff, false_imp_iff, true_imp_iff, implies_true, true_and, and_true]
    · exact ⟨fun h => ⟨h.2.1, fun s a => ⟨fun k b => h.1 _ (row_lt (rows_fit G) a b), h.2.3 s a⟩⟩,
        fun h => ⟨all (.inl rfl) h.1 fun s a => (h.2 s a).1, h.1, nofun, fun s a => (h.2 s a).2⟩⟩
    · exact ⟨fun h => ⟨fun i a _ => h.1 i a, fun s a k b => h.1 _ (row_lt (rows_fit G) a b)⟩,
        fun h => have := all (P := (· = 0)) rfl h.1 h.2; ⟨this, fun i a => .inl (this i a)⟩⟩
  rw [Grid.V.Dark, a, b, Table.V.Lives, G.plain.1]
  simp only [Table.V.Dark, Table.V.ByChunk, Grid.V.Padded, Grid.V.Columns, card, ← forall_and]
  iterate 10 refine forall_congr' fun _ => ?_
  simp only [forall_and] at key ⊢; exact key _ _
theorem _root_.Readable.Grid.V.Fair.housable (G : t.Fair) (paging : t.table.paged.isSome → Paging) : t.table.Housable :=
  let ⟨_, _, _, _⟩ := sizes_pos G
  ⟨(absurd G.plain.2.1 ·), G.align, ⟨G.plain.1.trans_le zero_le, fun _ => G.plain.1⟩, fun e => ⟨paging e, by positivity, fun _ => G.bit⟩⟩
theorem _root_.Readable.Tensor.V.Fair.sound {a : Tensor.V} (G : a.Fair) : a.Sound := ⟨G.axes.1, fun v m => ⟨G.axes.2.2 v m, (G.axes.2.1 v m).2⟩, G.terms⟩
theorem _root_.Readable.Ruled.V.Good.shaped (G : y.Good) : y.Shaped :=
  ⟨fun a m => (G.rules a m).sound, G.grid.masks, fun a m => (fair_atom.1 (G.wholes a m)).1, G.under, fun a m θ η _ d => val_atom ▸ G.dark a m θ η d⟩
theorem _root_.Readable.CopyOf.shaped {q k} (C : CopyOf q k y z) : z.Shaped := by
  refine ⟨fun a m => let ⟨x, y, z⟩ := C.shape.1 a m; ⟨x, y, z⟩, C.shape.2.1, C.shape.2.2.1, fun a m η h v u k i => ?_, fun a m => (C.wholes a m).2.2⟩
  obtain ⟨wide, e⟩ := C.grid.placed v u k i
  refine h v (mem_filter.2 ⟨mem_filter.2 ⟨u, decide_eq_true ((C.rules a m).2.2.2 ?_)⟩, decide_eq_true wide⟩) k i
  simp only [Grid.V.seat, Grid.place.V, mem_append, mem_cons] at e ⊢; tauto
/-- A constraint counts where its table is live. -/
theorem _root_.Readable.Ruled.V.Shaped.on (S : z.Shaped) {a} (m : a ∈ z.rules) : let b := Tensor.on.V a (Grid.sized.V z.toGrid)
    b.Sound ∧ ∀ θ, b.Zero θ ↔ ∀ η, InRange η → z.toGrid.live η → a.val θ η = 0 := by
  have h := S.rules a m; set A := among (Grid.sized.V z.toGrid) a.axes
  have s w (i : w ∈ A) : { w with masks := [] } ∈ a.axes := by simpa using (mem_filter.1 i).2
  have f := (S.sized.sub (filter_subset_self _) : Fitted A).fitting fun w i => (h.axes _ (s w i)).1
  refine ⟨⟨h.nodup, h.axes, forall_mem_map.2 fun u i => confined_good (h.terms u i) f⟩, fun θ => forall₂_congr fun η r => ?_⟩
  have : (Tensor.on.V a (Grid.sized.V z.toGrid)).val θ η = ind (Alive (many A) η) * a.val θ η := by
    simp only [Tensor.V.val, Tensor.on.V, sumVal_eq, map_map, ← List.sum_map_mul_left, ← opened_false]
    exact congrArg _ (map_congr_left fun u i => confined_val (h.terms u i) f (forall_mem_map.2 s))
  rw [this]; by_cases l : z.toGrid.live η
  · simp [ind_pos (Alive.sub l (filter_subset_self _) : Alive A η).many, l]
  · simp [A, ind_neg (mt (S.under a m η) l), l]
/-- A table that closes, by itself or in a region. -/
theorem Within.lives {γ w tables S base u} (h : Within x γ w) (seats : x.Seats tables S base) (clean : x.Clean γ.θ) (m : u ∈ tables) (ok : u.Housable) :
    u.Lives γ.θ ∧ KL.clip (u.slab.shape cardCount) (γ.θ u.id) = γ.θ u.id ∧ 0 < Table.rows.V u := by
  obtain b | ⟨R, a, v, b, e, -⟩ := seats.own u m
  · obtain ⟨s, a, rfl⟩ := mem_map.1 b; have ok := h.laid.2.1; have k := mem_map_of_mem (f := Placed.V.slab) a
    have := (h.own a).trans (ok.switch_mem k); rw [h.laid.2.2.1] at this
    exact ⟨(lives_iff (h.tables s a).1.paged).2 (clean.1 s a), (congrArg _ this).trans ((KL.clip_clip ..).trans this.symm), (ok.each _ k).2.2.2.2.2.2⟩
  obtain ⟨id, -, slab, paged, -⟩ := of_cut e; have F := (h.lodged.1.each R a).1; obtain ⟨p, q⟩ := F.each b
  refine ⟨(lives_cut e ((p.zeros.2 (.inr q)).trans (ok.zeros.2 (.inr (paged ▸ q))).symm)).1 ((clean.2 R a).2 v b),
    slab ▸ id ▸ (Fine.dark F (h.viewed a) v b).2, ?_⟩
  exact (F.wide v b).trans_eq (congrArg Slab.rows slab)
end Readable.Direct
