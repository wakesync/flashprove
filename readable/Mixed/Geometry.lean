-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where tenants lie in their house. -/
import Mixed.Lodged
import Direct.StageRootC
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.House.V
open Direct Finset KL
local notation "F" => Direct.F
variable [Setting] {X : House.V} {σ : Sides} {x y : Tenant.V} {θ : Tabs F} {j1 j2 a k1 k2 b p q row : ℕ}
local notation "c" => cardCount
/-- The place q of page p is one of x. -/
def Holds (X : House.V) (x : Tenant.V) (p q : ℕ) : Prop :=
  ∃ j1 < x.toTable.J1, ∃ a < x.toTable.A, ∃ j2 < x.toTable.J2, p = page x j1 j2 ∧ q = X.place x a
omit [Setting] in
theorem sum_one {α} {l : List α} {P : α → Prop} (h : l.Pairwise fun a b => ¬(P a ∧ P b)) (v : F) :
    (l.map fun a => if P a then v else 0).sum = if ∃ a ∈ l, P a then v else 0 := by
  induction h with
  | nil => simp
  | @cons a l k _ ih => by_cases e : P a <;> simp [e, ih]; exact fun b m u => (k b m ⟨e, u⟩).elim
namespace Built
variable (h : X.Built)
include h
theorem sizes : X.toTable.J2 = 1 ∧ X.toTable.width = 1 ∧ X.toTable.rules = [] ∧ X.toTable.zeros = 0 ∧ X.toTable.align = 4 ∧ X.toTable.coded = [] ∧
    X.toTable.paged = none := by rw [h.shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem slots_le : X.toTable.slots ≤ X.rows := by
  have : _ ≤ X.rows := le_roundUp (a := X.toTable.slots * X.toTable.width) (h.sizes.2.2.2.2.1 ▸ four_pos : 0 < X.toTable.align)
  rwa [h.sizes.2.1, mul_one] at this
variable (m : x ∈ X.tenants)
include m
theorem pos : 0 < x.toTable.J1 ∧ 0 < x.toTable.A ∧ 0 < x.toTable.J2 ∧ 0 < x.rows := by
  simpa only [CanonicallyOrderedAdd.mul_pos, and_assoc] using (h.each x m).2.2.2.1
theorem A_le : x.toTable.A ≤ X.toTable.A := by rw [h.shape]; exact le_foldl_max (List.mem_map_of_mem (f := (·.toTable.A)) m) 0
theorem rows_le : x.rows ≤ X.toTable.slots := by rw [h.shape]; exact le_foldl_max (List.mem_map_of_mem m) 0
theorem outer_dvd : X.outer ∣ X.toTable.A := by
  have : X.toTable.A = largest (X.tenants.map (·.toTable.A)) := by rw [h.shape]; rfl
  rw [this, largest]
  have : ∀ n ∈ X.tenants.map (·.toTable.A), X.outer ∣ n := List.forall_mem_map.2 fun y u => (h.each y u).2.2.1
  revert this; generalize X.tenants.map _ = l; generalize e : 0 = z; have : X.outer ∣ z := e ▸ dvd_zero _
  clear e; induction l generalizing z with
  | nil => exact fun _ => this
  | cons a l ih => exact fun u => ih _ (by rw [max_def]; split; exacts [u a (.head _), this]) fun n v => u n (.tail _ v)
theorem place_lt (ha : a < x.toTable.A) : X.place x a < X.toTable.A := by
  obtain ⟨n, e⟩ := (h.each x m).2.2.1; obtain ⟨N, E⟩ := h.outer_dvd m; have le := h.A_le m
  have o := h.outer
  rw [place, e, E, Nat.mul_div_cancel_left _ o, Nat.mul_div_cancel_left _ o]; rw [e] at ha; rw [e, E] at le
  have n0 : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ha)
  exact digits_lt (Nat.div_lt_of_lt_mul (mul_comm n _ ▸ ha)) ((Nat.mod_lt _ n0).trans_le (Nat.le_of_mul_le_mul_left le o))
theorem place_inj (ha : a < x.toTable.A) (e : X.place x a = X.place x b) : a = b := by
  have n0 : 0 < x.toTable.A / X.outer := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt ha) (h.each x m).2.2.1) h.outer
  have le : _ / X.outer ≤ _ := Nat.div_le_div_right (h.A_le m)
  have u := two_digits (a := a / (x.toTable.A / X.outer)) ((Nat.mod_lt a n0).trans_le le)
  have v := two_digits (a := b / (x.toTable.A / X.outer)) ((Nat.mod_lt b n0).trans_le le)
  rw [place, place] at e; rw [e] at u
  rw [← Nat.div_add_mod a (x.toTable.A / X.outer), u.1.symm.trans v.1, u.2.symm.trans v.2, Nat.div_add_mod]
theorem pages_le : x.page + Table.chunks.V x.toTable ≤ X.toTable.J1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have two := (h.each _ m).2.1
  rw [h.pages i _ (List.getElem?_eq_getElem hi)]
  refine le_trans (b := pagesFor.V X.tenants X.tenants[i].toTenancy.side) ?_ ?_
  · have e := List.take_append_drop i X.tenants
    rw [List.drop_eq_getElem_cons hi] at e; generalize X.tenants[i] = x at *
    conv_rhs => rw [pagesFor.V, ← e]
    simp
  · rw [h.shape]; generalize X.tenants[i].toTenancy.side = s at two; interval_cases s; exacts [le_max_left .., le_max_right ..]
omit h m in
theorem page_lt' (h1 : j1 < x.toTable.J1) (h2 : j2 < x.toTable.J2) : x.page ≤ page x j1 j2 ∧ page x j1 j2 < x.page + Table.chunks.V x.toTable :=
  ⟨by unfold page; omega, by have := digits_lt h1 h2; unfold page Table.chunks.V; omega⟩
theorem page_lt (h1 : j1 < x.toTable.J1) (h2 : j2 < x.toTable.J2) : page x j1 j2 < X.toTable.J1 := (page_lt' h1 h2).2.trans_le (h.pages_le m)
theorem holds_lt (k : X.Holds x p q) : p < X.toTable.J1 ∧ q < X.toTable.A :=
  let ⟨_, a, _, b, _, d, e, f⟩ := k; ⟨e ▸ h.page_lt m a d, f ▸ h.place_lt m b⟩
theorem at_inj (h2 : j2 < x.toTable.J2) (g2 : k2 < x.toTable.J2) (ha : a < x.toTable.A) (e : page x j1 j2 = page x k1 k2) (f : X.place x a = X.place x b) :
    j1 = k1 ∧ a = b ∧ j2 = k2 := by
  have u := two_digits (a := j1) h2; have v := two_digits (a := k1) g2
  rw [show x.toTable.J2 * j1 + j2 = x.toTable.J2 * k1 + k2 by unfold page at e; omega] at u
  exact ⟨u.1.symm.trans v.1, h.place_inj m ha f, u.2.symm.trans v.2⟩
/-- A sum over a tenant's places, as one over those of the house. -/
theorem sum_places (f : ℕ → ℕ → F) : ∑ j1 ∈ range x.toTable.J1, ∑ a ∈ range x.toTable.A, ∑ j2 ∈ range x.toTable.J2, f (page x j1 j2) (X.place x a) =
    ∑ p ∈ range X.toTable.J1, ∑ q ∈ range X.toTable.A, if X.Holds x p q then f p q else 0 := by
  conv_rhs => rw [← sum_product', ← sum_filter]
  simp only [← sum_product' (s := range x.toTable.A)]; rw [← sum_product']
  refine sum_bij (fun z _ => (page x z.1 z.2.2, X.place x z.2.1)) (fun z u => ?_) (fun z u y v e => ?_) (fun z u => ?_) fun _ _ => rfl <;>
    simp only [mem_filter, mem_product, mem_range, Prod.mk.injEq] at *
  · exact ⟨⟨h.page_lt m u.1 u.2.2, h.place_lt m u.2.1⟩, _, u.1, _, u.2.1, _, u.2.2, rfl, rfl⟩
  · obtain ⟨a, b, d⟩ := h.at_inj m u.2.2 v.2.2 u.2.1 e.1 e.2; exact Prod.ext a (Prod.ext b d)
  · obtain ⟨j1, a, i, b, j2, d, e, f⟩ := u.2; exact ⟨(j1, i, j2), ⟨a, b, d⟩, Prod.ext e.symm f.symm⟩
omit m
/-- Tenants that are there share no page. -/
theorem alone : X.tenants.Pairwise fun x y => ¬((x.here σ ∧ X.Holds x p q) ∧ y.here σ ∧ X.Holds y p q) := by
  refine List.pairwise_iff_getElem.2 fun i j hi hj lt ⟨⟨a, _, a1, _, _, _, a2, a3, _⟩, b, _, b1, _, _, _, b2, b3, _⟩ => ?_
  obtain ⟨-, s, -, -, -, -, bit⟩ := h.each _ (List.getElem_mem hi); have s' := (h.each _ (List.getElem_mem hj)).2.1
  have side : X.tenants[i].toTenancy.side = X.tenants[j].toTenancy.side := by
    simp only [Tenant.V.here, Sides.at, bit _ (List.getElem_mem hj)] at a b
    split_ifs at a b <;> simp_all; omega
  have u := (page_lt' a1 a2).2; have v := (page_lt' b1 b2).1
  have : X.tenants[i].page + Table.chunks.V X.tenants[i].toTable ≤ X.tenants[j].page := by
    rw [h.pages i _ (List.getElem?_eq_getElem hi), h.pages j _ (List.getElem?_eq_getElem hj), ← side,
      ← List.take_append_drop i (X.tenants.take j), List.drop_eq_getElem_cons (by simp; omega), List.take_take, min_eq_left lt.le]
    simp
  omega
/-- An entry of the house, on rows under R x, is one of a tenant that is there. -/
def _root_.Readable.House.V.Taken (X : House.V) (σ : Sides) (R : Tenant.V → ℕ) (p q row : ℕ) : Prop :=
  ∃ x ∈ X.tenants, (x.here σ ∧ X.Holds x p q) ∧ row < R x
theorem sum_taken (R : Tenant.V → ℕ) (v : F) : (X.tenants.map fun x => if (x.here σ ∧ X.Holds x p q) ∧ row < R x then v else 0).sum =
    if X.Taken σ R p q row then v else 0 := by
  unfold Taken; convert sum_one (P := fun x => (x.here σ ∧ X.Holds x p q) ∧ row < R x) ((h.alone (σ := σ) (p := p) (q := q)).imp fun k u => k ⟨u.1.1, u.2.1⟩) v
theorem entry_lodged (k : X.Lodges σ θ) (m : x ∈ X.tenants) {card lane} (hc : card < c) (h1 : j1 < x.toTable.J1) (ha : a < x.toTable.A)
    (h2 : j2 < x.toTable.J2) (hr : row < x.rows) (hl : lane < 32) : x.toTable.slab.entry θ card j1 a j2 row lane =
      X.virtual σ (X.toTable.slab.entry θ · · · 0 · ·) x card j1 a j2 row lane := by
  have : Table.rows.V x.toTable * j2 + row < x.toTable.J2 * Table.rows.V x.toTable := digits_lt h2 hr
  rw [Slab.entry, show x.toTable.slab.id = x.id from rfl, k x m, lodged, clip, if_pos (by simp [Slab.shape, Table.V.slab]; omega)]
  simp [show x.toTable.slab.rows = x.rows from rfl, two_digits hr]
/-- What the tenants give of an entry of the house. -/
theorem gathered_at (k : X.Lodges σ θ) {card lane} (hc : card < c) (hp : p < X.toTable.J1) (hq : q < X.toTable.A) (hr : row < X.rows) (hl : lane < 32) :
    X.gathered σ θ [card, p, q, row, lane] = if X.Taken σ (·.rows) p q row then X.toTable.slab.entry θ card p q 0 row lane else 0 := by
  rw [gathered, clip, if_pos (by simp [Slab.shape, Table.V.slab, h.sizes.1, rows] at *; omega), ← h.sum_taken]
  refine congrArg _ (List.map_congr_left fun x m => ?_)
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [sum_congr rfl fun _ _ => sum_comm, sum_congr rfl fun j1 u => sum_congr rfl fun a v => sum_congr rfl (g := fun j2 =>
    (fun p' q' => if x.here σ ∧ p = p' ∧ q = q' ∧ row < x.rows then X.toTable.slab.entry θ card p q 0 row lane else 0) (page x j1 j2) (X.place x a)) fun j2 w =>
    if_ctx_congr .rfl (fun e => by
      rw [h.entry_lodged k m hc (mem_range.1 u) (mem_range.1 v) (mem_range.1 w) e.2.2.2 hl, virtual, if_pos e.1, ← e.2.1, ← e.2.2.1]) fun _ => rfl,
    h.sum_places m fun p' q' => if x.here σ ∧ p = p' ∧ q = q' ∧ row < x.rows then X.toTable.slab.entry θ card p q 0 row lane else 0, sum_eq_single_of_mem p (mem_range.2 hp) fun _ _ n => sum_eq_zero fun _ _ => by simp [n.symm],
    sum_eq_single_of_mem q (mem_range.2 hq) fun _ _ n => by simp [n.symm]]
  split_ifs <;> first | rfl | tauto
/-- **The house has nothing but its tenants.** -/
theorem gathers_iff (k : X.Lodges σ θ) (some : 0 < c) (clipped : clip (X.toTable.slab.shape c) (θ X.id) = θ X.id) : X.Gathers σ θ ↔
    ∀ card < c, ∀ p < X.toTable.J1, ∀ q < X.toTable.A, ∀ row < X.rows, ∀ lane < 32, ¬X.Taken σ (·.rows) p q row →
      X.toTable.slab.entry θ card p q 0 row lane = 0 := by
  refine ⟨fun e card hc p hp q hq row hr lane hl n => ?_, fun e => funext fun l => ?_⟩
  · simpa [Slab.entry, if_neg n] using! (congrFun e _).trans (h.gathered_at k hc hp hq hr hl)
  by_cases i : In l (X.toTable.slab.shape c); swap; · rw [← clipped, gathered, clip, clip, if_neg i, if_neg i]
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil _ h.some
  obtain ⟨p1, p2, p3, p4⟩ := h.pos m; have := h.page_lt m p1 p3; have := h.A_le m; have := (h.rows_le m).trans h.slots_le
  rcases i with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩
  simp only [Table.V.slab, h.sizes.1, one_mul, rows, Tenant.V.rows] at *
  rw [h.gathered_at k (by omega) (by omega) (by omega) (by unfold rows; omega) (by omega)]
  split; · simp [Slab.entry, Table.V.slab]
  simpa [Slab.entry] using e _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (by omega) ‹_›
end Built
end Readable.House.V
