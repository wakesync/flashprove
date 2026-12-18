-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the Gram matrices of a house and its tenants say. -/
import Mixed.Geometry
import Mixed.Twins.Housed
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open Direct Finset KL
local notation "F" => Direct.F
variable [Setting] [Unclassed] {X : House.V} {σ : Sides} {x : Tenant.V} {L : Layout} {D : Wide F} {t : Placed.V}
local notation "c" => cardCount
/-- Columns on (card, j1, a, j2, row, lane) as a matrix, in which t begins at 0. -/
def Direct.wideOf (L : Layout) (t : Slab) (v : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → F) : Wide F := fun card row lane side n =>
  v (L.half * side + card) (n / (t.blocks * 512) / t.J2) (n % (t.blocks * 512)) (n / (t.blocks * 512) % t.J2) row lane
theorem Direct.part_wideOf {t : Slab} (first : t.first = 0) {v card j1 a j2} (h2 : j2 < t.J2) (ha : a < t.A) (row lane) :
    L.part (wideOf L t v) t card j1 a j2 row lane = v card j1 a j2 row lane := by
  have := two_digits (a := j1 * t.J2 + j2) (ha.trans_le t.le_blocks); have u := two_digits (a := j1) h2
  rw [mul_comm] at this u
  simp only [Layout.part, wideOf, Slab.number, first, zero_add, mul_assoc, this, u, Nat.div_add_mod]
theorem Direct.gram_parts (t : Slab) (i j) : L.gram D t i j = ∑ card ∈ range L.cards, ∑ j1 ∈ range t.J1, ∑ a ∈ range t.A, ∑ j2 ∈ range t.J2, ∑ lane ∈ range 32,
    L.part D t card j1 a j2 i lane * L.part D t card j1 a j2 j lane := by
  rw [Layout.sum_cards, sum_comm]
  refine sum_congr rfl fun card m => ?_
  simp only [Layout.part_at (mem_range.1 m), Layout.adds, Layout.places, Pi.mul_apply]
  rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm, sum_comm (s := range t.A)]; exact sum_congr rfl fun _ _ => sum_comm
theorem Direct.keeps_columns {t : Slab} {rules} {slots width zeros : ℕ} (bits : L.Columns D t fun x => ∀ row < t.rows, Bit (x row))
    (fit : slots * width ≤ t.rows) (z : zeros ≤ width) (h : Definite rules (width - zeros) (32 * L.cards * t.A * (t.J1 * t.J2) * slots))
    (few : 32 * L.cards * t.A * (t.J1 * t.J2) * (slots + 1) < 2 ^ 47) :
    OnGram rules slots width zeros t.rows ((32 * L.cards * t.A * (t.J1 * t.J2) : ℕ) : F) (L.gram D t) ↔ L.Columns D t (Obeys rules slots width zeros t.rows) := by
  rw [← card_spots] at h few ⊢; rw [columns_iff, funext₂ gram_eq]; exact keeps_iff' (columns_iff.1 bits) fit z h le_rfl few
/-- Entry constraints on columns of bits. -/
theorem Direct.obeys_iff (L : Layout) (cards : L.cards = c) {t : Table.V} {R} {v : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → F} {G : ℕ → ℕ → F} (fit : t.slots * t.width ≤ R) (z : t.zeros ≤ t.width)
    (bits : ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, ∀ lane < 32, ∀ row < R, Bit (v card j1 a j2 row lane))
    (definite : Definite t.rules (t.width - t.zeros) (32 * c * t.A * (t.J1 * t.J2) * t.slots)) (few : 32 * c * t.A * (t.J1 * t.J2) * (t.slots + 1) < 2 ^ 47)
    (is : ∀ i j, G i j = ∑ card ∈ range c, ∑ j1 ∈ range t.J1, ∑ a ∈ range t.A, ∑ j2 ∈ range t.J2, ∑ lane ∈ range 32, v card j1 a j2 i lane * v card j1 a j2 j lane) :
    OnGram t.rules t.slots t.width t.zeros R ((32 * c * t.A * (t.J1 * t.J2) : ℕ) : F) G ↔ ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, ∀ lane < 32,
      Obeys t.rules t.slots t.width t.zeros R (v card j1 a j2 · lane) := by
  let s : Slab := ⟨0, t.J1, t.A, t.J2, R, 0⟩
  have e {card j1 a j2} := part_wideOf (L := L) (t := s) rfl (v := v) (card := card) (j1 := j1) (a := a) (j2 := j2)
  obtain rfl : G = L.gram (wideOf L s v) s := funext₂ fun i j => by
    rw [is, gram_parts, cards]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ a => sum_congr rfl fun _ b => by simp only [e (mem_range.1 b) (mem_range.1 a)]
  rw [← cards] at *
  refine (keeps_columns (t := s) (fun _ a _ b _ d _ f _ g => by simpa only [e b d] using bits _ f _ a _ d _ b _ g) fit z definite few).trans
    ⟨fun h _ f _ a _ d _ b _ g => by simpa only [e b d] using h _ a _ b _ d _ f _ g, fun h _ a _ b _ d _ f _ g => by simpa only [e b d] using h _ f _ a _ d _ b _ g⟩
namespace House.V
/-- A tenant as its entry constraints see it. -/
def grown (X : House.V) (x : Tenant.V) : Table.V := if X.toTable.hashed then { x.toTable with align := X.rows } else x.toTable
def reach (X : House.V) (x : Tenant.V) : ℕ := Table.rows.V (X.grown x)
/-- What the coin of a house weighs for a tenant. -/
def less (X : House.V) (σ : Sides) (L : Layout) (D : Wide F) (t : Slab) (x : Tenant.V) : F := -∑ i ∈ range (X.reach x), X.gram σ L D t x i i +
  Tenant.entries.V x c * ((x.toTable.slots * x.toTenancy.idle.sum : ℤ) : F) * σ.val x.toTenancy.bit x.toTenancy.other
def trace (X : House.V) (σ : Sides) (L : Layout) (D : Wide F) (t : Slab) : F :=
  ∑ i ∈ range X.rows, L.gram D t i i + (X.tenants.map (X.less σ L D t)).sum
theorem grown_eq : ∃ n, X.grown x = { x.toTable with align := n } := by unfold grown; split; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
namespace Built
variable (h : X.Built)
include h
section
variable (m : x ∈ X.tenants)
include m
theorem used : 0 < x.toTable.slots * x.toTable.width ∧ x.toTable.slots * x.toTable.width ≤ x.rows := by
  have plain := (h.each x m).1
  refine ⟨Nat.pos_of_ne_zero fun z => ?_, slots_fit plain⟩
  have := (h.pos m).2.2.2; have := plain.align; simp [Tenant.V.rows, Table.rows.V, z, roundUp, ceilDiv] at *; omega
theorem reach_le : x.rows ≤ X.reach x ∧ X.reach x ≤ X.rows := by
  have le := (h.rows_le m).trans h.slots_le; obtain ⟨a, b⟩ := h.used m
  unfold reach grown; split; swap; · exact ⟨le_rfl, le⟩
  have : Table.rows.V { x.toTable with align := X.rows } = X.rows := by
    show ceilDiv _ X.rows * X.rows = _
    rw [ceilDiv, Nat.div_eq_of_lt_le (k := 1) (by dsimp only; omega) (by dsimp only; omega), one_mul]
  rw [this]; exact ⟨le, le_rfl⟩
theorem idle_bit (row) : Bit (x.toTenancy.at x.toTable row) := by
  unfold Tenancy.at; split; swap; · exact .inl rfl
  rw [List.getD_eq_getElem?_getD]
  cases e : x.toTenancy.idle[row % x.toTable.width]? with
  | none => exact .inl (by simp)
  | some i => rcases (h.each x m).2.2.2.2.2.1 i (List.mem_of_getElem? e) with rfl | rfl; exacts [.inl (by simp), .inr (by simp)]
theorem idle_sum {R} (le : x.toTable.slots * x.toTable.width ≤ R) : ∑ i ∈ range R, x.toTenancy.at x.toTable i * x.toTenancy.at x.toTable i =
    ((x.toTable.slots * x.toTenancy.idle.sum : ℤ) : F) := by
  simp only [(h.idle_bit m _).sq]
  rw [← sum_subset (f := x.toTenancy.at x.toTable) (range_mono le) fun i _ n => if_neg (mt mem_range.2 n), sum_pieces, sum_congr rfl fun s a => sum_congr rfl (g := fun i =>
    ((x.toTenancy.idle.getD i 0 : ℤ) : F)) fun i b => by
      rw [Tenancy.at, if_pos (digits_lt (mem_range.1 a) (mem_range.1 b)), (two_digits (mem_range.1 b)).2], ← (h.each x m).2.2.2.2.1]
  simp only [sum_const, card_range, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← Int.cast_sum]
  rw [sum_range, ← List.sum_ofFn]; congr 3; exact List.ext_getElem (by simp) (by simp)
theorem few (wide : 32 * c * X.toTable.A * (X.toTable.J1 * X.toTable.J2) * (X.toTable.slots + 1) < 2 ^ 47) :
    32 * c * x.toTable.A * (x.toTable.J1 * x.toTable.J2) * (x.toTable.slots + 1) < 2 ^ 47 := by
  refine lt_of_le_of_lt ?_ wide
  have a := (Nat.le_add_left ..).trans (h.pages_le m); obtain ⟨u, v⟩ := h.used m
  have b := ((Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left u)).trans v).trans (h.rows_le m)
  rw [h.sizes.1, mul_one]; gcongr; exacts [h.A_le m, a]
theorem less_eq : X.less σ L D t.slab x = -∑ card ∈ range c, ∑ p ∈ range X.toTable.J1, ∑ q ∈ range X.toTable.A, ∑ lane ∈ range 32, ∑ i ∈ range X.rows,
    if (x.here σ ∧ X.Holds x p q) ∧ i < X.reach x then L.part D t.slab card p q 0 i lane * L.part D t.slab card p q 0 i lane else 0 := by
  have two := (h.each x m).2.1
  have other : σ.val x.toTenancy.bit x.toTenancy.other = if x.here σ then 0 else 1 := by
    obtain e | e : x.toTenancy.side = 0 ∨ x.toTenancy.side = 1 := by omega
    all_goals simp [Sides.val, Sides.at, Tenant.V.here, Tenancy.other, e]; split <;> simp_all
  rw [less, other]; unfold gram virtual
  by_cases here : x.here σ
  · simp only [here, if_true, mul_zero, add_zero, true_and, neg_inj]
    rw [sum_comm]; refine sum_congr rfl fun card _ => ?_
    simp only [sum_comm (s := range (X.reach x))]
    rw [h.sum_places m fun p q => ∑ lane ∈ range 32, ∑ i ∈ range (X.reach x), L.part D t.slab card p q 0 i lane * L.part D t.slab card p q 0 i lane]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    split <;> rename_i k <;> simp only [k, true_and, false_and, if_false, sum_const_zero]
    refine sum_congr rfl fun _ _ => ?_
    rw [← sum_filter, show (range X.rows).filter (· < X.reach x) = range (X.reach x) by ext; have := (h.reach_le m).2; simp; omega]
  · simp only [here, Bool.false_eq_true, if_false, false_and, sum_const_zero, neg_zero, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      h.idle_sum m ((h.used m).2.trans (h.reach_le m).1), Tenant.entries.V, Table.places.V]
    push_cast; ring
end
variable (is : t.toTable = X.toTable) (cards : L.cards = c)
include is cards
theorem trace_eq : X.trace σ L D t.slab = ∑ z ∈ range c ×ˢ range X.toTable.J1 ×ˢ range X.toTable.A ×ˢ range 32 ×ˢ range X.rows,
    let v := if X.Taken σ X.reach z.2.1 z.2.2.1 z.2.2.2.2 then 0 else L.part D t.slab z.1 z.2.1 z.2.2.1 0 z.2.2.2.2 z.2.2.2.1; v * v := by
  rw [trace, List.map_congr_left fun x m => h.less_eq m]
  simp only [gram_parts, cards, Placed.V.slab, Table.V.slab, is, h.sizes.1, sum_range_one, sum_comm (s := range X.rows), sum_product,
    ← sum_neg_distrib, ← sum_list, ← sum_add_distrib]
  iterate 5 refine sum_congr rfl fun _ _ => ?_
  simp only [neg_ite, neg_zero]; rw [h.sum_taken]; split <;> simp
/-- **The trace** is 0 if the house has no ones but its tenants'. -/
theorem trace_iff (bits : ∀ card < c, ∀ p < X.toTable.J1, ∀ q < X.toTable.A, ∀ lane < 32, ∀ row < X.rows, Bit (L.part D t.slab card p q 0 row lane))
    (few : c * (X.toTable.J1 * (X.toTable.A * (32 * X.rows))) < 2 ^ 127) : X.trace σ L D t.slab = 0 ↔ ∀ card < c, ∀ p < X.toTable.J1, ∀ q < X.toTable.A,
      ∀ row < X.rows, ∀ lane < 32, ¬X.Taken σ X.reach p q row → L.part D t.slab card p q 0 row lane = 0 := by
  rw [h.trace_eq is cards]
  refine ⟨fun e card a p b q d row f lane g n => ?_, fun e => sum_eq_zero fun z m => ?_⟩
  · simpa [n] using bits_zero (by simpa using few) (fun z m => by
      simp only [mem_product, mem_range] at m; split; exacts [.inl rfl, bits _ m.1 _ m.2.1 _ m.2.2.1 _ m.2.2.2.1 _ m.2.2.2.2]) e (card, p, q, lane, row) (by simp [*])
  · simp only [mem_product, mem_range] at m; dsimp only; split; · simp
    rw [e _ m.1 _ m.2.1 _ m.2.2.1 _ m.2.2.2.2 _ m.2.2.2.1 ‹_›, mul_zero]
end Built
end House.V
end Readable
