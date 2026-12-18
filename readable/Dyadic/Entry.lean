-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- More on the planes of one entry (KL.Bf16.Entry). -/
import KL.Bf16Fill
namespace KL.Bf16.Entry
open Spec
variable {E : Entry} {b b' : ℕ → ℤ} {S : ℚ} (m : E ∈ entries ++ entries.map (·.second))
def forms (E : Entry) : List Lin := let c := E.cell
  [c.E1, c.E2, c.edge, c.line, c.size, c.highest, c.masked, c.F2, c.rate, E.D, E.B1, E.B2, E.short, E.zero]
theorem listed : ∀ E ∈ entries ++ entries.map (·.second), E.ok ∧ (∀ f ∈ E.forms, ∀ q ∈ f.ks, q.1 < E.width) ∧
    E.cell.lineUnit ≤ E.point ∧ E.cell.point ≤ E.point ∧ E.point - E.first ≤ 16 * 79 := by decide +kernel
include m
theorem boundary_grid : Grid E.point (E.boundary b) := by
  obtain ⟨-, -, u, v, -⟩ := listed E m
  exact (Grid.mono ⟨_, rfl⟩ u).add ((((Grid.mul ⟨_, rfl⟩ (.int _)).mul (.int _)).mul (q := 0) ⟨2 ^ E.cell.edgeUnit, by
      simp⟩).mono v)
variable (a : Alike b b' 0 E.width)
include a
theorem forms_congr : ∀ f ∈ E.forms, f.val b' = f.val b := fun f k => a.val f ((listed E m).2.1 f k)
theorem values_congr : E.boundary b' = E.boundary b ∧ E.phi b' = E.phi b ∧ E.value b' = E.value b ∧ E.squared b' = E.squared
    b := by
  have := forms_congr m a
  simp only [forms, List.forall_mem_cons] at this; simp only [funext_iff, phi, boundary, value, squared, scale, this, and_self,
      implies_true]
theorem Laid.congr (h : E.Laid b) : E.Laid b' := ⟨fun k u => a k k.zero_le (by omega) ▸ h.1 k u, fun r u => by
  have := (of_decide_eq_true ((of_decide_eq_true (listed E m).1).2.2.2.1 r u)).1
  rw [← h.2 r u]; exact congrArg List.sum (List.map_congr_left fun q v => by rw [a.val _ (this q v).1, a.val _ (this q v).2])⟩
theorem Loose.congr (h : E.Loose b S) : E.Loose b' S := have v := values_congr m a; ⟨h.laid.congr m a, v.1 ▸ h.grid, v.2.1 ▸
    h.near⟩
theorem Strict.congr (h : E.Strict b S) : E.Strict b' S :=
  ⟨h.toLoose.congr m a, (values_congr m a).2.1 ▸ h.phi, forms_congr m a E.short (by simp [forms]) ▸ h.short⟩
end KL.Bf16.Entry
namespace KL.Bf16
open Spec Lin
variable {E : Entry} {b : ℕ → ℤ} {S : ℚ} {s : Site} {L : World} {e : Env} {X : Dy}
abbrev allEntries : List Entry := entries ++ entries.map (·.second)
theorem all_fine : ∀ E ∈ allEntries, E.fine ∧ (∀ f ∈ E.forms, ∀ q ∈ f.ks, q.1 < E.width) ∧ (∀ f ∈ E.hashed, f.c = 0 ∧ ∀ q ∈
    f.ks, q.1 < E.width) ∧ 0 < E.width := by decide +kernel
theorem Entry.fine_ok (h : E.fine) : E.ok := (of_decide_eq_true h).1
theorem rules_small (m : E ∈ allEntries) : ∀ r ∈ E.rules, r.small E.width := (of_decide_eq_true (E.fine_ok (all_fine E
    m).1)).2.2.2.1
theorem Entry.distance_grid (ok : E.fine) (g : Grid E.point S) (b) : Grid E.point (S - E.boundary b) := by
  obtain ⟨-, -, o1, o2, -⟩ := of_decide_eq_true ok
  exact g.sub (.add (.mono ⟨_, rfl⟩ o2) (.mono ⟨E.cell.E1.val b * E.cell.E2.val b * E.cell.edge.val b * 2 ^ E.cell.edgeUnit, by
    rw [scale]; push_cast; ring⟩ o1))
theorem Entry.phi_grid (ok : E.fine) (g : Grid E.point S) (b) : Grid E.second.point (E.phi b S) :=
  have p := ((Grid.int (E.B1.val b)).mul (.two E.first)).mono (zero_add _).le; have q := p.mul (.int (E.B2.val b))
  .sub (Grid.mul (E.distance_grid ok g b) (by rwa [mul_comm (2 ^ _ : ℚ)])) (.mono (.int _))
theorem Entry.part_grid (ok : E.fine) (g : Grid E.point S) (b role) : Grid (E.part b S role).1 (E.part b S role).2 := by
  have sc : Grid E.cell.point (E.scale b) := Grid.mul ⟨_, rfl⟩ (.int _)
  have p := ((Grid.int (E.B1.val b)).mul (.two E.first)).mono (zero_add _).le
  have := (of_decide_eq_true ok).2.2.2.2
  simp only [Entry.part]; cases f : List.lookup role _; · exact .int _
  obtain ⟨l, _, q, -⟩ := List.lookup_eq_some_iff.1 f
  have := (congrArg (_ ∈ ·) q).mpr (List.mem_append_right l (.head _))
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [p, p.mul (.int _), E.distance_grid ok g b, Grid.sub (p := E.point + E.shift) (E.phi_grid ok g b) (.mono (p := 1) ⟨1, by
      norm_num⟩), ⟨_, rfl⟩, sc, by
    have v : Grid E.cell.point (E.value b) := sc.mul ((Grid.int _).mul (.int _))
    have v' : Grid 42 (E.squared b) := ⟨_ * (_ * _), by push_cast; rfl⟩
    split_ifs with c; · rwa [cell, c]
    simp only [value, scale, cell] at v ⊢
    generalize E.shape = s at *; cases s <;> try first | exact absurd rfl c | exact v
    all_goals exact ⟨Store.reading.E1.val b * Store.reading.E2.val b * ((Store.spell 2 11).val b + 510 * (Store.ended 5).val b +
      (Store.spell 13 4).val b), by simp [Shape.reading, Floor.reading, Store.reading, Store.whole]; ring⟩, (Grid.int _).mul
          (.int _)]
theorem Entry.part_point (b S b' S' role) : (E.part b S role).1 = (E.part b' S' role).1 := by
  simp only [Entry.part, List.lookup]; repeat' split
  all_goals rfl
theorem Entry.part_congr (m : E ∈ allEntries) {b'} (a : Alike b b' 0 E.width) (role) : E.part b' S role = E.part b S role := by
  have v := values_congr m a; have := forms_congr m a
  simp only [forms, List.forall_mem_cons] at this
  simp only [Entry.part, scale, v, this, List.lookup, apply_ite (Lin.val _)]; repeat' split
  all_goals simp only [Option.getD, this, Lin.val_zero]
/-- The definitions of a site's parts give their values. -/
theorem Site.parts_iff : (∀ r ∈ s.roles, (s.part r (s.entry.part 0 0 r).1).val L e = (s.entry.part (s.bits L e) (X.val L e)
    r).2) ↔
    ∀ z ∈ (s.rules X).exact.zero, z.val L e = 0 := by
  simp only [rules, roles, parts, scaled, psi, value, Entry.part, Entry.phi, Entry.boundary, Entry.value, Entry.squared,
      Entry.scale, Entry.cell]
  cases s.entry.shape <;> simp [List.lookup, is, sub_eq_zero, Shape.reading] <;> intro _ _ _ <;> constructor <;> intro h <;>
      casesm* _ ∧ _ <;>
    simp [*, div_eq_mul_inv, mul_comm (2 ^ s.entry.first : ℚ), show Store.reading.line = 0 from rfl, show
        Store.reading.edgeUnit = 0 from rfl,
    show Store.reading.rate = 1 from rfl, show Decay.reading.edge = 0 from rfl, show Decay.reading.rate = 1 from rfl,
    show Square.reading.line = 0 from rfl, show Square.reading.edgeUnit = 0 from rfl, show Square.reading.E1 = 1 from rfl,
    show Square.reading.point = 20 from rfl, mul_comm (2 ^ 20 : ℚ)⁻¹, show Logistic.reading.edge = 0 from rfl, show
        Count.reading.edge = 0 from rfl,
    show Floor.reading.line = 0 from rfl, show Floor.reading.edgeUnit = 0 from rfl, show Floor.reading.rate = 1 from rfl]
theorem planes_bits {w first n} (h : Bits b w) (le : first + n ≤ w := by omega) : ∀ f ∈ planes first n, f.val b = 0 ∨ f.val b =
    1 :=
  List.forall_mem_map.2 fun i m => by simpa using h (first + i) (by have := List.mem_range.1 m; omega)
theorem spelled_bits {first n j} (h : State b first n j) : ∀ f ∈ spelled first n, f.val b = 0 ∨ f.val b = 1 :=
  List.forall_mem_map.2 fun i _ => by rw [State.among h]; split <;> simp
/-- The hashed forms are bits. -/
theorem Entry.Laid.hashed (h : E.Laid b) : ∀ f ∈ E.hashed, f.val b = 0 ∨ f.val b = 1 := by
  have w : E.d + 16 ≤ E.width := by simp only [width, k1, room]; omega
  obtain ⟨_, a⟩ := hot_state h.1 le_rfl h.formed.2.2.2.1
  obtain ⟨_, c⟩ := hot_state h.1 (by simp only [k2]; omega) h.formed.2.2.2.2
  simp only [Entry.hashed, List.forall_mem_append]
  refine ⟨⟨⟨⟨?_, planes_bits h.1⟩, spelled_bits c⟩, spelled_bits a⟩, by split; exacts [planes_bits h.1, nofun]⟩
  obtain ⟨x, r⟩ := h.cell
  obtain ⟨s, _, _, _, _⟩ := E
  clear * - x r
  have store {j i} (x : Bits b 44) (hj : State b 30 7 j) (hi : State b 37 7 i) (d : Bits (Store.digit (Store.bare b)) 12) :
      ∀ f ∈ Store.reading.hashed, f.val b = 0 ∨ f.val b = 1 := by
    simp only [Store.reading, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, Store.sign,
        val_plane]
    refine ⟨⟨⟨x 1 (by omega), fun k hk => ?_⟩, x 0 (by omega), spelled_bits hi⟩, spelled_bits hj⟩
    have := d k hk; have s := x 0 (by omega)
    simp only [Store.digit, Store.bare, Store.kept, Store.half, Store.rest, Store.signed, Store.sign, val_add, apply_ite
        (Lin.val _), val_sub,
      val_plane, Lin.val_zero] at this ⊢
    clear * - this s; omega
  cases s
  · nofun
  · exact planes_bits (first := 2) (n := 1) x le_rfl
  · obtain ⟨j, i, hj, hi, -⟩ := Store.plain x r; exact store x hj hi (Store.digits x r).1
  · exact planes_bits x le_rfl
  · obtain ⟨j, i, p⟩ := Gate.facts x r
    simp only [Entry.cell, Shape.reading, Gate.reading, List.forall_mem_append]
    refine ⟨⟨?_, spelled_bits p.lower⟩, spelled_bits p.upper⟩
    have a := p.apart x
    have side : b 0 + b 1 = 0 ∨ b 0 + b 1 = 1 := by
      have c := p.coarse.1; have f := p.fine; have := x 0 (Nat.le_of_ble_eq_true rfl); have := x 1 (Nat.le_of_ble_eq_true
          rfl); clear a
      by_cases c' : Gate.beside (Gate.piece j) <;> simp only [c', and_true, Bool.false_eq_true, and_false, or_false,
          false_or] at c f <;> omega
    replace x : ∀ k < 28, b k = 0 ∨ b k = 1 := fun k m => x k (show k < 98 by omega)
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and] at x
    simp [planes, List.range_succ]
    refine ⟨side, ?_⟩
    split_ifs at a <;> simp [a, x]
  · obtain ⟨i, p⟩ := Square.facts x r
    exact List.forall_mem_append.2 ⟨planes_bits x (Nat.le_of_ble_eq_true rfl), List.forall_mem_cons.2 ⟨by
        simpa using x 14 (Nat.le_of_ble_eq_true rfl), spelled_bits p.lower⟩⟩
  · obtain ⟨j, p, -⟩ := Logistic.facts x r
    exact List.forall_mem_append.2 ⟨planes_bits x (Nat.le_of_ble_eq_true rfl), spelled_bits p⟩
  · exact planes_bits (first := 0) (n := 1) x le_rfl
  · exact planes_bits x le_rfl
  · obtain ⟨j, i, hj, hi, -, r⟩ := Floor.facts x r
    exact store x hj hi fun k m => Floor.digit m ▸ (Store.digits (Floor.low_bits x) r).1 k m
end KL.Bf16
