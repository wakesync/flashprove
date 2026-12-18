-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixIdle.lean: the planes of an entry whose sum is 0 (idle_entry in functions/exact/sites.py). -/
import KL.MixSites
namespace KL.Bf16
open Spec Lin Finset
variable {b : ℕ → ℤ} {E : Entry} {S : ℚ}
namespace Entry
def lit (E : Entry) : List ℕ := (E.width - 1) :: match E.shape with | .store => [22, 23, 24, 61] | .floor => [22, 23, 24, 32, 38, 61] | .decay => [14, 37] | .gate => [15] | .square => [13, 38] | _ => []
def still (E : Entry) (k : ℕ) : ℤ := if k ∈ E.lit then 1 else 0
/-- The planes of an idle entry; a score is masked. -/
def idle (E : Entry) : List ℤ := (List.range E.width).map E.still
def idleSecond (E : Entry) : List ℤ := E.second.idle
theorem idle_at {k} (h : k < E.width) : E.idle.getD k 0 = E.still k := by simp [idle, h]
theorem Loose.atEdge (ok : E.ok) (h : E.Loose b S) (side : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1) (z : E.boundary b = S) : E.phi b S = 0 ∧ E.short.val b = 0 := by
  obtain ⟨k1, k2, p⟩ := h.placed ok side
  have w : E.d + 16 ≤ E.width := by simp only [width, Entry.k1, room]; omega
  have r := h.laid.2 (never E.zero (E.cell.side + Lin.number E.k2 7 + Lin.number E.d 9)) (by simp [Entry.rules]); have := h.laid.1.spell E.d 9; have := h.laid.1.spell E.k2 7 w
  have o : E.zero.val b = 1 := by simp [zero, State.among p.upper, p.zero, z]
  simp only [val_never, o, val_add, val_number] at r
  obtain ⟨s, d⟩ : E.cell.side.val b = 0 ∧ spell b E.d 9 = 0 := by omega
  exact ⟨by simp [phi, D, z, o, s, d], by rw [short, val_sub, s, val_weighed, sum_eq_zero fun k m => by rw [add_assoc, h.laid.1.zero d (by have := mem_range.1 m; omega) (by omega), mul_zero], sub_zero]⟩
theorem Loose.edged (ok : E.ok) (h : E.Loose b S) (side : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1) (z : E.boundary b = S) : E.Strict b S := have p := h.atEdge ok side z; ⟨h, by simp [p.1], by simp [p.2]⟩
theorem still_is (m : E ∈ entries ++ entries.map (·.second)) (n : E.shape ≠ .logistic) : E.Strict E.still 0 ∧ E.boundary E.still = 0 ∧ E.cell.side.val E.still = 0 ∧ E.cell.masked.val E.still = if E.shape = .decay then 1 else 0 := by
  obtain ⟨ok, r, d, z⟩ := (show ∀ E ∈ entries ++ entries.map (·.second), E.shape ≠ .logistic → E.ok ∧ (∀ r ∈ E.rules, r.val E.still = 0) ∧ E.D.val E.still = 0 ∧ E.boundary E.still = 0 ∧ E.cell.side.val E.still = 0 ∧
    E.cell.masked.val E.still = if E.shape = .decay then 1 else 0 by decide +kernel) E m n
  exact ⟨Loose.edged ok ⟨⟨fun _ _ => by unfold still; omega, r⟩, ⟨0, by simp [z.1]⟩, by simp [phi, z.1, d]; norm_num⟩ (.inl z.2.1) z.1, z⟩
theorem Strict.idle (m : E ∈ entries) (n : E.shape ≠ .logistic) (h : E.Strict b 0) (mask : E.shape = .decay → E.cell.masked.val b = 1) : Alike E.still b 0 E.width ∧ E.phi b 0 = 0 ∧ E.short.val b = 0 := by
  have s := still_is (List.mem_append_left _ m) n; have ok := (entries_ok _ m).1
  have a := (s.1.one ok ((show ∀ E ∈ entries, E.shape ≠ .fraction by decide) _ m) h.toLoose (by
    rw [s.2.2.2]; split_ifs with c; exacts [mask c, by revert c; unfold Entry.cell; cases E.shape <;> simp <;> rfl])).2 s.1 h
  have f (g) (k) : val b g = val E.still g := val_congr fun x y => a _ (Nat.zero_le _) (by have := E.shape.inside.2 g k x y; simp only [width, k1, room, d, cell]; omega)
  simp only [List.forall_mem_cons] at f
  exact ⟨a, h.atEdge ok (.inl (f.1.trans s.2.2.1)) (by rw [← s.2.1]; simp only [boundary, scale, f])⟩
/-- A loose store of 0 is strict. -/
theorem Loose.nought (s : E.shape = .store) (m : E ∈ entries) (h : E.Loose b 0) : E.Strict b 0 := by
  have ok := (entries_ok _ m).1; obtain ⟨x, y, -⟩ := (still_is (List.mem_append_left _ m) (by simp [s])).1.stores s ok h
  have is : E.cell = Store.reading := by rw [cell, s]; rfl
  have w : 62 < E.width := by have := of_decide_eq_true ok; simp only [width, k1, room, d, tops, is, Store.reading]; omega
  have v (k) (c : k ≠ 1 ∧ k < 44) : b k = if k ∈ [22, 23, 24] then 1 else 0 := (if z : k = 0 then z ▸ x else y k (by omega) c.2).trans (if_congr (by simp only [lit, s, List.mem_cons, List.not_mem_nil, or_false]; omega) rfl rfl)
  have sd : E.cell.side.val b = b 1 := by simp [is, Store.reading]
  have side := sd ▸ h.laid.1 1 (by omega)
  have hj : State b 30 7 0 := ⟨by omega, fun k _ => by rw [v _ (by omega)]; simp; omega⟩
  have hi : State b 37 7 0 := ⟨by omega, fun k _ => by rw [v _ (by omega)]; simp; omega⟩
  have bd : E.boundary b = b 1 / 2 ^ 134 := by simp [boundary, scale, is, Store.reading, hj.pick, hi.pick, Store.whole, Store.spell, Store.ended, Store.sign, Spec.spell, sum_range_succ, v]; ring
  refine h.edged ok side (bd.trans (side.elim (by simp +contextual [← sd]) fun c => absurd ?_ (lt_irrefl (1 / 2 ^ 134 : ℚ))))
  obtain ⟨k1, k2, p⟩ := h.placed ok side
  have hh := (of_decide_eq_true ok).2.2.2.2.1 s; have rooms := h.laid.rooms
  have o : E.cell.outer.val b = 0 := by simp [is, Store.reading, v]
  simp only [Entry.rooms, s, List.forall_mem_cons, val_never, val_plane] at rooms
  have rows : ∀ k, ∀ x ∈ ((List.range 7).map (fun i => among 30 7 (· = i)) ++ [plane 36 - E.cell.outer])[k]?, x.val b = if k = 0 then 1 else 0 := fun k x m => by
    have : k < 8 := by simpa using (List.getElem?_eq_some_iff.1 m).1
    interval_cases k <;> cases m <;> simp [State.among hj, o, v]
  have a : (state 30 7 + ((E.high / 8 : ℕ) + 1 : ℤ) * E.cell.outer).val b = (0 : ℕ) := by simp [State.state hj, o]
  have u1 := under_val p.upper a rows (.inl (by simp)) rooms.1
  have u2 := under_val p.upper a rows (.inl (by simp)) rooms.2.1
  have u3 := under_val p.lower (State.state hi) (fun k x m => by
    obtain ⟨m, rfl⟩ := List.getElem?_eq_some_iff.1 m; simp [State.among hi, eq_comm]) (by simp) rooms.2.2.1
  have u4 := rooms.2.2.2.1
  simp only [val_plane, Lin.val_zero] at u1 u2 u3
  have := p.inside 0 (by rw [u2, u3] at u4; split_ifs at u1 u4 <;> omega)
  rw [bd, ← sd, c, is, show Store.reading.unit = 134 from rfl] at this; norm_num at this
theorem Loose.noughtFloor (s : E.shape = .floor) (ok : E.ok) (h : E.Loose b 0) : E.Strict b 0 := by
  obtain ⟨j, i, -, -, -, -, -, bd, p⟩ := h.floorCut s ok
  have side := h.laid.cell.1 1 (by rw [cell, s]; decide)
  simp only [Cut, zero_div, Int.floor_zero] at p
  obtain ⟨-, ⟨c, -⟩, n, -⟩ := p.resolve_left (by omega)
  rw [← c] at bd
  refine h.edged ok (by simpa [cell, s, Shape.reading, Floor.reading, Store.reading] using side) (side.elim (fun k => by simp [bd, k]) fun k => absurd n ?_)
  rw [bd, k, zero_sub, abs_neg, abs_of_pos (by positivity)]; simp
theorem Loose.idleSecond (m : E ∈ entries) (h : E.second.Loose b 0) (z : spell b 0 2 = 0) : Alike E.second.still b 0 E.second.width := by
  have ok := (entries_ok _ m).2; have s := still_is (List.mem_append_right _ (List.mem_map_of_mem m)) nofun; have c : Bits b 3 := h.laid.cell.1
  have sd (b) : E.second.cell.side.val b = b 2 ∧ E.second.boundary b = b 2 := by simp [boundary, cell, second, Shape.reading]
  obtain ⟨k1, k2, p⟩ := h.placed ok ((sd b).1 ▸ c 2 (by omega))
  have y : b 2 = 0 := (c 2 (by omega)).resolve_right fun y => by have := p.inside 0 (by simp [second]; omega); rw [(sd b).2, y] at this; simp [second, cell, Shape.reading] at this
  refine s.1.same ok (h.edged ok (.inl ((sd b).1.trans y)) (by simp [sd, y])) (fun k _ (l : k < 3) => .trans ?_ (if_neg (by simp [lit, second, width, Entry.k1, room]; omega)).symm) (.inl s.2.2.1)
  interval_cases k; exacts [c.zero (k := 0) z (by omega) (by omega), c.zero (k := 1) z (by omega) (by omega), y]
end Entry
variable {c : Site} {x : Dy} {L : World} {e : Env} (h : (c.rules x).At L e) (m : c.entry ∈ entries) (w : c.first + c.entry.width ≤ c.width) (z : x.val L e = 0)
include h m w z
/-- **A store of 0 is idle.** -/
theorem Site.idle_store (s : c.entry.shape = .store ∨ c.entry.shape = .floor) (k) (l : k < c.entry.width) : c.bits L e k = c.entry.idle.getD k 0 := have p := z ▸ (Site.loose (entries_ok _ m).1 w h).1
  (((s.elim (p.nought · m) (p.noughtFloor · (entries_ok _ m).1)).idle m (by rcases s with s | s <;> simp [s]) (by rcases s with s | s <;> simp [s])).1 k k.zero_le (by omega)).trans (Entry.idle_at l).symm
/-- **So is any strict entry, with its second.** -/
theorem Site.idle (n : c.entry.shape ≠ .logistic) (mask : c.entry.shape = .decay → (c.part "masked").val L e = 1) {f u} (w' : f + c.entry.second.width ≤ u) (t : (c.strict f u).At L e) :
    (∀ k < c.entry.width, c.bits L e k = c.entry.idle.getD k 0) ∧ ∀ k < c.entry.second.width, (c.second f u).bits L e k = c.entry.idleSecond.getD k 0 := by
  have l := Site.loose (entries_ok _ m).1 w h
  have p := (z ▸ Site.strict_at m w w' h t).idle m n fun s => by exact_mod_cast (l.2.2.2 s).2.symm.trans (mask s)
  have y := (Site.loose (s := c.second f u) (entries_ok _ m).2 w' (t.of_all (.head _))).1; have q := (t.of_all (.tail _ (.head _))).exact.zero _ (.head _)
  simp only [Dy.val_add, l.2.1, z, p.2, Dy.val_two, Dy.val_whole, Ex.val_sub, val_form, val_number, Int.cast_eq_zero, show (0 - 1 / 2 + 2 ^ (-1 : ℤ) : ℚ) = 0 by norm_num] at y q
  exact ⟨fun k l => (p.1 k k.zero_le (by omega)).trans (Entry.idle_at l).symm, fun k l => (y.idleSecond m (by omega) k k.zero_le (by omega)).trans (Entry.idle_at l).symm⟩
end KL.Bf16
