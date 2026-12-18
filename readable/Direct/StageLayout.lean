-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables side by side: places, numbers and the switch to a decoded matrix. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Direct.Slab
import KL.RulesKit
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL
variable {F : Type} [Field F]
theorem le_ceilDiv_mul {a b : ℕ} (h : 0 < b) : a ≤ ceilDiv a b * b := by
  have := Nat.div_add_mod (a + b - 1) b; have := Nat.mod_lt (a + b - 1) h
  rw [ceilDiv, mul_comm]; omega
theorem two_digits {n a b : ℕ} (h : b < n) : (n * a + b) / n = a ∧ (n * a + b) % n = b :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
theorem digits_lt {n m a b : ℕ} (ha : a < m) (hb : b < n) : n * a + b < m * n := by nlinarith
namespace Slab
variable {t : Slab} {j1 j2 a j1' j2' a' : ℕ}
theorem le_blocks : t.A ≤ t.blocks * 512 := le_ceilDiv_mul (by norm_num)
/-- Numbers up to whole blocks lie in the table's span. -/
theorem number_lt (h1 : j1 < t.J1) (h2 : j2 < t.J2) (h : a < t.blocks * 512) : t.first ≤ t.number j1 j2 a ∧ t.number j1 j2 a < t.first + t.span := by
  have := digits_lt (digits_lt h1 h2) h
  simp only [number, span, mul_assoc, mul_comm (t.blocks * 512), mul_comm t.J2 j1] at *; omega
theorem number_inj (h2 : j2 < t.J2) (h : a < t.blocks * 512) (h2' : j2' < t.J2) (h' : a' < t.blocks * 512)
    (e : t.number j1 j2 a = t.number j1' j2' a') : j1 = j1' ∧ j2 = j2' ∧ a = a' := by
  have e : t.blocks * 512 * (t.J2 * j1 + j2) + a = t.blocks * 512 * (t.J2 * j1' + j2') + a' := by
    simp only [number, mul_assoc, mul_comm _ (t.blocks * 512), mul_comm _ t.J2] at *; omega
  have u := two_digits (a := t.J2 * j1 + j2) h; have u' := two_digits (a := t.J2 * j1' + j2') h'
  rw [e] at u
  have v := two_digits (a := j1) h2; have v' := two_digits (a := j1') h2'
  rw [u.1.symm.trans u'.1] at v
  exact ⟨v.1.symm.trans v'.1, v.2.symm.trans v'.2, u.2.symm.trans u'.2⟩
end Slab
namespace Layout
variable {L : Layout} {s t : Slab} {j1 j2 a j1' j2' a' card row lane side x : ℕ} {θ : Tabs F} {X : Wide F}
theorem half_pos : 0 < L.half := Nat.two_pow_pos _
theorem side_lt (h : card < L.cards) : card / L.half < L.sides ∧ card % L.half < L.half :=
  ⟨Nat.div_lt_of_lt_mul (mul_comm L.sides _ ▸ h), Nat.mod_lt _ half_pos⟩
theorem card_lt (h : side < L.sides) (h' : card < L.half) : L.half * side + card < L.cards := digits_lt h h'
theorem part_at (h : card < L.half) : L.part X t (L.half * side + card) j1 a j2 row lane = X card row lane side (t.number j1 j2 a) := by
  rw [part, (two_digits h).1, (two_digits h).2]
/-- A sum over all cards, by side. -/
theorem sum_cards (f : ℕ → F) : ∑ card ∈ range L.cards, f card = ∑ side ∈ range L.sides, ∑ card ∈ range L.half, f (L.half * side + card) := by
  rw [cards]; induction L.sides with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ, mul_comm]
namespace Ok
variable (ok : L.Ok)
include ok
theorem either (hs : s ∈ L.tables) (ht : t ∈ L.tables) (ne : s ≠ t) : s.id ≠ t.id ∧ (s.first + s.span ≤ t.first ∨ t.first + t.span ≤ s.first) :=
  @List.Pairwise.forall _ _ _ ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ ok.apart _ hs _ ht ne
theorem nodup : L.tables.Nodup := ok.apart.imp fun h e => h.1 (congrArg _ e)
theorem cards_pos : 0 < L.cards := Nat.pos_of_dvd_of_pos ok.cards (by norm_num)
theorem number_lt (ht : t ∈ L.tables) (h1 : j1 < t.J1) (h2 : j2 < t.J2) (h : a < t.blocks * 512) : t.number j1 j2 a < L.numbers :=
  ((Slab.number_lt h1 h2 h).2.trans_le (ok.each t ht).2.1).trans_le ok.room
theorem has_lt (h : L.Has t j1 j2 a) : t.number j1 j2 a < L.numbers := ok.number_lt h.1 h.2.1 h.2.2.1 (h.2.2.2.trans_le Slab.le_blocks)
/-- A number, up to whole blocks, belongs to one table, chunk and place. -/
theorem number_inj (hs : s ∈ L.tables) (ht : t ∈ L.tables) (h1 : j1 < s.J1) (h2 : j2 < s.J2) (h : a < s.blocks * 512) (h1' : j1' < t.J1)
    (h2' : j2' < t.J2) (h' : a' < t.blocks * 512) (e : s.number j1 j2 a = t.number j1' j2' a') : s = t ∧ j1 = j1' ∧ j2 = j2' ∧ a = a' := by
  obtain rfl : s = t := by_contra fun ne => by
    have := (ok.either hs ht ne).2; have := Slab.number_lt h1 h2 h; have := Slab.number_lt h1' h2' h'; omega
  exact ⟨rfl, Slab.number_inj h2 h h2' h' e⟩
theorem laid_number (h : L.Has t j1 j2 a) : L.laid θ card row lane side (t.number j1 j2 a) =
    if row < t.rows then t.entry θ (L.half * side + card) j1 a j2 row lane else 0 := by
  have inj {s i1 i2 b} (hs : s ∈ L.tables) (u : i1 ∈ range s.J1) (v : i2 ∈ range s.J2) (w : b ∈ range s.A) :=
    ok.number_inj h.1 hs h.2.1 h.2.2.1 (h.2.2.2.trans_le Slab.le_blocks) (mem_range.1 u) (mem_range.1 v) ((mem_range.1 w).trans_le Slab.le_blocks)
  have m1 := mem_range.2 h.2.1; have m2 := mem_range.2 h.2.2.1
  rw [laid, ← List.sum_toFinset _ ok.nodup, sum_eq_single_of_mem t (List.mem_toFinset.2 h.1) fun s hs ne =>
      sum_eq_zero fun _ u => sum_eq_zero fun _ v => sum_eq_zero fun _ w => if_neg fun e => ne (inj (List.mem_toFinset.1 hs) u v w e.1).1.symm,
    sum_eq_single_of_mem j1 m1 fun _ u ne => sum_eq_zero fun _ v => sum_eq_zero fun _ w => if_neg fun e => ne (inj h.1 u v w e.1).2.1.symm,
    sum_eq_single_of_mem j2 m2 fun _ v ne => sum_eq_zero fun _ w => if_neg fun e => ne (inj h.1 m1 v w e.1).2.2.1.symm,
    sum_eq_single_of_mem a (mem_range.2 h.2.2.2) fun _ w ne => if_neg fun e => ne (inj h.1 m1 m2 w e.1).2.2.2.symm]
  simp
omit ok in
theorem _root_.Readable.Direct.Layout.laid_off (h : ¬ L.Placed x) : L.laid θ card row lane side x = 0 :=
  List.sum_eq_zero (List.forall_mem_map.2 fun t ht => sum_eq_zero fun _ u => sum_eq_zero fun _ v => sum_eq_zero fun _ w =>
    if_neg fun e => h ⟨t, _, _, _, ⟨ht, mem_range.1 u, mem_range.1 v, mem_range.1 w⟩, e.1⟩)
theorem part_laid (h : L.Has t j1 j2 a) : L.part (L.laid θ) t card j1 a j2 row lane =
    if row < t.rows then t.entry θ card j1 a j2 row lane else 0 := by rw [part, ok.laid_number h, Nat.div_add_mod]
/-- What holds of 0 and of all entries holds of the whole matrix. -/
theorem laid_all {P : F → Prop} (zero : P 0) (h : L.Entries (L.laid θ) P) (hc : card < L.half) (hl : lane < 32) (hs : side < L.sides) :
    P (L.laid θ card row lane side x) := by
  by_cases p : L.Placed x
  · obtain ⟨t, j1, j2, a, p, rfl⟩ := p
    by_cases r : row < t.rows
    · exact part_at (X := L.laid θ) hc ▸ h t j1 j2 a p _ (card_lt hs hc) row r lane hl
    · rwa [ok.laid_number p, if_neg r]
  · rwa [laid_off p]
theorem switch_mem (ht : t ∈ L.tables) : L.switch X θ t.id = clip (t.shape L.cards) fun l =>
    L.part X t (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0 / t.rows) (l.getD 3 0 % t.rows) (l.getD 4 0) := by
  unfold switch
  split
  · next s e =>
    obtain rfl : s = t := by_contra fun ne => (ok.either (List.mem_of_find?_eq_some e) ht ne).1 (by simpa using List.find?_some e)
    rfl
  · next e => simpa using List.find?_eq_none.1 e t ht
omit ok in
theorem _root_.Readable.Direct.Layout.switch_other {id} (h : ∀ t ∈ L.tables, t.id ≠ id) : L.switch X θ id = θ id := by
  rw [switch, List.find?_eq_none.2 (by simpa using h)]
theorem long_switch {r} (ht : t ∈ L.tables) (hc : card < L.cards) (h1 : j1 < t.J1) (ha : a < t.A) (hr : r < t.J2 * t.rows) (hl : lane < 32) :
    L.switch X θ t.id [card, j1, a, r, lane] = L.part X t card j1 a (r / t.rows) (r % t.rows) lane := by
  rw [ok.switch_mem ht]; exact if_pos (by simp [Slab.shape]; omega)
theorem entry_switch (h : L.Has t j1 j2 a) (hc : card < L.cards) (hr : row < t.rows) (hl : lane < 32) :
    t.entry (L.switch X θ) card j1 a j2 row lane = L.part X t card j1 a j2 row lane := by
  rw [Slab.entry, ok.long_switch h.1 hc h.2.1 h.2.2.2 (digits_lt h.2.2.1 hr) hl, (two_digits hr).1, (two_digits hr).2]
/-- A table keeps its meaning exactly if X has its entries. -/
theorem switch_keeps (ht : t ∈ L.tables) (clipped : clip (t.shape L.cards) (θ t.id) = θ t.id) : L.switch X θ t.id = θ t.id ↔
    ∀ j1 j2 a, L.Has t j1 j2 a → ∀ card < L.cards, ∀ row < t.rows, ∀ lane < 32,
      L.part X t card j1 a j2 row lane = t.entry θ card j1 a j2 row lane := by
  refine ⟨fun e j1 j2 a h card hc row hr lane hl => by rw [← ok.entry_switch (θ := θ) h hc hr hl, Slab.entry, e]; rfl, fun h => ?_⟩
  rw [ok.switch_mem ht, ← clipped]
  refine funext fun l => if_ctx_congr .rfl (fun m => ?_) fun _ => rfl
  obtain ⟨-, -, -, p1, pa, p2, pr⟩ := ok.each t ht; have := ok.cards_pos; have := Nat.mul_pos p2 pr
  rcases m with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [h _ _ _ ⟨ht, by omega, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega), by omega⟩ _ (by omega) _ (Nat.mod_lt _ pr) _ (by omega),
    Slab.entry, Nat.div_add_mod]
omit ok in
theorem _root_.Readable.Direct.Layout.switch_eq (h : ∀ t ∈ L.tables, L.switch X θ t.id = θ t.id) : L.switch X θ = θ := funext fun id => by
  by_cases m : ∃ t ∈ L.tables, t.id = id
  · obtain ⟨t, ht, rfl⟩ := m; exact h t ht
  · exact switch_other (by simpa using m)
theorem switch_laid (clipped : ∀ t ∈ L.tables, clip (t.shape L.cards) (θ t.id) = θ t.id) : L.switch (L.laid θ) θ = θ :=
  switch_eq fun t ht => (ok.switch_keeps ht (clipped t ht)).2 fun _ _ _ h _ _ _ hr _ _ => by rw [ok.part_laid h, if_pos hr]
/-- Row values of s, which is t or t with other cuts of its long rows. -/
theorem read_switch (ht : t ∈ L.tables) (id : s.id = t.id) (J1 : s.J1 = t.J1) (A : s.A = t.A) (long : s.J2 * s.rows = t.J2 * t.rows) (w) :
    s.read L.cards w (L.switch X θ) = clip [L.cards - 1, s.J1 - 1, s.J2 - 1, s.rows - 1] fun l => let r := s.rows * l.getD 2 0 + l.getD 3 0
      L.values X t w (l.getD 0 0) (l.getD 1 0) (r / t.rows) (r % t.rows) := by
  refine funext fun l => if_ctx_congr .rfl (fun m => ?_) fun _ => rfl
  obtain ⟨-, -, -, p1, pa, p2, pr⟩ := ok.each t ht; have := ok.cards_pos; have p := long ▸ Nat.mul_pos p2 pr
  have := Nat.pos_of_mul_pos_left p; have := Nat.pos_of_mul_pos_right p
  rcases m with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, values, A]
  refine sum_congr rfl fun a ha => sum_congr rfl fun lane hl => ?_
  rw [Slab.entry, id, ok.long_switch ht (by omega) (by omega) (mem_range.1 ha) (long ▸ digits_lt (by omega) (by omega)) (mem_range.1 hl)]
theorem read_own (h : L.Has t j1 j2 0) (hc : card < L.cards) (hr : row < t.rows) (w) :
    t.read L.cards w (L.switch X θ) [card, j1, j2, row] = L.values X t w card j1 j2 row := by
  have := h.2.1; have := h.2.2.1
  rw [ok.read_switch h.1 rfl rfl rfl rfl, clip, if_pos (by simp; omega)]; simp [two_digits hr]
/-- A whole copy s against its pieces t. -/
theorem read_whole (h : L.Has t j1 j2 0) (id : s.id = t.id) (J1 : s.J1 = t.J1) (A : s.A = t.A) (J2 : s.J2 = 1) (rows : s.rows = t.J2 * t.rows)
    (hc : card < L.cards) (hr : row < t.rows) (w) :
    s.read L.cards w (L.switch X θ) [card, j1, 0, t.rows * j2 + row] = L.values X t w card j1 j2 row := by
  have := h.2.1; have := digits_lt h.2.2.1 hr
  rw [ok.read_switch h.1 id J1 A (by rw [J2, rows, one_mul]), clip, if_pos (by simp; omega)]; simp [two_digits hr]
end Ok
end Layout
end Readable.Direct
