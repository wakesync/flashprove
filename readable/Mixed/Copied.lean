-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A house that is gathered from its tenants, and its copy. -/
import Mixed.NewHouse
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.House.V
open Direct Finset KL
local notation "F" => Direct.F
variable [Setting] [Unclassed] {X C : House.V} {σ : Sides} {x y : Tenant.V} {θ θ' ρ : Tabs F} {j1 j2 a p q row card lane : ℕ}
local notation "c" => cardCount
omit [Setting] [Unclassed] in
theorem sum_at {α} {l : List α} {P : α → Prop} {f : α → F} (h : l.Pairwise fun a b => ¬(P a ∧ P b)) (off : ∀ b ∈ l, ¬P b → f b = 0) {a} (m : a ∈ l) (k : P a) :
    (l.map f).sum = f a := by
  induction h with
  | nil => cases m
  | @cons b l u _ ih =>
    rw [List.forall_mem_cons] at off; rw [List.map_cons, List.sum_cons]
    obtain rfl | m := List.mem_cons.1 m
    · rw [List.sum_eq_zero (List.forall_mem_map.2 fun b m => off.2 b m fun v => u b m ⟨k, v⟩), add_zero]
    · rw [off.1 fun v => u a m ⟨v, k⟩, ih off.2 m, zero_add]
theorem gathered_off (n : ¬X.Taken σ (·.rows) p q row) : X.gathered σ θ [card, p, q, row, lane] = 0 := by
  rw [gathered, clip]; split; swap; · rfl
  exact List.sum_eq_zero (List.forall_mem_map.2 fun x m => sum_eq_zero fun _ u => sum_eq_zero fun _ v => sum_eq_zero fun _ w =>
    if_neg fun e => n ⟨x, m, ⟨e.1, _, mem_range.1 u, _, mem_range.1 w, _, mem_range.1 v, e.2.1, e.2.2.1⟩, e.2.2.2⟩)
theorem gathered_congr (e : ∀ x ∈ X.tenants, θ' x.id = θ x.id) : X.gathered σ θ' = X.gathered σ θ := by
  unfold gathered; refine congrArg _ (funext fun l => congrArg _ (List.map_congr_left fun x m => ?_))
  simp only [Slab.entry, show θ' x.toTable.slab.id = _ from e x m]; rfl
theorem lodged_congr (e : θ' X.id = θ X.id) : X.lodged σ θ' x = X.lodged σ θ x := by
  simp only [lodged, Slab.entry, show θ' X.toTable.slab.id = _ from e]; rfl
namespace Built
variable (h : X.Built)
include h
theorem gathered_on (m : x ∈ X.tenants) (here : x.here σ) (hc : card < c) (h1 : j1 < x.toTable.J1) (ha : a < x.toTable.A) (h2 : j2 < x.toTable.J2)
    (hr : row < x.rows) (hl : lane < 32) :
    X.gathered σ θ [card, page x j1 j2, X.place x a, row, lane] = x.toTable.slab.entry θ card j1 a j2 row lane := by
  have := h.page_lt m h1 h2; have := h.place_lt m ha; have := (h.rows_le m).trans h.slots_le
  rw [gathered, clip, if_pos (by simp [Slab.shape, Table.V.slab, h.sizes.1, rows] at *; omega),
    sum_at (h.alone (σ := σ) (p := page x j1 j2) (q := X.place x a)) (fun y _ n => sum_eq_zero fun _ u => sum_eq_zero fun _ v => sum_eq_zero fun _ w =>
      if_neg fun e => n ⟨e.1, _, mem_range.1 u, _, mem_range.1 w, _, mem_range.1 v, e.2.1, e.2.2.1⟩) m ⟨here, _, h1, _, ha, _, h2, rfl, rfl⟩]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have one {k1 k2 b} (v : k2 ∈ range x.toTable.J2) (e : page x j1 j2 = page x k1 k2) (f : X.place x a = X.place x b) := h.at_inj m h2 (mem_range.1 v) ha e f
  rw [sum_eq_single_of_mem j1 (mem_range.2 h1) fun _ _ n => sum_eq_zero fun _ v => sum_eq_zero fun _ _ => if_neg fun e => n (one v e.2.1 e.2.2.1).1.symm,
    sum_eq_single_of_mem j2 (mem_range.2 h2) fun _ v n => sum_eq_zero fun _ _ => if_neg fun e => n (one v e.2.1 e.2.2.1).2.2.symm,
    sum_eq_single_of_mem a (mem_range.2 ha) fun _ _ n => if_neg fun e => n (one (mem_range.2 h2) e.2.1 e.2.2.1).2.1.symm, if_pos ⟨here, rfl, rfl, hr⟩]
/-- Tenants of bits make a clean house. -/
theorem gathered_clean (e : θ' X.id = X.gathered σ θ) (bits : ∀ x ∈ X.tenants, x.toTable.Columns θ fun v => ∀ row < x.rows, Bit (v row)) :
    clip (X.toTable.slab.shape c) (θ' X.id) = θ' X.id ∧ X.toTable.Clean θ' := by
  refine ⟨by rw [e]; exact clip_clip .., fun p _ j2 h2 q _ card hc lane hl => ?_⟩
  obtain rfl : j2 = 0 := by have := h.sizes.1; omega
  simp only [Slab.entry, show θ' X.toTable.slab.id = _ from e, mul_zero, zero_add]
  refine ⟨fun row _ => ?_, fun row _ le => gathered_off fun ⟨x, m, _, lt⟩ => ?_, by simp [h.sizes], by simp [h.sizes]⟩
  · by_cases t : X.Taken σ (·.rows) p q row; swap; · exact .inl (gathered_off t)
    obtain ⟨x, m, ⟨here, j1, h1, a, ha, j2, h2, rfl, rfl⟩, lt⟩ := t
    rw [h.gathered_on m here hc h1 ha h2 lt hl]; exact bits x m _ h1 _ h2 _ ha _ hc _ hl _ lt
  · have := h.rows_le m; rw [h.sizes.2.1] at le; dsimp only at lt; omega
/-- Tenants that are idle if they aren't there lodge in the house that gathers them. -/
theorem lodges (some : 0 < c) (e : X.Gathers σ θ) (clipped : ∀ x ∈ X.tenants, clip (x.toTable.slab.shape c) (θ x.id) = θ x.id)
    (idle : ∀ x ∈ X.tenants, x.here σ = false → x.toTenancy.Idles x.toTable θ) : X.Lodges σ θ := fun x m => by
  rw [← clipped x m]; refine clip_congr fun l i => ?_
  obtain ⟨p1, p2, p3, p4⟩ := h.pos m; have := Nat.mul_pos p3 p4
  rcases i with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | @⟨n, _, _, _, u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩
  simp only [Table.V.slab, List.getD_cons_zero, List.getD_cons_succ] at *
  have h2 : n / x.rows < x.toTable.J2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; unfold Tenant.V.rows at *; omega); have hr := Nat.mod_lt n p4
  conv_lhs => rw [← Nat.div_add_mod n x.rows]
  unfold virtual; split
  · simp only [Slab.entry, mul_zero, zero_add]
    exact ((congrFun e _).trans (h.gathered_on m ‹_› (by omega) (by omega) (by omega) h2 hr (by omega))).symm
  · exact idle x m (Bool.eq_false_iff.2 ‹_›) _ (by omega) _ h2 _ (by omega) _ (by omega) _ (by omega) _ hr
end Built
omit [Setting] [Unclassed] in
theorem largest_map {α β} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) {f : α → ℕ} {g : β → ℕ} (φ : ℕ → ℕ) (mono : Monotone φ) (z : φ 0 = 0)
    (e : ∀ a b, R a b → g b = φ (f a)) : largest (m.map g) = φ (largest (l.map f)) := by
  unfold largest; rw [← z]; nth_rw 2 [z]; generalize 0 = n
  induction h generalizing n with
  | nil => rfl
  | cons r _ ih => simp only [List.map_cons, List.foldl_cons, e _ _ r, ← mono.map_max, ih]
omit [Setting] [Unclassed] in
theorem paired {α β} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) : (∀ a ∈ l, ∃ b ∈ m, R a b) ∧ ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction h <;> simp_all
omit [Setting] [Unclassed] in
theorem by_runs (G m j i : ℕ) : G * j + i = m * G * (j / m) + (G * (j % m) + i) := by
  conv_lhs => rw [← Nat.div_add_mod j m]
  ring
theorem picked_page {q : Queries.V} {t : Placed.V} {side i} (hg : q.g ∣ 64) (table : t.toTable = X.toTable) (one : X.toTable.J2 = 1) :
    q.picked ⟨{ x.toTable with A := X.toTable.A }, t.first + x.page * (Table.blocks.V X.toTable * block)⟩ side j1 j2 i = q.picked t side (page x j1 j2) 0 i := by
  obtain ⟨w, hw⟩ : q.g ∣ ceilDiv X.toTable.A 512 * 512 := (hg.trans (by decide)).mul_left _
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  obtain ⟨_, first⟩ := t; cases table
  refine congrArg (fun n => pickIn q.g X.toTable.A i (q.digit (q.layout.sides * n + side))) ?_
  show (first + x.page * (ceilDiv X.toTable.A 512 * 512)) / q.g + ceilDiv X.toTable.A 512 * 512 / q.g * (x.toTable.J2 * j1 + j2) + i =
    first / q.g + ceilDiv X.toTable.A 512 * 512 / q.g * (X.toTable.J2 * page x j1 j2 + 0) + i
  rw [hw, mul_left_comm, Nat.add_mul_div_left _ _ g0, Nat.mul_div_cancel_left _ g0, one, page]; ring
set_option maxHeartbeats 400000 in
/-- **The copy of a house** has the house's entries, if those of its tenants have theirs. -/
theorem Copied.is {z : Copy.V} {q : Queries.V} {ts n} (h : X.Copied C q z) (of : z.Of ts q.g n) (hg : q.g ∣ 64) (from' : X.Gathers σ ρ) (to' : C.Gathers σ θ)
    (each : ∀ k ∈ C.copies, k.IsBy q θ ρ) : z.Is q θ ρ := by
  obtain ⟨⟨bX, bC⟩, ⟨-, one⟩, -, ⟨whole, -, source⟩, -, d, queried, table, pairs, long⟩ := h
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide); have m0 := bC.outer
  have snd : (C.copies.zip C.tenants).map (·.2) = C.tenants := List.map_snd_zip long.ge
  have A : C.toTable.A = C.outer * ceilDiv X.toTable.A q.g := by
    conv_lhs => rw [bC.shape, ← snd]
    conv_rhs => rw [bX.shape]
    simp only [houseShape.V, List.map_map]
    exact largest_map pairs (C.outer * ceilDiv · q.g) (fun _ _ le => Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega)))
      (by simp [ceilDiv, g0]) fun _ _ k => by simp [k.tenant.1, k.whole]
  have rows {x k y} (u : Tenant.V.Copied x X q d C.outer k y) : y.rows = x.rows := by simp [Tenant.V.rows, Table.rows.V, u.tenant.1, u.whole]
  have slots : C.toTable.slots = X.toTable.slots := by
    conv_lhs => rw [bC.shape, ← snd]
    conv_rhs => rw [bX.shape]
    simp only [houseShape.V, List.map_map]
    exact largest_map pairs (·) monotone_id rfl fun _ _ k => rows k
  intro d' m j1 h1 j2 h2 i hi card hc row hr lane hl
  obtain rfl : d' = d := by simpa [queried] using m
  have first : d'.first = 0 := by
    obtain ⟨_ | ⟨t, ts⟩, -, ne, e⟩ := of.queried; · exact absurd rfl ne
    rw [queriedOf_eq, queried] at e; exact congrArg (·.first) (List.cons.inj e).1
  rw [table] at h1 h2 hi; obtain rfl : j2 = 0 := by have := bX.sizes.1; omega
  have R : Table.rows.V X.toTable = Table.rows.V C.toTable := by simp [Table.rows.V, slots, bX.sizes, bC.sizes]
  set G := ceilDiv X.toTable.A q.g with hG; set m := C.outer
  have lt : G * (j1 % m) + i < m * G := digits_lt (Nat.mod_lt _ m0) hi
  have at' : G * j1 + i = m * G * (j1 / m) + (G * (j1 % m) + i) := by_runs ..
  simp only [Queried.V.place, first, table, bX.sizes.1, one_mul, add_zero, zero_add, whole, A, ← hG, at', two_digits lt, Copy.V.source', Copy.V.row, source,
    Option.filter_some, bX.sizes.2.1, bC.sizes.2.1, lt_irrefl, decide_false, Bool.false_eq_true, if_false, Option.elim, R, if_pos (whole ▸ hr), Slab.entry,
    mul_zero, show d'.table.slab.id = X.id from congrArg (·.id) table, show ρ X.id = _ from from', show θ C.toTable.slab.id = _ from to']
  generalize hb : q.picked d'.table _ j1 0 i = b
  have bound : q.g * i ≤ b ∧ b < X.toTable.A ∧ b < q.g * i + q.g := hb ▸ ⟨Nat.le_add_right .., table ▸ pickIn_lt (A := d'.table.toTable.A) g0 (by rwa [table]) _⟩
  have place {x a} (u : x ∈ X.tenants) (ha : a < x.toTable.A) : X.place x a = a := by simp [place, one, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha]
  have placeC {x k y} (u : Tenant.V.Copied x X q d' m k y) (a) : C.place y a = G * (a / ceilDiv x.toTable.A q.g) + a % ceilDiv x.toTable.A q.g := by
    simp only [House.V.place, A, u.tenant.1, u.whole.2.2.2.2.2.2.1]; rw [Nat.mul_div_cancel_left _ m0, Nat.mul_div_cancel_left _ m0]
  have here {x k y} (u : Tenant.V.Copied x X q d' m k y) : y.here σ = x.here σ := by rw [Tenant.V.here, u.tenant.2.1]; rfl
  by_cases t : X.Taken σ (·.rows) j1 b row
  · obtain ⟨x, u, ⟨live, a1, g1, a, ha, a2, g2, rfl, e⟩, low⟩ := t
    obtain rfl : a = b := (e.trans (place u ha)).symm
    obtain ⟨p, mp, k⟩ := (paired pairs).1 x u; obtain ⟨mk, my⟩ := List.of_mem_zip mp
    obtain ⟨-, -, -, -, J2, J1, kA, kslots, kwidth, -⟩ := k.whole
    set H := ceilDiv x.toTable.A q.g with hH; set j := x.toTable.J2 * a1 + a2
    have hi' : i < H := hH ▸ (lt_ceilDiv g0).2 (bound.1.trans_lt ha)
    have hj : j < m * p.1.whole.J1 := (digits_lt g1 g2).trans_eq J1.symm
    have lt' : H * (j % m) + i < m * H := digits_lt (Nat.mod_lt _ m0) hi'
    have pg : page x a1 a2 = m * p.2.page + j := by rw [k.tenant.2.2, page, add_assoc]
    have := bC.gathered_on (θ := θ) (j1 := j / m) (a := H * (j % m) + i) my ((here k).trans live) hc (by rw [k.tenant.1]; exact Nat.div_lt_of_lt_mul hj)
      (by rwa [k.tenant.1, kA]) (j2 := 0) (by rw [k.tenant.1, J2]; exact one_pos) (low.trans_eq (rows k).symm) hl
    rw [placeC k, ← hH, (two_digits hi').1, (two_digits hi').2, page, k.tenant.1, J2, one_mul, add_zero] at this
    conv_lhs => rw [pg, Nat.mul_add_div m0, Nat.mul_add_mod, this]
    conv_rhs => rw [← place u ha, bX.gathered_on u live hc g1 ha g2 low hl]
    have is := each _ mk _ (by rw [k.queried]; exact List.mem_singleton_self _) a1 g1 a2 g2 i
    have pos := Nat.mul_pos (bX.pos u).1 (bX.pos u).2.2.1
    simp only [Table.chunks.V, Nat.mul_div_cancel_left _ pos, zero_add, kA, ← hH] at is
    replace is := is hi' card hc row (by rw [← k.tenant.1]; exact low.trans_eq (rows k).symm) lane hl
    rw [by_runs H m,
      (two_digits lt').1, (two_digits lt').2] at is
    refine is.trans ?_
    simp only [Copy.V.source', Copy.V.row, k.source]
    rw [show Option.filter _ _ = Option.none by split <;> simp [kwidth]]
    refine (if_pos low).trans (congrArg (x.toTable.slab.entry ρ card a1 · a2 row lane) (Eq.trans ?_ hb))
    exact picked_page hg table bX.sizes.1
  · rw [gathered_off t]
    refine gathered_off fun ⟨y, v, ⟨live, b1, g1, a, ha, b2, g2, e₁, e₂⟩, lt⟩ => t ?_
    rw [← snd] at v; obtain ⟨⟨z, y'⟩, mp, e⟩ := List.mem_map.1 v; obtain rfl : y' = y := e
    obtain ⟨x, u, k⟩ := (paired pairs).2 _ mp; dsimp only at k
    obtain ⟨-, -, -, -, J2, J1, kA, -⟩ := k.whole
    rw [placeC k] at e₂; rw [k.tenant.1] at g1 g2 ha; rw [page, k.tenant.1, J2] at e₁; rw [kA] at ha
    set H := ceilDiv x.toTable.A q.g
    have H0 : 0 < H := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ha)
    have le : H ≤ G := Nat.div_le_div_right (by have := bX.A_le u; omega)
    have hi' : i < H := by
      have := congrArg (· % G) e₂; simp only [(two_digits hi).2, (two_digits ((Nat.mod_lt a H0).trans_le le)).2] at this; exact this ▸ Nat.mod_lt a H0
    have hb' : b < x.toTable.A := k.groups.elim (· ▸ bound.2.1) fun ⟨⟨w, e⟩, _⟩ => by
      have := (lt_ceilDiv g0).1 hi'; rw [e] at this ⊢; have := Nat.lt_of_mul_lt_mul_left this; nlinarith [bound.2.2]
    have p2 := (bX.pos u).2.2.1; let j := m * b1 + j1 % m
    have hj : j < x.toTable.J2 * x.toTable.J1 := by rw [mul_comm]; exact (digits_lt g1 (Nat.mod_lt _ m0)).trans_eq ((mul_comm ..).trans J1)
    refine ⟨x, u, ⟨(here k).symm.trans live, _, Nat.div_lt_of_lt_mul hj, b, hb', _, Nat.mod_lt j p2, ?_, (place u hb').symm⟩, lt.trans_eq (rows k)⟩
    rw [page, add_assoc, Nat.div_add_mod, ← k.tenant.2.2, ← Nat.div_add_mod j1 m, e₁, show b2 = 0 by omega]; ring
end Readable.House.V
