-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copy of a house is a copy of the stage, and its picks are those of the house. -/
import Mixed.Geometry
import Direct.QueryPoint
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {X C : House.V} {x : Tenant.V} {q : Queries.V} {d : Queried.V} {m : ℕ} {new : List (ℕ × LeafV)}
abbrev _root_.Readable.Queries.V.more (q : Queries.V) (new : List (ℕ × LeafV)) : Queries.V := { q with picks := new ++ q.picks }
/-- The tenant at the places of its house t. -/
abbrev _root_.Readable.Tenant.V.placed (x : Tenant.V) (X : House.V) (t : Placed.V) : Placed.V :=
  ⟨{ x.toTable with A := X.toTable.A }, t.first + x.page * (Table.blocks.V X.toTable * block)⟩
def PicksIn (q : Queries.V) (X : House.V) (x : Tenant.V) (u : Placed.V) (M : LeafV) : Prop := let t := x.toTable; let G := ceilDiv t.A q.g
  M.shape = [q.sides * (t.J1 * t.J2 * G), q.sides * (t.J1 * t.A * t.J2)] ∧ ∀ side < q.sides, ∀ j1 < t.J1, ∀ j2 < t.J2, ∀ i < G, ∀ p,
    M [t.J1 * t.J2 * G * side + (G * (t.J2 * j1 + j2) + i), p] =
      if p = t.J2 * (t.A * (t.J1 * side + j1) + q.picked (x.placed X u) side j1 j2 i) + j2 then 1 else 0
theorem ok_more (ok : q.Ok) (apart : ∀ p ∈ new, ∀ t ∈ q.toFolded.tables, t.toTable.id ≠ p.1) : (q.more new).Ok := { ok with
  picks t m := by
    obtain ⟨M, look, h⟩ := ok.picks t m
    exact ⟨M, by rw [List.lookup_append, List.lookup_eq_none_iff.2 fun p u => by simpa using apart p u t m]; exact look, h⟩ }
theorem fine_with {x : QueryState.V} {s} (fine : x.Fine s) (ok : q.Ok) (fixed : q.toFolded.u.key % 2 = 0 ∧ s.Fixed q.toFolded.u.key) (none : q.onCopies = []) :
    (x.with q).Fine s ∧ ∀ μ, (x.with q).owed μ = x.owed μ := by
  have old {n} (h : n < x.queries.size) : (x.queries.push q)[n]! = x.queries[n]! := by simp [getElem!_def, Array.getElem?_push, h.ne]
  refine ⟨⟨⟨fun p m => (Array.mem_push.1 m).elim (fine.1.1 p) (· ▸ ok), fun y m => ?_, fun a m => ?_⟩,
    fun p m => (Array.mem_push.1 m).elim (fine.2 p) (· ▸ fixed)⟩, fun μ => ?_⟩
  · have := fine.1.2 y m; exact ⟨by simp; omega, old this.1 ▸ this.2⟩
  · obtain ⟨d, t, v, lt, h⟩ := fine.1.3 a m; exact ⟨d, t, v, by simp; omega, old lt ▸ h⟩
  · refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y m => by rw [old (fine.1.2 y (Array.mem_toList_iff.1 m)).1])) ?_
    simp [Queries.V.onU.eq_1 q, Layout.atSpots, Queries.V.weights, none]
omit [Setting] in
theorem ceilDiv_mono {a b g : ℕ} (h : a ≤ b) : ceilDiv a g ≤ ceilDiv b g := Nat.div_le_div_right (by omega)
/-- A tenant's groups are groups of its house. -/
theorem group_placed {t : Placed.V} (hg : q.g ∣ 64) (its : t.toTable = X.toTable) (chunk i) :
    (x.placed X t).slab.group q.g chunk i = t.slab.group q.g (x.page + chunk) i := by
  obtain ⟨k, e⟩ : q.g ∣ 512 := hg.trans (by decide)
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  simp only [Slab.group, Slab.blocks, Placed.V.slab, Table.V.slab, Table.blocks.V, its, block, e]
  rw [mul_left_comm _ q.g, mul_left_comm _ q.g, Nat.add_mul_div_left _ _ g0, Nat.mul_div_cancel_left _ g0]; ring
theorem reach_placed (ok : q.Ok) (B : X.Built) (m : x ∈ X.tenants) {t : Placed.V} (mem : t ∈ q.toFolded.tables) (its : t.toTable = X.toTable)
    {chunk i} (hc : chunk < x.toTable.J1 * x.toTable.J2) (hi : i < ceilDiv x.toTable.A q.g) :
    (x.placed X t).slab.group q.g chunk i < q.toFolded.numbers / q.g := by
  have := Layout.group_lt ok.lies.ok ok.g (t := t.slab) (List.mem_map_of_mem mem) (j1 := x.page + chunk) (j2 := 0) (i := i)
    (show _ < t.toTable.J1 from its ▸ (Nat.add_lt_add_left hc _).trans_le (B.pages_le m)) (show 0 < t.toTable.J2 by rw [its, B.sizes.1]; exact one_pos)
    (show i < ceilDiv t.toTable.A q.g from its ▸ hi.trans_le (ceilDiv_mono (B.A_le m)))
  rwa [show t.slab.J2 = 1 from (congrArg Table.V.J2 its).trans B.sizes.1, one_mul, add_zero, ← group_placed ok.g its] at this
theorem picks_of_lot (ok : q.Ok) (drawn : ∀ b < q.n, q.digit b = digitAt true (byteOf q.drawn.raw) b % 64) (B : X.Built) (m : x ∈ X.tenants)
    {t : Placed.V} (mem : t ∈ q.toFolded.tables) (its : t.toTable = X.toTable) (groups : x.toTable.A = X.toTable.A ∨ q.g ∣ x.toTable.A) {M : LeafV} :
    let P := Table.blocks.V t.toTable * block
    let L : Lot := ⟨q.toFolded.sides, x.toTable.J1, x.toTable.J2, x.toTable.A, q.g, 1, q.toFolded.numbers / q.g, (t.first + x.page * P) / q.g, P / q.g, true⟩
    M.shape = (Made.lot L).shape.map (· + 1) → M.entry = (Made.lot L).val Setting.ground.gen q.drawn.raw → L.ok → PicksIn q X x t M := by
  intro P L shape val fits
  have g0 := Nat.pos_of_dvd_of_pos ok.g (by decide)
  obtain ⟨p1, p2, p3, -⟩ := B.pos m
  have p4 : 0 < q.toFolded.sides := by have := ok.lies.ok.sides; simp only [Folded.V.layout] at this; omega
  have p5 : 0 < ceilDiv x.toTable.A q.g := (lt_ceilDiv g0).2 p2
  refine ⟨shape.trans ?_, fun side hs j1 h1 j2 h2 a ha p => ?_⟩
  · show [L.rows - 1 + 1, L.places - 1 + 1] = _
    rw [Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p4 p1) p3) one_pos) p5),
      Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p4 p1) p2) p3)]
    simp only [L, Lot.rows, Lot.places, mul_assoc, one_mul]; rfl
  have := lot_val Setting.ground.gen fits (Lot.pair_lt (Lot.pair_lt (Lot.pair_lt (Lot.pair_lt hs h1) h2) one_pos) ha) q.drawn.raw p
  rw [Lot.place_at _ h1 h2 one_pos ha, ← val] at this
  have low : min q.g (X.toTable.A - q.g * a) = min q.g (x.toTable.A - q.g * a) := by
    obtain e | ⟨k, e⟩ := groups; · rw [e]
    have lt := (lt_ceilDiv g0).1 ha; have := B.A_le m
    have : q.g * (a + 1) ≤ q.g * k := Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left (lt.trans_eq e))
    rw [mul_add_one] at this; omega
  rw [Queries.V.picked, Layout.picked, drawn _ ((mul_comm q.layout.sides _ ▸ Lot.pair_lt (reach_placed ok B m mem its (digits_lt h1 h2) ha) hs).trans_le ok.room),
    pickIn, Nat.mod_mod_of_dvd _ ok.g, show (x.placed X t).slab.A = X.toTable.A from rfl, low]
  convert this using 3
  · simp only [L, Lot.groups, ceilDiv]; ring
  · simp only [L, P, Lot.drawn, Lot.byte, Slab.group, Slab.blocks, Placed.V.slab, Table.V.slab, Folded.V.layout, block, Table.blocks.V, its]; ring_nf
omit [Setting] in
theorem largest_map {α} (l : List α) (a : α → ℕ) {f : ℕ → ℕ} (mono : Monotone f) (zero : f 0 = 0) : largest (l.map (f ∘ a)) = f (largest (l.map a)) := by
  rw [largest, largest, ← zero]; conv_rhs => rw [zero]
  generalize 0 = z; induction l generalizing z with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.foldl_cons, Function.comp, ← mono.map_max]; exact ih _
theorem pages_copied {l l' : List Tenant.V} (h : List.Forall₂ (fun x y => y.toTenancy = x.toTenancy ∧ m * Table.chunks.V y.toTable = Table.chunks.V x.toTable) l l')
    (side) : m * ((l'.filter (·.toTenancy.side = side)).map (Table.chunks.V ·.toTable)).sum = ((l.filter (·.toTenancy.side = side)).map (Table.chunks.V ·.toTable)).sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.filter_cons, a.1]; split <;> simp [mul_add, a.2, ih]
theorem _root_.Readable.Tenant.V.Copied.rows {k y} (h : x.Copied X q d m k y) : y.rows = x.rows := by
  obtain ⟨-, -, -, -, -, -, -, a, b, e, -⟩ := h.whole; simp only [Tenant.V.rows, Table.rows.V, h.tenant.1, a, b, e]
/-- **The copy of a house** has the sizes of a copy. -/
theorem _root_.Readable.House.V.Copied.sizes {z} (h : X.Copied C q z) : C.outer * C.toTable.J1 = X.toTable.J1 ∧
    C.toTable.A = C.outer * ceilDiv X.toTable.A q.g ∧ C.toTable.slots = X.toTable.slots := by
  obtain ⟨d, -, -, each, long⟩ := h.each
  have all {R : Tenant.V → Tenant.V → Prop} (r : ∀ x k y, x.Copied X q d C.outer k y → R x y) : List.Forall₂ R X.tenants C.tenants := by
    rw [← List.map_snd_zip long.ge, List.forall₂_map_right_iff]; exact each.imp fun _ _ => r _ _ _
  have maps {f g : Tenant.V → ℕ} (r : ∀ x k y, x.Copied X q d C.outer k y → f y = g x) : C.tenants.map f = X.tenants.map g := by
    have := all (R := fun x y => f y = g x) r; revert this; generalize X.tenants = a; generalize C.tenants = b; intro this
    induction this <;> simp [*]
  have pages := pages_copied (m := C.outer) (all fun x k y a => ⟨a.tenant.2.1, by rw [← a.whole.2.2.2.2.2.1, a.tenant.1, Table.chunks.V, a.whole.2.2.2.2.1, mul_one]⟩)
  rw [h.built.1.shape, h.built.2.shape]
  refine ⟨?_, ?_, congrArg largest (maps fun _ _ _ a => a.rows)⟩
  · show _ * max _ _ = max _ _
    rw [← Nat.mul_max_mul_left]; exact congrArg₂ _ (pages 0) (pages 1)
  · refine (congrArg largest (maps (g := (fun a => C.outer * ceilDiv a q.g) ∘ (·.toTable.A)) fun _ _ _ a => a.tenant.1 ▸ a.whole.2.2.2.2.2.2.1)).trans
      (largest_map _ _ (fun _ _ u => Nat.mul_le_mul_left _ (ceilDiv_mono u)) ?_)
    rw [ceilDiv, zero_add]; cases q.g <;> simp
theorem _root_.Readable.House.V.Copied.of {z k tables stage} (h : X.Copied C q z) (O : Copy.V.Of k tables q.g stage) (same : z.queried = k.queried) :
    z.Of tables q.g stage := by
  obtain ⟨a, b, e⟩ := h.sizes; obtain ⟨whole, pieces, source⟩ := h.rider; obtain ⟨d, one, its, -⟩ := h.each
  have B := h.built.2; have S := B.sizes; have T := h.built.1.sizes
  obtain ⟨y, m⟩ := List.exists_mem_of_ne_nil _ B.some; obtain ⟨p1, p2, p3, p4⟩ := B.pos m
  have forms : z.forms = [] := by rw [Copy.V.forms, one]; exact (congrArg (·.coded) its).trans T.2.2.2.2.2.1
  have count := (Of.mem O (same ▸ one ▸ List.mem_singleton_self d)).2.2.1
  refine ⟨same ▸ O.queried, ?_, ?_, ?_, ⟨1, one_dvd _, ?_, by rw [whole, pieces, one_mul], .inl rfl⟩, fun t u => ?_, ⟨h.unpaged, fun t u => ?_⟩, fun n => ?_, fun d' u => ?_⟩
  · simp only [whole, one, List.map_singleton, List.sum_singleton, count, its, T.1, b, ← a]; ring
  · rw [whole, S.2.1, S.2.2.2.2.1]
    exact ⟨(Nat.zero_le _).trans_lt (B.page_lt m p1 p3), p2.trans_le (B.A_le m), p4.trans_le (B.rows_le m), one_pos, four_pos⟩
  · rw [whole]; exact ⟨S.1, h.hashed.1, S.2.2.2.2.2.2, S.2.2.2.2.2.1, by rw [B.shape]; exact ⟨rfl, rfl⟩⟩
  · rw [whole, pieces, Nat.div_one, ← S.1]
  · cases source.symm.trans u
    exact ⟨by simp [one, its], h.plain.1, whole ▸ e, by rw [whole, S.2.1, T.2.1], by rw [whole, S.2.2.1, T.2.2.1], by rw [whole, S.2.2.2.1, S.2.1, T.2.1],
      fun n => by rw [h.built.1.shape] at n; cases n⟩
  · cases source.symm.trans u; rw [whole, Table.chunks.V, T.1, mul_one, ← a]; exact Dvd.intro_left _ rfl
  · cases source.symm.trans n
  · rw [one, List.mem_singleton] at u; subst u; exact ⟨forms ▸ its ▸ T.2.2.2.2.2.1, (absurd forms ·)⟩
end Readable.Direct
