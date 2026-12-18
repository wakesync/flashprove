-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rows of a copy against those of its pieces and its sources. -/
import Direct.Stages
import Direct.QueryFold
noncomputable section
namespace Readable
open Direct List
variable [Setting] {q : Queries.V} {c : Copy.V} {θ ρ : Tabs Direct.F} {s : Table.V}
/-- The copy has ρ's entries of the picked places. -/
def Copy.V.Repeats (c : Copy.V) (q : Queries.V) (θ ρ : Tabs Direct.F) : Prop := ∀ d ∈ c.queried, d.All q.g fun j1 j2 i =>
  ∀ card < Setting.parameters.cards, ∀ lane < 32, let x := d.place q.g j1 j2 i; let s := d.table.toTable
  ∀ slot < s.slots, ∀ k < s.width, c.whole.slab.entry θ card (x / c.whole.A) (x % c.whole.A) 0 (c.whole.width * slot + k) lane =
    d.table.slab.entry ρ card j1 (q.picked d.table (card / (Setting.parameters.cards / q.sides)) j1 j2 i) j2 (s.width * slot + k) lane
/-- The same for a copy of s alone, in its live chunks. -/
def Copy.V.Mirrors (c : Copy.V) (q : Queries.V) (s : Table.V) (θ ρ : Tabs Direct.F) : Prop := let G := ceilDiv s.A q.g
  ∀ n < s.J1 * s.J2, s.liveAt n = 1 → ∀ i < G, ∀ card < Setting.parameters.cards, ∀ lane < 32, ∀ slot < s.slots, ∀ k < s.width,
  c.whole.slab.entry θ card ((G * n + i) / c.whole.A) ((G * n + i) % c.whole.A) 0 (c.whole.width * slot + k) lane = s.slab.entry ρ card (n / s.J2)
    (q.picked c.queried.head!.table (card / (Setting.parameters.cards / q.sides)) 0 (c.pageOf n) i) (n % s.J2) (s.width * slot + k) lane
/-- The first planes of the copy's live entries are bits that keep the entry constraints of s. -/
def Copy.V.Narrow (c : Copy.V) (s : Table.V) (θ : Tabs Direct.F) : Prop := ∀ j1 < c.whole.J1, c.whole.liveAt j1 = 1 → ∀ a < c.whole.A,
  ∀ card < Setting.parameters.cards, ∀ lane < 32, ∀ slot < c.whole.slots, let x k := c.whole.slab.entry θ card j1 a 0 (c.whole.width * slot + k) lane
  (∀ k < s.width, Bit (x k)) ∧ ∀ rule ∈ s.rules, ruleAt rule s.width x = 0
theorem Copy.V.Of.mirrors {tables stage} (O : c.Of tables q.g stage) (source : c.source = some s) (plain : s.paged = none) :
    c.Mirrors q s θ ρ ↔ c.Repeats q θ ρ := by
  obtain ⟨d, e, rfl⟩ := map_eq_singleton_iff.1 (O.own _ source).1
  have first : d.first = 0 := by
    obtain ⟨_ | ⟨a, l⟩, -, n, u⟩ := O.queried; · cases n rfl
    rw [e, queriedOf_eq] at u; rw [(cons.inj u).1]
  simp only [Copy.V.Mirrors, Copy.V.Repeats, e, forall_mem_singleton, Queried.V.All, Queried.V.place, first, zero_add, Table.V.liveAt, plain,
    Copy.V.pageOf, O.runs.1, Option.elim, forall_const, head!_cons, Queries.V.picked, Layout.picked, mul_zero]
  refine ⟨fun h j1 a j2 b => by simpa only [two_digits b] using! h _ (digits_lt a b), fun h n lt => ?_⟩
  have := h _ (Nat.div_lt_of_lt_mul (mul_comm _ d.table.toTable.J2 ▸ lt)) _ (Nat.mod_lt n (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)))
  erw [Nat.div_add_mod] at this; exact this
theorem Copy.V.Of.source_mem {tables g stage} (O : c.Of tables g stage) (source : c.source = some s) : s ∈ tables.map (·.toTable) := by
  obtain ⟨d, e, rfl⟩ := map_eq_singleton_iff.1 (O.own _ source).1; exact mem_map_of_mem (Of.mem O (e ▸ .head _)).1
/-- The rows and planes that the source lacks are 0. -/
def Copy.V.Blank (c : Copy.V) (s : Table.V) (θ : Tabs Direct.F) : Prop := c.whole.Columns θ fun x =>
  ∀ row < Table.rows.V c.whole, s.slots ≤ row / c.whole.width ∨ s.width ≤ row % c.whole.width → x row = 0
theorem Copy.V.Of.clean_like {tables g stage} (O : c.Of tables g stage) (slots : c.whole.slots = s.slots) (le : s.width ≤ c.whole.width)
    (rules : c.whole.rules = s.rules) (zeros : c.whole.zeros = c.whole.width - s.width) : c.pieces.Clean θ ↔ c.Narrow s θ ∧ c.Blank s θ := by
  obtain ⟨k, ⟨n, cut⟩, e, all, rows⟩ := O.pieces
  have k0 : 0 < k := Nat.pos_of_mul_pos_right (cut ▸ O.pos.2.2.1); have n0 : 0 < n := Nat.pos_of_mul_pos_left (cut ▸ O.pos.2.2.1)
  have w0 := O.pos.2.2.2.1
  have fit : c.pieces.slots * c.pieces.width ≤ Table.rows.V c.pieces := le_roundUp (e ▸ O.pos.2.2.2.2)
  simp only [Table.V.Clean, Copy.V.Narrow, Table.V.liveAt, O.whole.2.2.1, Option.elim, forall_const, Copy.V.Blank, Table.V.Columns, Table.V.slab, Slab.entry, ← all]
  generalize Table.rows.V c.pieces = R at *
  simp only [e, cut, Nat.mul_div_cancel_left _ k0, O.whole.1, Nat.lt_one_iff, forall_eq, mul_zero, zero_add, rules, zeros, ← slots] at *
  generalize c.whole.width = w at *
  have long {j} (h : j < k) : R * j = w * (n * j) := by
    obtain rfl | rfl := rows; exacts [by simp [Nat.lt_one_iff.1 h], by ring]
  refine ⟨fun h => ⟨fun j1 a i b card d lane l slot u => ?_, fun j1 a i b card d lane l row u v => ?_⟩, fun ⟨h, h'⟩ j1 a j u i b card d lane l => ?_⟩
  · have m := Nat.div_lt_of_lt_mul (mul_comm k n ▸ u); have := h j1 a _ m i b card d lane l
    have p := this.2.3 _ (Nat.mod_lt slot n0); have r t (lt : t < s.width) := this.1 _ (row_lt fit (Nat.mod_lt slot n0) (lt.trans_le le))
    simp only [long m, ← add_assoc, ← mul_add, Nat.div_add_mod, Nat.sub_sub_self le] at p r; exact ⟨r, p⟩
  · have m := Nat.div_lt_of_lt_mul (mul_comm k R ▸ u); have := (h j1 a _ m i b card d lane l).2
    have r := Nat.mod_lt row (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u))
    rw [← Nat.div_add_mod row R] at v ⊢
    refine (le_or_gt (n * w) (row % R)).elim (this.1 _ r) fun lt => ?_
    have x := (Nat.div_lt_iff_lt_mul w0).2 lt; have := this.2 _ x (row % R % w - s.width); have := Nat.mod_lt (row % R) w0
    rw [long m, Nat.mul_add_div w0, Nat.mul_add_mod] at v
    have v := v.resolve_left (digits_lt m x).not_ge
    rw [← Nat.div_add_mod (row % R) w]; convert ‹_ → _› (by omega) using 6; omega
  · have zero row (lt : row < R) (p : n ≤ row / w ∨ s.width ≤ row % w) := h' j1 a i b card d lane l (R * j + row) (digits_lt u lt) (by
      rw [long u, Nat.mul_add_div w0, Nat.mul_add_mod]; refine p.imp_left fun p => ?_
      obtain rfl | rfl := rows; exacts [by omega, absurd ((Nat.div_lt_iff_lt_mul w0).2 lt) p.not_gt])
    have own slot (lt : slot < n) := h j1 a i b card d lane l _ (digits_lt u lt)
    simp only [mul_add, ← long u, add_assoc] at own
    refine ⟨fun row lt => ?_, fun row lt p => zero row lt (.inl ((Nat.le_div_iff_mul_le w0).2 p)), fun slot lt t p =>
      zero _ (row_lt fit lt (by omega)) (.inr (by rw [(two_digits (by omega)).2]; omega)), fun slot lt => by rw [Nat.sub_sub_self le]; exact (own slot lt).2⟩
    by_cases p : n ≤ row / w ∨ s.width ≤ row % w; · exact .inl (zero row lt p)
    exact Nat.div_add_mod row w ▸ (own _ (by omega)).1 _ (by omega)
theorem Copy.V.Of.clean_iff {tables g stage} (O : c.Of tables g stage) (source : c.source = some s) :
    c.pieces.Clean θ ↔ c.Narrow s θ ∧ c.Blank s θ := let ⟨_, _, a, b, d, e, _⟩ := O.own _ source; O.clean_like a b d e
theorem Copy.V.Of.clean_whole {tables g stage} (O : c.Of tables g stage) (coded : c.forms ≠ []) : c.pieces.Clean θ ↔ c.whole.Clean θ := by
  have H := O.hashed ((O.coded _ (Of.head O)).2 coded).1; have z := H.2.2.1.trans (Nat.sub_self c.whole.width).symm
  let s := { c.whole with id := 0 }
  refine (O.clean_like (s := s) rfl le_rfl rfl z).trans (clean_like (c := { c with pieces := c.whole }) (s := s) { O with
    pieces := ⟨1, one_dvd _, by rw [Nat.div_one, ← O.whole.1], one_mul _, .inl rfl⟩
    hashed _ := ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, (absurd · coded), H.2.2.2.2.2⟩ } rfl le_rfl rfl z).symm
namespace Copy.V.Of
variable {stage : ℕ} (O : c.Of q.toFolded.tables q.g stage) (ok : q.Ok)
include O
theorem every {P : ℕ → ℕ → Prop} (h : ∀ d ∈ c.queried, d.All q.g fun j1 j2 i => P (d.place q.g j1 j2 i / c.whole.A) (d.place q.g j1 j2 i % c.whole.A))
    {j1 a} (x : j1 < c.whole.J1) (y : a < c.whole.A) : P j1 a := by
  obtain ⟨d, m, n⟩ := Of.onto O (digits_lt x y); simp only [Queried.V.All, not_forall, not_not] at n
  obtain ⟨_, a1, _, a2, _, a3, n⟩ := n; simpa only [n, two_digits y] using h d m _ a1 _ a2 _ a3
include ok
theorem is_iff (source : c.source = some s) (padded : Padding c ρ) : c.Is q θ ρ ↔ c.Repeats q θ ρ ∧ c.Blank s θ := by
  obtain ⟨one, -, slots, le, -⟩ := O.own _ source; have w := O.pos.2.2.2.1
  have its d (m : d ∈ c.queried) : d.table.toTable = s := mem_singleton.1 (one ▸ mem_map_of_mem m)
  have row d (m : d ∈ c.queried) : d.All q.g fun j1 j2 i => ∀ card < Setting.parameters.cards, ∀ lane < 32, ∀ row,
      c.source' q ρ d j1 j2 i card row lane = if row / c.whole.width < s.slots ∧ row % c.whole.width < s.width then d.table.slab.entry ρ card j1
        (q.picked d.table (card / (Setting.parameters.cards / q.sides)) j1 j2 i) j2 (s.width * (row / c.whole.width) + row % c.whole.width) lane
      else 0 := fun j1 a j2 b i e card f lane l row => by
    obtain rfl := its d m
    have fit : _ ≤ Table.rows.V d.table.toTable := le_roundUp (Nat.pos_of_mul_pos_left
      (ok.lies.ok.each _ (ok.lies.tables ▸ mem_map_of_mem (Of.mem O m).1)).2.2.2.2.2.2)
    have := padded _ source card f j1 a (q.picked d.table (card / q.layout.half) j1 j2 i)
      (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) e _).1 j2 b row
    clear its one padded
    rw [ok.lies.half]
    obtain lt | lt := le.lt_or_eq <;> simp only [Copy.V.source', Copy.V.row, source, lt, Option.filter, decide_true, lt_irrefl, decide_false, if_true,
      Option.elim, Bool.false_eq_true, if_false, Nat.div_add_mod, Nat.mod_lt _ w, and_true, Nat.div_lt_iff_lt_mul w] at *
    split_ifs with x y <;> first | rfl | omega | exact this x lane l (not_lt.1 y)
  refine ⟨fun is => ⟨fun d m j1 a j2 b i e k f lane l slot u p v => ?_, fun j1 a j2 b i e k f lane l r u v => ?_⟩,
    fun ⟨h, z⟩ d m j1 a j2 b i e k f r u lane l => (Eq.trans ?_ (row d m j1 a j2 b i e k f lane l r).symm :)⟩
  · rw [its d m] at u v ⊢
    rw [is d m j1 a j2 b i e k f _ (row_lt (le_roundUp O.pos.2.2.2.2) (slots ▸ u) (v.trans_le le)) lane l, row d m j1 a j2 b i e k f lane l]
    simp only [two_digits (v.trans_le le), u, v, and_self, if_true]
  · obtain rfl : j2 = 0 := by have := O.whole.1; omega
    exact O.every (P := fun j1 i => c.whole.slab.entry θ k j1 i 0 r lane = 0) (fun d m _ x _ y _ z =>
      (is d m _ x _ y _ z k f r u lane l).trans ((row d m _ x _ y _ z k f lane l r).trans (if_neg (by omega)))) a e
  · have lt := (Of.mem O m).2.2.2 j1 a j2 b i e
    split_ifs with x
    · have := h d m j1 a j2 b i e k f lane l _ (its d m ▸ x.1) _ (its d m ▸ x.2); rwa [Nat.div_add_mod, its d m] at this
    · exact z _ (Nat.div_lt_of_lt_mul (mul_comm _ c.whole.A ▸ lt)) 0 (O.whole.1 ▸ one_pos) _ (Nat.mod_lt _ O.pos.2.1) k f lane l r u (by omega)
theorem is_of_clean (source : c.source = some s) (padded : Padding c ρ) (clean : c.pieces.Clean θ) (h : c.Repeats q θ ρ) : c.Is q θ ρ :=
  (O.is_iff ok source padded).2 ⟨h, ((O.clean_iff source).1 clean).2⟩
omit O in
/-- A copy of hashed tables, whose entries are v. -/
theorem _root_.Readable.Copy.V.is_hashed (source : c.source = none) {v : Table.V → Values} (h : ∀ d ∈ c.queried, ρ d.table.toTable.id = v d.table.toTable) :
    c.Is q θ ρ ↔ ∀ d ∈ c.queried, d.All q.g fun j1 j2 i => ∀ card < Setting.parameters.cards, ∀ lane < 32,
      let x := d.place q.g j1 j2 i; let u := d.table.toTable
      ∀ row < Table.rows.V c.whole, c.whole.slab.entry θ card (x / c.whole.A) (x % c.whole.A) 0 row lane = if row < Table.rows.V u then
        u.slab.entry (fun _ => v u) card j1 (q.picked d.table (card / (Setting.parameters.cards / q.sides)) j1 j2 i) j2 row lane else 0 := by
  refine forall₂_congr fun d m => ?_
  simp only [Queried.V.All, Copy.V.source', Copy.V.row, source, ok.lies.half, ← h d m]
  exact ⟨fun h j1 a j2 b i e k f lane l r u => h j1 a j2 b i e k f r u lane l, fun h j1 a j2 b i e k f r u lane l => h j1 a j2 b i e k f lane l r u⟩
theorem clean_of_bits (source : c.source = none) (bare : c.forms = []) (is : c.Is q θ ρ)
    (bits : ∀ d ∈ c.queried, d.table.toTable.Columns ρ fun x => ∀ row < Table.rows.V d.table.toTable, Bit (x row)) : c.pieces.Clean θ := by
  obtain ⟨-, rules, zeros, align, slots, four, -⟩ := O.hashed source; obtain ⟨k, -, e, all, -⟩ := O.pieces
  replace rules := rules bare; replace slots := slots bare; replace four := four bare
  have rows : Table.rows.V c.pieces = c.pieces.slots * c.pieces.width := by
    rw [Table.rows.V, slots, e, align]; simp only [roundUp, ceilDiv]; omega
  refine fun j1 a j2 b i f card g lane l => ⟨fun r u => ?_, fun r u v => absurd u (rows ▸ v).not_gt, by simp [e, zeros], by simp [e, rules]⟩
  have := O.every (P := fun j1 i => Bit (c.whole.slab.entry θ card j1 i 0 (Table.rows.V c.pieces * j2 + r) lane)) (fun d m _ x _ y _ z => by
    dsimp only; rw [is d m _ x _ y _ z card g _ (all ▸ digits_lt (by simpa [e] using b) u) lane l]
    simp only [Copy.V.source', Copy.V.row, source, Option.filter, Option.elim]
    split; exacts [bits d m _ x _ y _ (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) z _).1 _ g _ l _ ‹_›, .inl rfl])
    (by simpa [e] using a) (by simpa [e] using f)
  simpa only [Slab.entry, Table.V.slab, mul_zero, zero_add, show c.pieces.id = c.whole.id by rw [e]] using this
end Copy.V.Of
end Readable
