-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copy of a region, and those of its members. -/
import Direct.RegionLaws
import Direct.StagesLift
import Direct.CopiesClean
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {R : Region.V} {y k : Copy.V} {l : List Copy.V} {q : Queries.V} {stage i p n : ℕ} {θ ρ : Tabs F} {s : Table.V} {x : Stage.V}
local notation "c" => cardCount
theorem Fine.dealt (h : R.Fine) (lt : p < R.labels.pages) (e : R.labels.deal p = some (i, n)) : let t := R.members[i]!
    n < t.J1 * t.J2 ∧ t.liveAt n = 1 ∧ p = R.labels.page i n := by
  obtain ⟨a, b⟩ := Fine.inside h lt e
  exact ⟨Nat.div_add_mod n _ ▸ digits_lt b.1 b.2, by rw [Table.V.liveAt, (Fine.member h a).2.1]; exact ((Fine.seats h a).deal lt).1 e⟩
theorem Fine.page (h : R.Fine) (lt : i < R.members.length) (live : R.members[i]!.liveAt n = 1) :
    R.labels.page i n < R.labels.pages ∧ R.labels.deal (R.labels.page i n) = some (i, n) := by
  rw [Table.V.liveAt, (Fine.member h lt).2.1] at live; exact (Fine.seats h lt).page live
theorem Of.single {tables g} (O : y.Of tables g stage) (source : y.source = some s) :
    ∃ d, y.queried = [d] ∧ d.table.toTable = s ∧ d.first = 0 ∧ y.whole.J1 * y.whole.A = s.J1 * s.J2 * ceilDiv s.A g := by
  obtain ⟨d, e, rfl⟩ := List.map_eq_singleton_iff.1 (O.own _ source).1
  refine ⟨d, e, rfl, ?_, by rw [O.places, e, ← (Of.mem O (e ▸ .head _)).2.2.1]; simp⟩
  obtain ⟨_ | ⟨a, l⟩, -, n, u⟩ := O.queried; · cases n rfl
  rw [e, queriedOf_eq] at u; rw [(List.cons.inj u).1]
theorem Of.owns (O : y.Of q.toFolded.tables q.g stage) (source : y.source = some s) (plain : s.paged = none) : ∃ d, d.stage = stage ∧ y.Own q s d := by
  obtain ⟨d, e, rfl, -, places⟩ := Of.single O source; have m := Of.mem O (d := d) (by simp [e]); have o := O.own _ source; have w := O.whole
  exact ⟨d, m.2.1, e, source, m.1, ⟨m.2.2.1, rfl⟩, ⟨places, O.pos.1, O.runs.2 _ source⟩, ⟨w.1, w.2.2.2.1, w.2.2.2.2.1, O.pos.2.2.2.2⟩,
    ⟨o.2.2.1, o.2.2.2.1, w.2.2.1.trans plain.symm⟩, by rw [O.runs.1]; exact ⟨plain, rfl, rfl⟩⟩
theorem mirrors_congr {θ' ρ'} (h : k.Mirrors q s θ ρ) (a : θ' k.whole.id = θ k.whole.id) (b : ρ' s.id = ρ s.id) : k.Mirrors q s θ' ρ' := by
  simpa only [Copy.V.Mirrors, Slab.entry, Table.V.slab, a, b] using h
theorem rows_copy (h : R.Fine) (lt : i < R.members.length) {id} : Table.rows.V (R.copyAt y (R.members[i]!, i) id).whole = 256 := by
  have pos := h.wide _ (member_mem lt); obtain ⟨k, -, -, le, -⟩ := Fine.member h lt; generalize R.members[i]! = s at *
  have : s.slots * s.width ≤ Table.rows.V s := le_roundUp k.align
  have : 0 < s.slots * s.width := Nat.pos_of_ne_zero fun z => by have := k.align; simp [Table.rows.V, z, roundUp, ceilDiv] at pos; omega
  show roundUp (s.slots * s.width) 256 = _; unfold roundUp ceilDiv; omega
namespace Copies
variable (h : R.Fine) (C : R.Copies y l)
include C
theorem member (lt : i < R.members.length) : ∃ id, let k := R.copyAt y (R.members[i]!, i) id; k ∈ l ∧ (R.copied y l).members[i]! = k.whole := by
  have e : i < l.length := by simpa [← C.members.length_eq]
  obtain ⟨id, u⟩ := C.members.get (i := i) (by simpa) e
  exact ⟨id, by simpa [lt] using (u ▸ List.get_mem l ⟨i, e⟩ :), by simpa [lt, e] using congrArg (·.whole) u⟩
theorem each (m : k ∈ l) : ∃ i < R.members.length, ∃ id, k = R.copyAt y (R.members[i]!, i) id ∧ (R.copied y l).members[i]! = k.whole := by
  obtain ⟨i, e, rfl⟩ := List.getElem_of_mem m
  have lt : i < R.members.length := by simpa [← C.members.length_eq] using e
  obtain ⟨id, u⟩ := C.members.get (i := i) (by simpa) e
  exact ⟨i, lt, id, by simpa [lt] using u, by simp [e]⟩
include h
section
variable {tables g} (O : y.Of tables g stage)
include O
theorem sizes : y.whole.J1 = R.labels.pages ∧ y.whole.A = ceilDiv R.toTable.A g ∧ y.pieces = y.whole := by
  obtain ⟨-, free, -, -, -, -, keeps⟩ := O.own _ C.source; obtain ⟨-, -, -, -, places⟩ := Of.single O C.source
  have t := Fine.sizes h; have u := h.table.2.2.2.2
  obtain ⟨k, -, e, -⟩ := O.pieces; obtain rfl : k = 1 := by simpa [e] using C.whole.1
  exact ⟨(keeps (u free)).trans t.1, Nat.eq_of_mul_eq_mul_left O.pos.1 (by rw [places, t.2.1, mul_one, keeps (u free)]), by rw [e, Nat.div_one, ← O.whole.1]⟩
theorem fine (apart : (y.whole.id :: (R.copied y l).ids).Nodup) : (R.copied y l).Fine := by
  obtain ⟨-, -, slots, -, rules, zeros, -⟩ := O.own _ C.source
  refine ⟨⟨by simp [sizes h C O, O.whole.1, slots, zeros, C.whole, Fine.sizes h], rules.trans h.table.2.1, O.whole.2.2.2.1, O.whole.2.2.1,
    fun e => absurd (O.whole.2.1.symm.trans e) nofun⟩, ?_, h.dealt, apart, h.pos,
    List.forall_mem_map.2 fun k m => let ⟨_, lt, _, e, _⟩ := each C m; by rw [e, rows_copy h lt]; decide, h.classed⟩
  have len := h.members.length_eq; have len' : R.members.length = l.length := by simpa using C.members.length_eq
  refine List.forall₂_iff_get.2 ⟨by simp [← len, len'], fun i a b => ?_⟩
  obtain ⟨k, paged, -, -, -, prod⟩ := Fine.member h (len ▸ b); obtain ⟨id, -, e⟩ := member C (len ▸ b); obtain ⟨P, pos, live⟩ := k.live (paged ▸ rfl)
  rw [getElem!_pos _ i a] at e; rw [getElem!_pos R.labels.members i b] at paged prod
  simp only [List.get_eq_getElem, e, rows_copy h (len ▸ b), CanonicallyOrderedAdd.mul_pos] at pos ⊢
  exact ⟨⟨(absurd (k.bare (paged ▸ rfl)) ·), Nat.succ_pos _, k.zeros, fun _ => ⟨P, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos.1.1 pos.2) O.pos.2.1) one_pos,
    fun n lt => live n (lt.trans_eq (mul_one _))⟩⟩, paged, rfl, le_rfl, by decide, prod.trans (mul_one _).symm⟩
end
variable (O : y.Of q.toFolded.tables q.g stage)
include O
theorem owns (lt : i < R.members.length) (aside : R.members[i]!.aside = false) {id} :
    ∃ d, d.stage = stage ∧ (R.copyAt y (R.members[i]!, i) id).Own q R.members[i]! d := by
  obtain ⟨d, e, is, -⟩ := Of.single O C.source; have m := Of.mem O (d := d) (by simp [e])
  obtain ⟨k, paged, A, -, -, prod⟩ := Fine.member h lt; have t := Fine.sizes h
  have pos := (k.live (paged ▸ rfl)).2.1; simp only [CanonicallyOrderedAdd.mul_pos] at pos
  exact ⟨d, m.2.1, e, rfl, m.1, ⟨by rw [A, ← is]; exact m.2.2.1, by rw [A, is]⟩,
    ⟨by rw [A, ← (sizes h C O).2.1]; rfl, Nat.mul_pos pos.1.1 pos.2, dvd_rfl⟩, ⟨rfl, k.bare (paged ▸ rfl), aside, Nat.succ_pos _⟩, ⟨rfl, le_rfl, rfl⟩,
    paged, rfl, prod, is ▸ t.1, is ▸ t.2.1, Fine.seats h lt⟩
variable (h' : (R.copied y l).Fine) (ok : q.Ok) (gathered : ρ R.id = R.gather ρ)
omit h C O in
/-- What the source's page has at the place that is picked. -/
def behind (R : Region.V) (y : Copy.V) (q : Queries.V) (ρ : Tabs F) (card p a row lane : ℕ) (z : ℕ × ℕ) : F := let t := R.members[z.1]!
  if row < Table.rows.V t then t.slab.entry ρ card (z.2 / t.J2) (q.picked y.queried.head!.table (card / (c / q.sides)) 0 p a) (z.2 % t.J2) row lane else 0
include h' ok
theorem picked_lt {side a} (lt : a < y.whole.A) : q.picked y.queried.head!.table side 0 p a < R.toTable.A := by
  obtain ⟨d, e, is, -⟩ := Of.single O C.source
  rw [(sizes h C O).2.1, ← is] at lt; rw [e, ← is]; exact (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) lt _).1
include gathered
theorem is_iff : y.Is q θ ρ ↔ ∀ p < R.labels.pages, ∀ a < y.whole.A, ∀ card < c, ∀ row < 256, ∀ lane < 32,
    y.whole.slab.entry θ card p a 0 row lane = (R.labels.deal p).elim 0 (behind R y q ρ card p a row lane) := by
  obtain ⟨d, e, is, first, -⟩ := Of.single O C.source
  have t := Fine.sizes h; dsimp only at t
  simp only [Copy.V.Is, e, List.forall_mem_singleton, Queried.V.All, Queried.V.place, is, t, first, ← (sizes h C O).2.1, Nat.lt_one_iff, forall_eq,
    show Table.rows.V y.whole = 256 from (Fine.plain h').2, zero_add, add_zero, one_mul]
  refine forall₂_congr fun p hp => forall₂_congr fun a ha => forall₂_congr fun card hc => forall₂_congr fun row hr => forall₂_congr fun lane hl => ?_
  have same side : q.picked d.table side p 0 a = q.picked y.queried.head!.table side 0 p a := by
    simp [e, Queries.V.picked, Layout.picked, Placed.V.slab, Table.V.slab, is, t]
  rw [(two_digits ha).1, (two_digits ha).2]
  refine Eq.congr_right ?_
  simp only [Copy.V.source', Copy.V.row, C.source, C.whole, t, Option.filter, lt_irrefl, decide_false, Bool.false_eq_true, if_false, Option.elim_none, is,
    (Fine.plain h).2, hr, if_true, same, ← ok.lies.half, Slab.entry, Placed.V.slab, Table.V.slab, gathered, mul_zero, zero_add]
  exact Fine.gather_at h ⟨hc, hp, picked_lt h C O h' ok ha, hr, hl⟩
variable (viewed : (R.copied y l).Viewed θ)
include viewed
omit ok gathered in
theorem entry (lt : p < R.labels.pages) (e : R.labels.deal p = some (i, n)) {id} (is : (R.copied y l).members[i]! = (R.copyAt y (R.members[i]!, i) id).whole) :
    ∀ card < c, ∀ a < y.whole.A, ∀ row < 256, ∀ lane < 32,
      (R.copyAt y (R.members[i]!, i) id).whole.slab.entry θ card n a 0 row lane = y.whole.slab.entry θ card p a 0 row lane := by
  have := Fine.entry h' viewed lt e
  rw [is] at this; simp only [rows_copy h (Fine.inside h lt e).1] at this
  simpa only [Region.V.copyAt, Nat.div_one, Nat.mod_one] using this
/-- The members' copies of a true copy are true. -/
theorem mirrors (is : y.Is q θ ρ) (m : k ∈ l) : ∀ s ∈ k.source, k.Mirrors q s θ ρ := by
  obtain ⟨i, lt, id, rfl, e⟩ := each C m
  rintro _ ⟨⟩ n - live a ha card hc lane hl slot hs j hj
  obtain ⟨k, -, A, le, -⟩ := Fine.member h lt; obtain ⟨u, v⟩ := Fine.page h lt live
  have row : _ < Table.rows.V R.members[i]! := row_lt (le_roundUp k.align) hs hj
  rw [A, ← (sizes h C O).2.1] at ha ⊢
  have := (entry h C O h' viewed u v e card hc a ha _ (row.trans_le le) lane hl).trans
    ((is_iff h C O h' ok gathered).1 is _ u a ha card hc _ (row.trans_le le) lane hl)
  rw [v] at this
  simpa only [Region.V.copyAt, two_digits ha] using! this.trans (if_pos row)
/-- **The copy of a region is right** if its members' are. -/
theorem is (clean : (R.copied y l).Clean θ) (all : ∀ k ∈ l, ∀ s ∈ k.source, k.Mirrors q s θ ρ ∧
    s.Columns ρ fun v => ∀ row < Table.rows.V s, s.slots * s.width ≤ row → v row = 0) : y.Is q θ ρ := by
  refine (is_iff h C O h' ok gathered).2 fun p hp a ha card hc row hr lane hl => ?_
  rcases e : R.labels.deal p with _ | ⟨i, n⟩
  · refine (congrFun clean.1 _).trans (ite_eq_right_iff.2 fun _ => ?_); simp [e]
  obtain ⟨lt, n₁, n₂⟩ := Fine.inside h hp e; obtain ⟨n₃, live, page⟩ := Fine.dealt h hp e; obtain ⟨id, m, is⟩ := member C lt
  obtain ⟨k, -, A, -⟩ := Fine.member h lt; obtain ⟨mirror, pad⟩ := all _ m _ rfl
  rw [← entry h C O h' viewed hp e is card hc a ha row hr lane hl]
  by_cases low : R.members[i]!.slots * R.members[i]!.width ≤ row
  · have := ((clean.2 _ (List.mem_map_of_mem m)).2 n n₃ 0 one_pos a ha card hc lane hl).2 (by simpa [Region.V.copyAt] using! live)
    exact (this.1 row (rows_copy h lt ▸ hr) low).trans
      (ite_eq_right_iff.2 fun u => pad _ n₁ _ n₂ _ (A ▸ picked_lt h C O h' ok ha) card hc lane hl row u low).symm
  have pos := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (not_le.1 low))
  have := mirror n n₃ live a (by rwa [A, ← (sizes h C O).2.1]) card hc lane hl _ ((Nat.div_lt_iff_lt_mul pos).2 (not_le.1 low)) _ (Nat.mod_lt row pos)
  refine Eq.trans ?_ (if_pos ((not_le.1 low).trans_le (le_roundUp k.align))).symm
  simpa only [A, ← (sizes h C O).2.1, Region.V.copyAt, two_digits ha, Nat.div_add_mod, page] using! this
/-- The true copy of a clean region is clean. -/
theorem clean (is : y.Is q θ ρ) (lives : ∀ t ∈ R.members, t.Lives ρ) (clipped : clip (y.whole.slab.shape c) (θ y.whole.id) = θ y.whole.id) :
    (R.copied y l).Clean θ := by
  replace is := (is_iff h C O h' ok gathered).1 is
  refine ⟨clipped.symm.trans (clip_congr ?_), List.forall_mem_map.2 fun k m => ?_⟩
  · rintro _ (_ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, _ | ⟨g, ⟨⟩⟩⟩⟩⟩⟩); rename_i card p i row lane
    have := O.pos.1; have := O.pos.2.1; have := h.pos.2
    simp only [Table.V.slab, O.whole.1, show Table.rows.V y.whole = 256 from (Fine.plain h').2, (sizes h C O).1] at *
    rcases e : R.labels.deal p with _ | ⟨j, n⟩
    · simpa [e, Slab.entry] using is p (by omega) i (by omega) card (by omega) row (by omega) lane (by omega)
    have lt := (Fine.inside h (by omega) e).1; obtain ⟨id, -, u⟩ := member C lt
    have := entry h C O h' viewed (by omega) e u card (by omega) i (by omega) row (by omega) lane (by omega)
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, e, Option.elim_some, u, rows_copy h lt]
    rw [if_pos (by omega)]; simpa [Region.V.copyAt, Slab.entry, Table.V.slab, Nat.mod_one] using this.symm
  have dark := (Fine.dark h' viewed _ (List.mem_map_of_mem m)).1
  obtain ⟨i, lt, id, rfl, e⟩ := each C m
  obtain ⟨k, paged, A, le, -⟩ := Fine.member h lt
  refine ⟨dark, fun n hn j hj a ha card hc lane hl => ?_⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  by_cases live : R.members[i]!.liveAt (1 * n + 0) = 1; swap
  · exact ⟨fun row u => .inl (dark n hn 0 hj a ha card hc lane hl live row u), (absurd · live)⟩
  rw [one_mul, add_zero] at live; obtain ⟨u, v⟩ := Fine.page h lt live; obtain ⟨-, n₁, n₂⟩ := Fine.inside h u v
  obtain ⟨bits, obeys⟩ := (lives _ (by simp [lt])).2 _ n₁ _ n₂ _ (A ▸ picked_lt h C O h' ok (side := card / (c / q.sides)) (p := R.labels.page i n) ha) card hc lane hl
  replace obeys := obeys (by rwa [Nat.div_add_mod])
  have at' row (w : row < 256) := (entry h C O h' viewed u v e card hc a ha row w lane hl).trans ((is _ u a ha card hc row w lane hl).trans (by rw [v]; rfl :
    _ = behind R y q ρ card _ a row lane (i, n)))
  rw [rows_copy h lt]
  refine ⟨fun row w => ?_, fun _ => ⟨fun row w low => (at' row w).trans (ite_eq_right_iff.2 (obeys.1 row · low)), fun _ _ _ z => ?_,
    fun slot hs rule w => (ruleAt_congr rule fun j hj => ?_).trans (obeys.3 slot hs rule w)⟩⟩
  · dsimp only; rw [at' row w, behind]; split; exacts [bits _ ‹_›, .inl rfl]
  · exact absurd (z.trans_eq (k.zeros.2 (.inr (paged ▸ rfl)))) (Nat.not_lt_zero _)
  · have row : _ < Table.rows.V R.members[i]! := row_lt (le_roundUp k.align) hs (hj.trans_le (Nat.sub_le ..))
    exact (at' _ (row.trans_le le)).trans (if_pos row)
omit O h' ok gathered viewed in
theorem narrow (m : k ∈ l) (lives : k.whole.Lives θ) : ∀ s ∈ k.source, k.Narrow s θ := by
  obtain ⟨i, lt, id, rfl, -⟩ := each C m
  rintro _ ⟨⟩ n hn live a ha card hc lane hl slot hs
  obtain ⟨k, paged, -⟩ := Fine.member h lt
  obtain ⟨bits, obeys⟩ := lives.2 n hn 0 one_pos a ha card hc lane hl
  have := (obeys (by simpa [Region.V.copyAt] using! live)).3 slot hs
  exact ⟨fun j hj => bits _ (row_lt (le_roundUp (Nat.succ_pos _)) hs hj),
    by simpa only [Region.V.copyAt, k.zeros.2 (.inr (paged ▸ rfl)), Nat.sub_zero] using this⟩
end Copies
end Readable.Direct
