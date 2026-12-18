-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The link of a copy. -/
import Floats.Bridges
import Mixed.From
import Mixed.Later
import Mixed.CopyMath
import Mixed.LinkBy
import Dyadic.Twins.CopyLink
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open Direct List
variable [Setting] [Unclassed] {k : Copy.V} {q : Queries.V} {u : Table.V} {d : Queried.V} {stage : ℕ}
abbrev Copy.V.narrowed (k : Copy.V) (A : ℕ) : Copy.V := { k with queried := k.queried.map ({ · with table.toTable.A := A }) }
/-- k copies u at the places d, which may have the A of a house. -/
structure Copy.V.Drawn (k : Copy.V) (q : Queries.V) (u : Table.V) (d : Queried.V) (stage : ℕ) : Prop where
  (one : k.queried = [d]) (like : d.table.toTable = { u with A := d.table.toTable.A } ∧ u.A ≤ d.table.toTable.A)
  of : (k.narrowed u.A).Of [⟨u, d.table.first⟩] q.g stage
  reach : ∀ chunk < u.J1 * u.J2, ∀ i < ceilDiv u.A q.g, d.table.slab.group q.g chunk i < q.toFolded.numbers / q.g
  picks : ∃ M ∈ q.picks.lookup u.id, let G := ceilDiv u.A q.g; ∀ side < q.sides, ∀ j1 < u.J1, ∀ j2 < u.J2, ∀ i < G, ∀ p,
    M [u.J1 * u.J2 * G * side + (G * (u.J2 * j1 + j2) + i), p] =
      if p = u.J2 * (u.A * (u.J1 * side + j1) + q.picked d.table side j1 j2 i) + j2 then 1 else 0
theorem Copy.V.From.drawn (F : k.From q stage) (ok : q.Ok) (its : k.source = some u) (free : u.hashed = false) : ∃ d, k.Drawn q u d stage ∧
    (k.Of q.toFolded.tables q.g stage ∨ k.whole.width = u.width ∧ Table.rows.V k.whole = Table.rows.V u) := by
  obtain O | ⟨X, x, d, m, y, B, -, plain, mem, t, e, rfl, C⟩ := F
  · obtain ⟨d, one, rfl⟩ := map_eq_singleton_iff.1 (O.own _ its).1
    have m := (Of.mem O (one ▸ mem_singleton_self d)).1; obtain ⟨M, look, -, picks⟩ := ok.picks _ m
    have e : k.narrowed d.table.toTable.A = k := by rw [Copy.V.narrowed, one, map_singleton, ← one]
    refine ⟨d, ⟨one, ⟨rfl, le_rfl⟩, e.symm ▸ { O with queried := ?_ }, fun c hc i hi => ?_, M, look, picks⟩, .inl O⟩
    · obtain ⟨ts, -, n, e⟩ := O.queried
      obtain rfl : ts = [d.table] := by rw [← tables_queriedOf (ts := ts), ← e, one]; rfl
      exact ⟨_, .refl _, n, e⟩
    simpa only [Nat.div_add_mod, show d.table.slab.J2 = d.table.toTable.J2 from rfl] using! Layout.group_lt ok.lies.ok ok.g (t := d.table.slab) (mem_map_of_mem m)
      (Nat.div_lt_of_lt_mul (hc.trans_eq (mul_comm ..))) (Nat.mod_lt c (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hc))) hi
  have source := C.source; rw [plain.2, its] at source; obtain rfl : u = x.toTable := Option.some.inj source
  obtain ⟨pieces, P, hashed, coded, J2, J1, A, slots, width, align, rules, zeros, aside, keeps⟩ := C.whole
  obtain ⟨M, look, -, picks⟩ := C.picks _ (C.queried ▸ mem_singleton_self _); obtain ⟨p1, p2, p3, p4⟩ := B.pos mem
  have rows : Table.rows.V k.whole = x.rows := by simp only [Table.rows.V, slots, width, align]
  have g0 := Nat.pos_of_dvd_of_pos ok.g (by decide)
  obtain ⟨m0, J0⟩ := CanonicallyOrderedAdd.mul_pos.1 (J1 ▸ Nat.mul_pos p1 p3 : 0 < m * k.whole.J1)
  obtain ⟨s0, w0⟩ : 0 < x.toTable.slots ∧ 0 < x.toTable.width := CanonicallyOrderedAdd.mul_pos.1 (Nat.pos_of_ne_zero fun z => by
    have := P.align; rw [align] at this; simp [Table.rows.V, z, roundUp, ceilDiv, Nat.div_eq_of_lt (Nat.sub_one_lt this.ne')] at p4)
  refine ⟨_, ⟨C.queried, ⟨rfl, B.A_le mem⟩, ⟨⟨_, .refl _, nofun, by simp only [C.queried, queriedOf_eq]; rfl⟩, ?_,
    ⟨J0, A ▸ Nat.mul_pos m0 ((lt_ceilDiv g0).2 p2), slots ▸ s0, width ▸ w0, P.align⟩, ⟨J2, hashed, P.paged, coded, aside, keeps⟩,
    ⟨1, one_dvd _, by rw [pieces, Nat.div_one, ← J2], by rw [pieces, one_mul], .inl rfl⟩, fun t n => ?_, ⟨C.unpaged, fun t n => ?_⟩, (nomatch its.symm.trans ·), fun z n => ?_⟩,
    fun _ a _ b => reach_placed ok B mem t e a b, M, look, picks⟩, .inr ⟨width, rows⟩⟩
  · simp only [C.queried, map_singleton, sum_singleton, A, ← J1]; ring
  · cases its.symm.trans n; exact ⟨by simp only [C.queried]; rfl, free, slots, width.ge, rules, zeros.trans (by simp [width]), by simp [C.loose]⟩
  · cases its.symm.trans n; exact ⟨m, by rw [← J1, mul_comm]⟩
  have c : x.toTable.coded = [] := by_contra fun z => nomatch free.symm.trans ((B.each x mem).1.coded z).1
  simp only [Copy.V.forms, C.queried, map_singleton, mem_singleton] at n ⊢; subst n; simp [c]
/-- The queries with the offsets of d at those of u. -/
def Queries.V.moved (q : Queries.V) (u : Table.V) (d : Queried.V) : Queries.V := let P := Table.blocks.V u * 512 / q.g
  { q with D.entry := fun l => let γ := l[0]! / 2 - d.table.first / q.g; q.D [Queries.offset.V q d.table (l[0]! % 2) (γ / P) (γ % P), l[1]!] }
theorem Queries.V.digit_moved (hg : q.g ∣ 64) (two : q.sides = 2) {side chunk i} (s : side < 2) (lt : q.g * i < u.A) :
    (q.moved u d).digit (Queries.offset.V (q.moved u d) ⟨u, d.table.first⟩ side chunk i) = q.digit (Queries.offset.V q d.table side chunk i) := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  have : i < Table.blocks.V u * 512 / q.g := by
    obtain ⟨n, e⟩ : q.g ∣ Table.blocks.V u * 512 := (hg.trans (by decide)).mul_left _
    have : u.A ≤ q.g * n := by rw [← e, Table.blocks.V, ceilDiv, block]; omega
    rw [e, Nat.mul_div_cancel_left _ g0]; exact Nat.lt_of_mul_lt_mul_left (lt.trans_le this)
  have e : Queries.offset.V (q.moved u d) ⟨u, d.table.first⟩ side chunk i = 2 * (d.table.first / q.g + (Table.blocks.V u * 512 / q.g * chunk + i)) + side := by
    rw [← two, ← add_assoc]; rfl
  simp only [e, Queries.V.digit]; simp only [Queries.V.moved, getElem!_cons_zero, getElem!_cons_succ, two_digits s, Nat.add_sub_cancel_left, two_digits this]
omit [Setting] in
theorem Direct.pickIn_whole {g n A i : ℕ} (g0 : 0 < g) (w : g ∣ n) (le : n ≤ A) (hi : i < ceilDiv n g) (z) : pickIn g A i z = g * i + z % g := by
  obtain ⟨n, rfl⟩ := w; have := Nat.mul_le_mul_left g (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left ((lt_ceilDiv g0).1 hi)))
  rw [pickIn, min_eq_left (by rw [Nat.mul_succ] at this; omega), Nat.mod_mod]
namespace Copy.V.Drawn
variable (D : k.Drawn q u d stage) {θ ρ : Tabs Direct.F}
include D
theorem narrowed : (k.narrowed u.A).queried = [{ d with table := ⟨u, d.table.first⟩ }] := by simp only [D.one, map_singleton]; rw [D.like.1]
theorem place : d.stage = stage ∧ d.count = u.J1 * u.J2 * ceilDiv u.A q.g ∧ ∀ j1 < u.J1, ∀ j2 < u.J2, ∀ i < ceilDiv u.A q.g,
    d.first + (ceilDiv u.A q.g * (u.J2 * j1 + j2) + i) < k.whole.J1 * k.whole.A :=
  (Of.mem D.of (D.narrowed.symm ▸ mem_singleton_self _ : _ ∈ (k.narrowed u.A).queried)).2
variable (Q : q.Ok) (two : q.sides = 2) (w : q.g ∣ u.A) (its : k.source = some u) (width : k.whole.width = u.width) (rows : Table.rows.V k.whole = Table.rows.V u)
include Q two w its width rows
theorem isBy_iff : k.IsBy q θ ρ ↔ ∀ j1 < u.J1, ∀ j2 < u.J2, ∀ i < ceilDiv u.A q.g, ∀ card < cardCount, ∀ row < Table.rows.V k.whole, ∀ lane < 32,
    let z := d.first + (ceilDiv u.A q.g * (u.J2 * j1 + j2) + i)
    k.whole.slab.entry θ card (z / k.whole.A) (z % k.whole.A) 0 row lane =
      u.slab.entry ρ card j1 ((q.moved u d).picked ⟨u, d.table.first⟩ (card / (cardCount / q.sides)) j1 j2 i) j2 row lane := by
  have J : d.table.toTable.J1 = u.J1 ∧ d.table.toTable.J2 = u.J2 := by rw [D.like.1]; exact ⟨rfl, rfl⟩
  have g0 := Nat.pos_of_dvd_of_pos Q.g (by decide); have half : cardCount / q.sides = q.layout.half := Q.lies.half
  simp only [Copy.V.IsBy, D.one, forall_mem_singleton, J, D.place.2.1]
  refine forall₂_congr fun j1 h1 => forall₂_congr fun j2 h2 => ?_
  rw [Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.zero_lt_of_lt h1) (Nat.zero_lt_of_lt h2))]
  refine forall₂_congr fun i hi => forall₂_congr fun c hc => forall₂_congr fun row hr => forall₂_congr fun lane _ => Eq.congr_right ?_
  have s : c / q.layout.half < 2 := Nat.div_lt_of_lt_mul (hc.trans_eq (by rw [← two, mul_comm]; exact Q.lies.cards.symm))
  have : (q.moved u d).picked ⟨u, d.table.first⟩ (c / q.layout.half) j1 j2 i = q.picked d.table (c / q.layout.half) j1 j2 i :=
    (congrArg (pickIn q.g u.A i) (Queries.V.digit_moved (chunk := u.J2 * j1 + j2) Q.g two s ((lt_ceilDiv g0).1 hi))).trans (by
      rw [pickIn_whole g0 w le_rfl hi, ← pickIn_whole g0 w D.like.2 hi, ← J.2]; rfl)
  rw [Copy.V.source', Copy.V.row, its, Option.filter_some_neg (by simp [width]), Option.elim, if_pos (by rw [D.like.1]; exact rows ▸ hr), half, this]
  simp only [Slab.entry, Placed.V.slab, Table.V.slab]; rw [D.like.1]; rfl
theorem repeats (h : k.IsBy q θ ρ) : (k.narrowed u.A).Repeats (q.moved u d) θ ρ := by
  rw [Copy.V.Repeats, D.narrowed, forall_mem_singleton]
  intro j1 h1 j2 h2 i hi z hz lane hl _ _ slot a j b
  have := (D.isBy_iff Q two w its width rows).1 h j1 h1 j2 h2 i hi z hz (k.whole.width * slot + j)
    (row_lt (le_roundUp D.of.pos.2.2.2.2) (a.trans_eq (D.of.own _ its).2.2.1.symm) (b.trans_eq width.symm)) lane hl
  nth_rw 2 [width] at this; exact this
theorem isBy (blank : (k.narrowed u.A).Blank u θ) (pad : u.Columns ρ fun x => ∀ row < Table.rows.V u, u.slots * u.width ≤ row → x row = 0)
    (h : (k.narrowed u.A).Repeats (q.moved u d) θ ρ) : k.IsBy q θ ρ := by
  rw [Copy.V.Repeats, D.narrowed, forall_mem_singleton] at h
  refine (D.isBy_iff Q two w its width rows).2 fun j1 h1 j2 h2 i hi z hz row hr lane hl => ?_
  have p : 0 < k.whole.width := D.of.pos.2.2.2.1
  by_cases c : row / k.whole.width < u.slots
  · have := h j1 h1 j2 h2 i hi z hz lane hl _ c _ ((Nat.mod_lt row p).trans_eq width)
    dsimp only at this; rw [← width, Nat.div_add_mod] at this; exact this
  exact (blank _ (Nat.div_lt_of_lt_mul ((D.place.2.2 j1 h1 j2 h2 i hi).trans_eq (mul_comm ..))) 0 (one_pos.trans_eq D.of.whole.1.symm) _
    (Nat.mod_lt _ D.of.pos.2.1) z hz lane hl row hr (.inl (not_lt.1 c))).trans (pad j1 h1 j2 h2 _ (pickIn_lt (Nat.pos_of_dvd_of_pos Q.g (by decide)) hi _).1
      z hz lane hl row (rows ▸ hr) (by rwa [not_lt, Nat.le_div_iff_mul_le p, width] at c)).symm
end Copy.V.Drawn
end Readable
namespace Readable.Direct.Dy
open List Bfloat
@[denD] theorem den_relinked [Setting] {ω} {s : QueryState} {t a b} (h : den ω s t) (g : den ω a b) :
    den ω { s with links := a :: s.links.tail } { t with links := b.toP :: t.links.tail } :=
  ⟨h.1, h.2.1, h.2.2.1, .cons (den_atomP g) (by simpa using forall₂_drop 1 h.2.2.2.1), trivial⟩
twinD Housed.link
variable [Setting] [Unclassed] [Bfloat] {y : Ruled.V}
def LeadingBy (q : Queries.V) (k : Copy.V) (y : Ruled.V) (t : Grid.V) (far : Axes) (σ : List ℕ → List ℕ) : Prop :=
  ∀ θ, Tame θ → k.pieces.Clean (tabsP θ) → (∀ η, InRange η → Narrow t y θ η) ∧ ∀ θ', (k.IsBy q (tabsP θ) (tabsP θ') → ∀ η, Led t far σ η →
    ∀ j < y.toGrid.table.width, t.at θ η j = y.toGrid.at θ' η j ∨ ¬Tame θ') ∧ ∀ Ω, y.toGrid.table.Refers Ω (tabsP θ') →
    (∀ η, Led t far σ η → ∀ j < y.toGrid.table.width, t.at θ η j = y.toGrid.at θ' η j) → k.IsBy q (tabsP θ) (tabsP θ')
theorem Leading.by {q k t far σ tables stage} (h : Leading q k y t far σ) (O : k.Of tables q.g stage) : LeadingBy q k y t far σ := by
  simpa only [LeadingBy, Leading, O.isBy] using h
theorem Leads.relink {a t u far σ n c t' u' e} (h : Leads a t u far σ) (k : a.kind = .link n c t' u' e) {c'} (page : c'.page = c.page) :
    Leads { a with kind := .link n c' t' u' e } t u far σ :=
  { h with good := good_atom.2 ((good_atom.1 h.good).imp_left (Dy.relink · k page))
           val θ η r := by rw [← h.val θ η r, val_atom, val_atom]; simp only [atom_val_eq, k, Kind.V.val] }
theorem wp_housedLink [Judge] {x : QueryState.V} {i o s k stage} (ok : x.Ok) (lt : stage < x.queries.size) (F : Copy.V.From k x.queries[stage]! stage)
    (its : k.source = some y.toGrid.table) (free : y.hashed = false) (G : y.Good) (card : y.toGrid.card.size = cardCount) :
    wp (Housed.link.V y.toGrid k) (x, i, o, s) fun z p => ∃ d n, s.count ≤ n ∧ p = ({ x with links := z.1.2.toP :: x.links }, i, o, { s with count := n }) ∧
      QueryState.V.Ok { x with links := z.1.2.toP :: x.links } ∧ z.2 = [] ∧ d.stage = stage ∧ z.1.1.table = k.whole ∧ Links x.queries[stage]! z.1.2 d z.1.1 y.toGrid ∧
      z.1.1.card = y.toGrid.card ∧ ∃ far σ, Leads z.1.2 z.1.1 y.toGrid far σ ∧ LeadingBy x.queries[stage]! k y z.1.1 far σ := by
  have Q := ok.1 _ (get_mem lt); have g0 := Nat.pos_of_dvd_of_pos Q.g (by decide)
  obtain ⟨d, D, kinds⟩ := F.drawn Q its free
  have J : d.table.toTable.J1 = y.toGrid.table.J1 ∧ d.table.toTable.J2 = y.toGrid.table.J2 := by rw [D.like.1]; exact ⟨rfl, rfl⟩
  have one := D.narrowed; have stage' := D.place.1
  unfold Housed.link.V
  refine wp_bind (wp_mono (wp_linkBy (β := fun side chunk i => x.queries[stage]!.digit (Queries.offset.V x.queries[stage]! d.table side chunk i)) Q D.of its G.grid
    fun w => D.picks.imp fun M => .imp_right fun h side a j1 b j2 c i e p => ?_) ?_)
  · rw [h side a j1 b j2 c i e, Queries.V.picked, Layout.picked, pickIn_whole g0 w (by exact D.like.2) e, offset_eq, show d.table.slab.J2 = _ from J.2]
  rintro ⟨t, link⟩ _ ⟨n, E, le, rfl, whole, kind, w, all⟩
  dsimp only at whole kind all ⊢; rw [kind]
  have L := all _ k d D.one rfl rfl ⟨⟨rfl, rfl⟩, ⟨J.1, J.2, D.like.2⟩, fun c a i b => D.reach c a i ((lt_ceilDiv g0).2 b), fun _ _ _ _ _ => rfl⟩
  refine wp_modifyGet ⟨d, n, le, rfl, ⟨ok.1, ok.2, forall_mem_cons.2 ⟨⟨d, _, _, stage' ▸ lt, .inr (stage' ▸ L.toP)⟩, ok.3⟩⟩, rfl, stage', whole, L, L.same.1, ?_⟩
  obtain O | ⟨width, rows⟩ := kinds
  · obtain ⟨-, far, σ, a, b⟩ := L.leads card Q O its D.one whole G; exact ⟨far, σ, a, b.by O⟩
  generalize x.queries[stage]! = q at *
  have L' := all (q.moved y.toGrid.table d) _ _ one rfl rfl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, le_rfl⟩, fun c a i b => lt_of_le_of_lt ?_ (D.reach c a i ((lt_ceilDiv g0).2 b)),
    fun _ s _ _ => Queries.V.digit_moved Q.g L.sides s⟩; swap
  · exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ (ceilDiv_mono D.like.2)))) _) _
  obtain ⟨far, σ, a, b⟩ := L'.lead_to g0 D.of its one whole G.grid
  refine ⟨far, σ, a.relink (c' := k) rfl rfl, fun θ T c => have c := (D.of.clean_iff its).1 c; ⟨(b θ T).1.1 c.1, fun θ' => ⟨fun h η l j lt => or_iff_not_imp_right.2 fun T' =>
    ((T _ _ rfl).inj (not_not.1 T' _ _ rfl)).1 (((b θ T).2 θ').1 (D.repeats Q L.sides w its width rows h) η l j lt), fun Ω r e =>
    D.isBy Q L.sides w its width rows c.2 ?_ (((b θ T).2 θ').2 fun η l j lt => congrArg _ (e η l j lt))⟩⟩⟩
  rw [Table.V.Refers, if_neg (by simp [show y.toGrid.table.hashed = false from free])] at r
  exact fun j1 a j2 b i c z e lane f row g => (r.2 j1 a j2 b i c z e lane f row g).2
end Readable.Direct.Dy
